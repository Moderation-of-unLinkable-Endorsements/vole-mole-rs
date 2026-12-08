// Copyright 2026 The vole-mole Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! VOLE-IHAT: An Issuer-Hiding Anonymous Token (IHAT) from VOLE-in-the-Head and UOV.
//!
//! A Client obtains a token from an Anchor (the issuer), then redeems it with a Moderator (the
//! verifier). Redemption proves that one of the Anchors in an [`AnchorSet`] issued the token,
//! without revealing which one, and without linking the redemption to issuance.
//!
//! Tokens are bound to an issuance context `ctx_iss` at issuance, for example to limit the epoch in
//! which they were issued. The redemption context `ctx_red` is chosen at redemption, for example to
//! identify the Moderator. A token can be redeemed in any number of redemption contexts. Each
//! redemption yields a nullifier, which is the same for every redemption of a token in the same
//! issuance and redemption context, and unlinkable across redemption contexts. Contexts are
//! application-defined 16-byte values that the parties agree on out of band.
//!
//! # Example
//!
//! ```
//! use std::collections::HashSet;
//! use getrandom::{SysRng, rand_core::{Rng, UnwrapErr}};
//! use vole_mole::ihat;
//!
//! let mut rng = UnwrapErr(SysRng);
//!
//! let ctx_iss: ihat::Context = *b"epoch 2026-10-06";
//! let ctx_red: ihat::Context = *b"moderator a.test";
//!
//! // Setup: Each Anchor generates a key pair and publishes its public key.
//! let anchor_sks: Vec<ihat::SecretKey> = (0..3)
//!     .map(|_| {
//!         let mut sk_bytes = [0; ihat::SECRET_KEY_BYTES];
//!         rng.fill_bytes(&mut sk_bytes);
//!         ihat::SecretKey::new(&sk_bytes)
//!     })
//!     .collect();
//! // Clients and Moderators expand the published public keys. Moderators accept tokens from an
//! // Anchor Set, and remember the nullifier of every token they accept.
//! let anchor_pks: Vec<ihat::PublicKey> =
//!     anchor_sks.iter().map(|sk| ihat::PublicKey::new(sk.public_key().as_bytes())).collect();
//! let anchors = ihat::AnchorSet::new(&anchor_pks).unwrap();
//! let mut redeemed = HashSet::new();
//!
//! // Issue.
//! //
//! // Client: Request a token from Anchor 1.
//! let (pending, request) = ihat::issue_request(&ctx_iss, &mut rng);
//! // Anchor: Respond to a valid request.
//! let response = ihat::issue_response(&anchor_sks[1], &request, &ctx_iss).expect("valid request");
//! // Client: Finalize the token.
//! let token = pending.finalize_issue(&anchor_pks[1], &response).unwrap();
//!
//! // Redeem.
//! //
//! // Client and Moderator agree on the digest of the challenge that triggered redemption.
//! let challenge_digest = [1; ihat::CHALLENGE_DIGEST_BYTES];
//! // Client: Request redemption.
//! let request = token.redeem_request(&anchors, &ctx_iss, &ctx_red, &challenge_digest, &mut rng).unwrap();
//! // Moderator: Accept a valid token with a nullifier that hasn't been redeemed before.
//! let nf = ihat::finalize_redeem(&anchors, &request, &ctx_iss, &ctx_red, &challenge_digest)
//!     .expect("valid request");
//! assert!(redeemed.insert(nf));
//!
//! // A replayed request has the same nullifier, so the Moderator rejects it.
//! let nf = ihat::finalize_redeem(&anchors, &request, &ctx_iss, &ctx_red, &challenge_digest).unwrap();
//! assert!(!redeemed.insert(nf));
//! ```

mod issue;
mod redeem;

pub use issue::{ISSUE_PROOF_BYTES, ISSUE_REQUEST_BYTES, issue_request, issue_response};
pub use redeem::{REDEEM_PROOF_BYTES, REDEEM_REQUEST_BYTES, finalize_redeem};

use crate::circuit::keccak800::{
    self, COMMITTED_STATES_BYTES, InputMap, OUTPUT_DEGREE, STATE_BITS, State, input_map, qs_byte, qs_input, qs_keccak,
};
use crate::circuit::uov::{Combination, qs_eval_combined_public_map};
use crate::circuit::{add_bit_constraints, add_output_constraints};
use crate::uov::{self, M, N, Preimage};
use crate::voleith::block::Block;
use crate::voleith::hash::Shake128;
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use crate::voleith::{self, Dst, PROVE_SEED_BYTES, ProveSeed, Relation, make_dst};
use rand_core::CryptoRng;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

/// The VOLEitH parameter set of the proofs. Changing it changes the proof sizes and the wire
/// format, and so requires a new [`VERSION`].
type VoleithParams = voleith::Em128f;

crate::keypair::define_keypair!("Anchor");

pub const VERSION: u8 = 1;
pub const MAX_ANCHORS: usize = 64;
pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 16;
pub const CHALLENGE_DIGEST_BYTES: usize = 32;
pub const SEED_BYTES: usize = 32;
const R_BYTES: usize = 16;
const NF_KEY_BYTES: usize = 16;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type ChallengeDigest = [u8; CHALLENGE_DIGEST_BYTES];
pub type Seed = [u8; SEED_BYTES];
/// Length of an issue response.
pub const ISSUE_RESPONSE_BYTES: usize = N;
pub type IssueResponse = [u8; ISSUE_RESPONSE_BYTES];
type Commitment = uov::Target;
type Opening = [u8; R_BYTES];
type NfKey = [u8; NF_KEY_BYTES];

const COM_DST: Dst = make_dst(b"mous", VERSION, b'c', b'0');
const DERIVE_DST: Dst = make_dst(b"mous", VERSION, b'd', b'0');
const ISSUE_PROOF_DST: Dst = make_dst(b"mous", VERSION, b'i', b'0');
const ISSUE_SEED_DST: Dst = make_dst(b"mous", VERSION, b's', b'0');
const REDEEM_COMBINE_DST: Dst = make_dst(b"mous", VERSION, b'l', b'0');
const REDEEM_PROOF_DST: Dst = make_dst(b"mous", VERSION, b'r', b'0');
const REDEEM_SEED_DST: Dst = make_dst(b"mous", VERSION, b's', b'1');

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    InvalidAnchorSet,
    InvalidToken,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::InvalidAnchorSet => "VOLE-IHAT: invalid Anchor Set",
            Error::InvalidToken => "VOLE-IHAT: invalid token",
        })
    }
}

impl std::error::Error for Error {}

// Commitments.

const COM_OFF_R: usize = 7;
const COM_OFF_CTX_ISS: usize = COM_OFF_R + 25;
const COM_OFF_NF_KEY: usize = COM_OFF_CTX_ISS + CTX_BYTES;
const DERIVE_OFF_NF_KEY: usize = 7;
const DERIVE_OFF_CTX_RED: usize = DERIVE_OFF_NF_KEY + 25;

fn put(state: &mut State, off: usize, b: &[u8]) {
    state[off..off + b.len()].copy_from_slice(b);
}

fn com_state(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> State {
    let mut s = [0u8; 100];
    put(&mut s, 0, &COM_DST);
    put(&mut s, COM_OFF_R, r);
    put(&mut s, COM_OFF_CTX_ISS, ctx_iss);
    put(&mut s, COM_OFF_NF_KEY, nf_key);
    s
}

fn derive_state(nf_key: &NfKey, ctx_red: &Context) -> State {
    let mut s = [0u8; 100];
    put(&mut s, 0, &DERIVE_DST);
    put(&mut s, DERIVE_OFF_NF_KEY, nf_key);
    put(&mut s, DERIVE_OFF_CTX_RED, ctx_red);
    s
}

fn prefix<const K: usize>(s: &State) -> [u8; K] {
    s[..K].try_into().unwrap()
}

fn commit(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Commitment {
    prefix(&keccak800::keccak_p800(com_state(nf_key, ctx_iss, r)))
}

fn derive(nf_key: &NfKey, ctx_red: &Context) -> Nullifier {
    prefix(&keccak800::keccak_p800(derive_state(nf_key, ctx_red)))
}

// Shared constraints.

const SELECTOR_BYTES: usize = MAX_ANCHORS / 8;

fn encode_selector(b: &mut [u8], i: usize) {
    for u in 0..MAX_ANCHORS {
        let eq = (u as u64).ct_eq(&(i as u64));
        b[u / 8] |= u8::conditional_select(&0, &(1 << (u % 8)), eq);
    }
}

fn add_selector_constraints<Q: Qs>(q: &mut Q, n: usize, wit_off_b: usize) -> Vec<Q::Bit<1>> {
    let b: Vec<Q::Bit<1>> = (0..MAX_ANCHORS).map(|u| q.witness_bit(8 * wit_off_b + u)).collect();
    for (u, bu) in b.iter().enumerate() {
        if u < n {
            q.add_bit_constraint(bu);
        } else {
            let v = q.bit_to_val(bu);
            q.add_constraint::<1>(&v);
        }
    }
    let mut pre = b[0];
    for u in 0..MAX_ANCHORS - 1 {
        let p = q.bit_mul::<1, 1, 2>(&pre, &b[u + 1]);
        let v = q.bit_to_val(&p);
        q.add_constraint::<2>(&v);
        pre = q.bit_add(&pre, &b[u + 1]);
    }
    let w = q.bit_add_one(&pre);
    let v = q.bit_to_val(&w);
    q.add_constraint::<1>(&v);
    b
}

/// l(Q(s)) = l(out[0..M]) for the selected Anchor's public map Q, with l derived from chal2.
#[allow(clippy::too_many_arguments)]
fn add_signature_constraint<Q: Qs>(
    q: &mut Q,
    anchors: &[&uov::PublicKey],
    b: &[Q::Bit<1>],
    wit_off_s: usize,
    out: &[Q::Bit<OUTPUT_DEGREE>],
    chal2: &[u8],
    dst: &[u8],
) {
    let l = Combination::new(chal2, dst);
    let s: [Q::Val<1>; N] = core::array::from_fn(|i| q.witness_byte(wit_off_s + i));
    let mut lq = q.val_const::<3>(Block::ZERO);
    for (u, pk) in anchors.iter().enumerate() {
        let lp = qs_eval_combined_public_map(q, pk, &s, &l);
        lq = q.val_add(&lq, &q.bit_val_mul::<1, 2, 3>(&b[u], &lp));
    }
    let mut lout = q.val_const::<OUTPUT_DEGREE>(Block::ZERO);
    for k in 0..M {
        let byte = qs_byte::<Q, OUTPUT_DEGREE>(q, out, k);
        lout = q.val_add(&lout, &q.val_scale(l.coeff(k), &byte));
    }
    let x = q.val_add(&lout, &q.val_lift::<3, OUTPUT_DEGREE>(&lq));
    q.add_constraint::<OUTPUT_DEGREE>(&x);
}

struct RedeemInstance<'a> {
    anchors: &'a [&'a uov::PublicKey],
    nf: Nullifier,
    ctx_iss: Context,
    ctx_red: Context,
    challenge_digest: ChallengeDigest,
}

impl RedeemInstance<'_> {
    fn hash(&self, h: &mut Shake128) {
        h.update(&(MAX_ANCHORS as u32).to_le_bytes());
        h.update(&(self.anchors.len() as u32).to_le_bytes());
        for pk in self.anchors {
            h.update(pk.digest());
        }
        h.update(&self.nf).update(&self.ctx_iss).update(&self.ctx_red).update(&self.challenge_digest);
    }
}

// Tokens and Anchor Sets.

fn xof(dst: &[u8], seed: &Seed) -> Shake128 {
    let mut h = Shake128::new();
    h.update(dst).update(seed);
    h
}

fn expand_redeem_seed(dst: &[u8], seed: &Seed) -> ProveSeed {
    let mut rho = [0u8; PROVE_SEED_BYTES];
    xof(dst, seed).squeeze(&mut rho);
    rho
}

/// A set of distinct Anchor (issuer) public keys, with at least one and at most
/// [`MAX_ANCHORS`] keys.
#[derive(Clone)]
pub struct AnchorSet<'a> {
    keys: Vec<&'a uov::PublicKey>,
}

impl<'a> AnchorSet<'a> {
    /// Returns [`Error::InvalidAnchorSet`] if `keys` is empty, has more than [`MAX_ANCHORS`] keys,
    /// or has a repeated key.
    pub fn new(keys: impl IntoIterator<Item = &'a PublicKey>) -> Result<Self, Error> {
        // Bound allocation while still taking one extra element so `keys.len() > MAX_ANCHORS`
        // below rejects over-limit iterators instead of silently truncating them.
        let keys: Vec<_> = keys.into_iter().take(MAX_ANCHORS + 1).map(PublicKey::uov).collect();
        if keys.is_empty() || keys.len() > MAX_ANCHORS {
            return Err(Error::InvalidAnchorSet);
        }
        for u in 0..keys.len() {
            for v in u + 1..keys.len() {
                if keys[u].digest() == keys[v].digest() {
                    return Err(Error::InvalidAnchorSet);
                }
            }
        }
        Ok(AnchorSet { keys })
    }

    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// Index of the Anchor whose public map takes s to t, without branching on the index.
    fn find_issuer(&self, t: &Commitment, s: &Preimage) -> Result<usize, Error> {
        let mut i = 0u64;
        let mut found = Choice::from(0);
        for (u, pk) in self.keys.iter().enumerate() {
            let eq = t.ct_eq(&pk.eval(s));
            i.conditional_assign(&(u as u64), eq);
            found |= eq;
        }
        if bool::from(found) { Ok(i as usize) } else { Err(Error::InvalidToken) }
    }
}

/// Client state while awaiting the Anchor's issue response.
#[derive(Clone)]
pub struct PendingToken {
    nf_key: NfKey,
    r: Opening,
    t: Commitment,
}

/// A VOLE-IHAT token.
#[derive(Clone)]
pub struct Token {
    nf_key: NfKey,
    r: Opening,
    s: Preimage,
}

#[cfg(test)]
mod tests;
