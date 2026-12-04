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

mod issue;
mod redeem;
mod unbound_issue;
mod unbound_redeem;

pub use issue::{ISSUE_PROOF_BYTES, ISSUE_REQUEST_BYTES, issue_request, issue_request_with_seed, issue_response};
pub use redeem::{REDEEM_PROOF_BYTES, REDEEM_REQUEST_BYTES, finalize_redeem};
pub use unbound_issue::{
    UNBOUND_ISSUE_PROOF_BYTES, UNBOUND_ISSUE_REQUEST_BYTES, unbound_issue_request, unbound_issue_request_with_seed,
    unbound_issue_response,
};
pub use unbound_redeem::{UNBOUND_REDEEM_PROOF_BYTES, UNBOUND_REDEEM_REQUEST_BYTES, unbound_finalize_redeem};

use crate::circuit::keccak800::{
    self, COMMITTED_STATES_BYTES, InputMap, OUTPUT_DEGREE, STATE_BITS, State, input_map, qs_byte, qs_input, qs_keccak,
};
use crate::circuit::uov::{Combination, qs_eval_combined_public_map};
use crate::circuit::{add_bit_constraints, add_output_constraints};
use crate::uov::{self, M, N, Preimage, PublicKey, SecretKey};
use crate::voleith::block::Block;
use crate::voleith::hash::Shake128;
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use crate::voleith::{self, Dst, Relation, make_dst};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

pub const VERSION: u8 = 0;
const UNBOUND_VERSION: u8 = 1;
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
pub type Commitment = uov::Target;
pub type IssueResponse = Preimage;
type Opening = [u8; R_BYTES];
type NfKey = [u8; NF_KEY_BYTES];

const COM_DST: Dst = make_dst(b"mous", VERSION, b'c', b'0');
const ISSUE_PROOF_DST: Dst = make_dst(b"mous", VERSION, b'i', b'0');
const ISSUE_SEED_DST: Dst = make_dst(b"mous", VERSION, b's', b'0');
const REDEEM_COMBINE_DST: Dst = make_dst(b"mous", VERSION, b'l', b'0');
const REDEEM_PROOF_DST: Dst = make_dst(b"mous", VERSION, b'r', b'0');
const REDEEM_SEED_DST: Dst = make_dst(b"mous", VERSION, b's', b'1');
const UNBOUND_COM_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b'c', b'0');
const UNBOUND_DERIVE_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b'd', b'0');
const UNBOUND_ISSUE_PROOF_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b'i', b'0');
const UNBOUND_ISSUE_SEED_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b's', b'0');
const UNBOUND_REDEEM_COMBINE_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b'l', b'0');
const UNBOUND_REDEEM_PROOF_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b'r', b'0');
const UNBOUND_REDEEM_SEED_DST: Dst = make_dst(b"mous", UNBOUND_VERSION, b's', b'1');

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

// ---------------------------------------------------------------------------------------------
// Commitments

const COM_OFF_R: usize = 7;
const COM_OFF_CTX_ISS: usize = COM_OFF_R + 25;
const COM_OFF_CTX_RED: usize = COM_OFF_CTX_ISS + CTX_BYTES;
const COM_OFF_NF: usize = COM_OFF_CTX_RED + CTX_BYTES;
const UNBOUND_COM_OFF_R: usize = 7;
const UNBOUND_COM_OFF_CTX_ISS: usize = UNBOUND_COM_OFF_R + 25;
const UNBOUND_COM_OFF_NF_KEY: usize = UNBOUND_COM_OFF_CTX_ISS + CTX_BYTES;
const DERIVE_OFF_NF_KEY: usize = 7;
const DERIVE_OFF_CTX_RED: usize = DERIVE_OFF_NF_KEY + 25;

fn put(state: &mut State, off: usize, b: &[u8]) {
    state[off..off + b.len()].copy_from_slice(b);
}

fn com_state(nf: &Nullifier, ctx_iss: &Context, ctx_red: &Context, r: &Opening) -> State {
    let mut s = [0u8; 100];
    put(&mut s, 0, &COM_DST);
    put(&mut s, COM_OFF_R, r);
    put(&mut s, COM_OFF_CTX_ISS, ctx_iss);
    put(&mut s, COM_OFF_CTX_RED, ctx_red);
    put(&mut s, COM_OFF_NF, nf);
    s
}

fn unbound_com_state(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> State {
    let mut s = [0u8; 100];
    put(&mut s, 0, &UNBOUND_COM_DST);
    put(&mut s, UNBOUND_COM_OFF_R, r);
    put(&mut s, UNBOUND_COM_OFF_CTX_ISS, ctx_iss);
    put(&mut s, UNBOUND_COM_OFF_NF_KEY, nf_key);
    s
}

fn derive_state(nf_key: &NfKey, ctx_red: &Context) -> State {
    let mut s = [0u8; 100];
    put(&mut s, 0, &UNBOUND_DERIVE_DST);
    put(&mut s, DERIVE_OFF_NF_KEY, nf_key);
    put(&mut s, DERIVE_OFF_CTX_RED, ctx_red);
    s
}

fn prefix<const K: usize>(s: &State) -> [u8; K] {
    s[..K].try_into().unwrap()
}

pub fn commit(nf: &Nullifier, ctx_iss: &Context, ctx_red: &Context, r: &Opening) -> Commitment {
    prefix(&keccak800::keccak_p800(com_state(nf, ctx_iss, ctx_red, r)))
}

fn unbound_commit(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Commitment {
    prefix(&keccak800::keccak_p800(unbound_com_state(nf_key, ctx_iss, r)))
}

fn derive(nf_key: &NfKey, ctx_red: &Context) -> Nullifier {
    prefix(&keccak800::keccak_p800(derive_state(nf_key, ctx_red)))
}

// ---------------------------------------------------------------------------------------------
// Shared constraints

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
    anchors: &[&PublicKey],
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
    anchors: &'a [&'a PublicKey],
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

// ---------------------------------------------------------------------------------------------
// Tokens and Anchor Sets

fn random_seed() -> Seed {
    let mut s = [0u8; SEED_BYTES];
    getrandom::fill(&mut s).expect("OS random number generator failed");
    s
}

fn xof(dst: &[u8], seed: &Seed) -> Shake128 {
    let mut h = Shake128::new();
    h.update(dst).update(seed);
    h
}
fn expand_redeem_seed(dst: &[u8], seed: &Seed) -> [u8; 16] {
    let mut rho = [0u8; 16];
    xof(dst, seed).squeeze(&mut rho);
    rho
}
/// A set of Anchor (issuer) public keys.
#[derive(Clone)]
pub struct AnchorSet<'a> {
    keys: Vec<&'a PublicKey>,
}

impl<'a> AnchorSet<'a> {
    pub fn new(keys: impl IntoIterator<Item = &'a PublicKey>) -> Result<Self, Error> {
        let keys: Vec<_> = keys.into_iter().collect();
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

#[derive(Clone)]
pub struct PendingToken {
    nf: Nullifier,
    r: Opening,
    t: Commitment,
}

#[derive(Clone)]
pub struct Token {
    nf: Nullifier,
    r: Opening,
    s: Preimage,
}

#[derive(Clone)]
pub struct PendingUnboundToken {
    nf_key: NfKey,
    r: Opening,
    t: Commitment,
}

#[derive(Clone)]
pub struct UnboundToken {
    nf_key: NfKey,
    r: Opening,
    s: Preimage,
}
/// Internals exposed for known-answer tests.
#[doc(hidden)]
pub mod testing {
    use super::issue::encode_issue_witness;
    use super::redeem::encode_redeem_witness;
    use super::unbound_issue::encode_unbound_issue_witness;
    use super::unbound_redeem::encode_unbound_redeem_witness;
    use super::*;

    pub fn issue_witness(t: &PendingToken, ctx_iss: &Context, ctx_red: &Context) -> Vec<u8> {
        encode_issue_witness(&t.nf, ctx_iss, ctx_red, &t.r)
    }
    pub fn pending_nf_r(t: &PendingToken) -> (Nullifier, [u8; 16], Commitment) {
        (t.nf, t.r, t.t)
    }
    pub fn redeem_witness(t: &Token, ctx_iss: &Context, ctx_red: &Context, i: usize) -> Vec<u8> {
        encode_redeem_witness(&t.nf, ctx_iss, ctx_red, &t.r, &t.s, i)
    }
    pub fn unbound_issue_witness(t: &PendingUnboundToken, ctx_iss: &Context) -> Vec<u8> {
        encode_unbound_issue_witness(&t.nf_key, ctx_iss, &t.r)
    }
    pub fn pending_unbound(t: &PendingUnboundToken) -> ([u8; 16], [u8; 16], Commitment) {
        (t.nf_key, t.r, t.t)
    }
    pub fn unbound_redeem_witness(t: &UnboundToken, ctx_iss: &Context, ctx_red: &Context, i: usize) -> Vec<u8> {
        encode_unbound_redeem_witness(&t.nf_key, ctx_iss, ctx_red, &t.r, &t.s, i)
    }
    pub fn derive_nf(t: &UnboundToken, ctx_red: &Context) -> Nullifier {
        derive(&t.nf_key, ctx_red)
    }
}
