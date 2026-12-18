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
//! An IHAT is an anonymous credential that we call an endorsement. A Client obtains an endorsement
//! from an Anchor (the issuer), then redeems it with a Moderator (the verifier). Redemption proves
//! that one of the Anchors in an [`AnchorSet`] issued the endorsement, without revealing which one,
//! and without linking the redemption to issuance.
//!
//! Endorsements are bound to an issuance context `ctx_iss` at issuance, for example to limit the
//! epoch in which they were issued. The redemption context `ctx_red` is chosen at redemption, for
//! example to identify the Moderator. An endorsement can be redeemed in any number of redemption
//! contexts, and up to `max_shows` times within each redemption context using a `show_index` in
//! `0..max_shows`. Each redemption yields a nullifier, which is the same for every redemption of an
//! endorsement with the same issuance context, redemption context, and show index, and unlinkable
//! across different redemption contexts or show indices.
//!
//! # Privacy Considerations
//!
//! If a malicious Moderator can choose the [`AnchorSet`] or `max_shows` adaptively per Client, it
//! can probe private Client state: shrinking or varying the Anchor Set leaks which Anchor issued
//! the endorsement, and varying `max_shows` leaks how many shows the Client has already used in
//! `ctx_red` (by observing whether the Client refuses to redeem). Higher-level protocols must
//! ensure that Clients and Moderators agree on a consistent [`RedeemConfig`] (`anchors`,
//! `ctx_iss`, `ctx_red`, and `max_shows`) across Clients rather than allowing per-Client probing.
//!
//! # Example
//!
//! ```
//! use std::collections::HashSet;
//! use getrandom::{SysRng, rand_core::UnwrapErr};
//! use sha2::{Digest, Sha256};
//! use vole_mole::ihat;
//!
//! let mut rng = UnwrapErr(SysRng);
//!
//! // Contexts are 32-byte values, for example the hash of an application-defined label.
//! let ctx_iss: ihat::Context = Sha256::digest(b"epoch 2026-10-06").into();
//! let ctx_red: ihat::Context = Sha256::digest(b"moderator a.test").into();
//! let max_shows: ihat::ShowCount = 2;
//!
//! // Setup: Each Anchor generates a key pair and publishes its verification key.
//! let anchor_sks: Vec<ihat::IssueKey> = (0..3).map(|_| ihat::IssueKey::generate(&mut rng)).collect();
//! // Clients and Moderators expand the published verification keys. Moderators accept
//! // redemptions from an Anchor Set, and remember the nullifier of every redemption
//! // they accept.
//! let anchor_vks: Vec<ihat::VerifyKey> =
//!     anchor_sks.iter().map(|sk| ihat::VerifyKey::new(sk.verify_key().as_bytes())).collect();
//! let anchors = ihat::AnchorSet::new(&anchor_vks).unwrap();
//! let config = ihat::RedeemConfig::new(&anchors, ctx_iss, ctx_red, max_shows).unwrap();
//! let mut redeemed = HashSet::new();
//!
//! // Issue.
//! //
//! // Client: Request an endorsement from Anchor 1.
//! let (pending_endorsement, request) = ihat::issue_request(&anchor_vks[1], &ctx_iss, &mut rng);
//! // Anchor: Respond to a valid request.
//! let response = ihat::issue_response(&anchor_sks[1], &request, &ctx_iss).expect("valid request");
//! // Client: Finalize the endorsement.
//! let endorsement = pending_endorsement.finalize_issue(&anchor_vks[1], &response).unwrap();
//!
//! // Redeem.
//! //
//! // Client and Moderator agree on the digest of the challenge that triggered redemption.
//! let challenge_digest = [1; ihat::CHALLENGE_DIGEST_BYTES];
//! // Client: Request first redemption (show_index = 0) of up to max_shows = 2.
//! let request0 = endorsement.redeem_request(&config, &challenge_digest, 0, &mut rng).unwrap();
//! // Moderator: Accept a valid redemption and record its nullifier.
//! let nf0 = ihat::finalize_redeem(&config, &request0, &challenge_digest).expect("valid request");
//! assert!(redeemed.insert(nf0));
//!
//! // Client: Request second redemption (show_index = 1) in the same context.
//! let request1 = endorsement.redeem_request(&config, &challenge_digest, 1, &mut rng).unwrap();
//! let nf1 = ihat::finalize_redeem(&config, &request1, &challenge_digest).expect("valid request");
//! assert!(redeemed.insert(nf1));
//!
//! // A replayed request has the same nullifier, so the Moderator rejects it.
//! let nf = ihat::finalize_redeem(&config, &request0, &challenge_digest).expect("valid request");
//! assert!(!redeemed.insert(nf));
//! ```

mod issue;
mod redeem;

pub use issue::{ISSUE_REQUEST_BYTES, issue_request, issue_response};
pub use redeem::{finalize_redeem, redeem_request_bytes};

use crate::circuit::keccak800::{self, InputMap, Params, State, init_state, input_map, qs_byte, qs_input};
use crate::circuit::uov::{Combination, qs_eval_combined_public_map};
use crate::circuit::{add_bit_constraints, add_output_constraints};
use crate::dst::ihat::{
    COM as COM_DST, DERIVE as DERIVE_DST, ISSUE_PROOF as ISSUE_PROOF_DST, ISSUE_SEED as ISSUE_SEED_DST,
    REDEEM_COMBINE as REDEEM_COMBINE_DST, REDEEM_PROOF as REDEEM_PROOF_DST, REDEEM_SEED as REDEEM_SEED_DST,
};
use crate::dst::{Dst, Hash};
use crate::uov::{self, M, N, Preimage};
use crate::voleith::block::Block;
use crate::voleith::hash::Shake128;
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use crate::voleith::{self, PROVE_SEED_BYTES, ProveSeed, Relation};
use crate::{read_array, write_slice};
use rand_core::CryptoRng;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

/// The proof parameters. Changing either changes the proof sizes and the wire
/// format, and so requires a new [`VERSION`].
type VoleithParams = voleith::Em128f;
type KeccakParams = keccak800::Small;

const OUTPUT_DEGREE: usize = KeccakParams::OUTPUT_DEGREE;
const COMMITTED_STATES_BYTES: usize = KeccakParams::COMMITTED_STATES_BYTES;

crate::keypair::define_keypair!("An Anchor");

pub const VERSION: u8 = 0;
pub type ShowCount = u16;
pub type ShowIndex = u16;
const SHOW_INDEX_BYTES: usize = 2;
const SHOW_INDEX_BITS: usize = 16;
pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 32;
pub const CHALLENGE_DIGEST_BYTES: usize = 32;
const SEED_BYTES: usize = 32;
// Endorsements can share a context, so one guess for `r` can be checked against many targets.
// With 192 bits, generic classical search still costs about 2^128 guesses for 2^64 targets.
const R_BYTES: usize = 24;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type ChallengeDigest = [u8; CHALLENGE_DIGEST_BYTES];
type Seed = [u8; SEED_BYTES];
/// Length of an issue response.
pub const ISSUE_RESPONSE_BYTES: usize = N;
pub type IssueResponse = [u8; ISSUE_RESPONSE_BYTES];
/// Length of a serialized [`Endorsement`].
pub const ENDORSEMENT_BYTES: usize = R_BYTES + N;
/// Length of a serialized [`PendingEndorsement`].
pub const PENDING_ENDORSEMENT_BYTES: usize = R_BYTES;
type Commitment = uov::Target;
type Opening = [u8; R_BYTES];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    InvalidAnchorSet,
    InvalidEndorsement,
    InvalidRequest,
    InvalidResponse,
    SigningFailed,
    InvalidEncoding,
    ZeroMaxShows,
    ShowIndexOutOfRange,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::InvalidAnchorSet => "VOLE-IHAT: invalid Anchor Set",
            Error::InvalidEndorsement => "VOLE-IHAT: invalid endorsement",
            Error::InvalidRequest => "VOLE-IHAT: invalid request",
            Error::InvalidResponse => "VOLE-IHAT: invalid response",
            Error::SigningFailed => "VOLE-IHAT: failed to derive signature",
            Error::InvalidEncoding => "VOLE-IHAT: invalid serialized encoding",
            Error::ZeroMaxShows => "VOLE-IHAT: maximum shows must be positive",
            Error::ShowIndexOutOfRange => "VOLE-IHAT: show index must be less than maximum shows",
        })
    }
}

impl std::error::Error for Error {}

// Commitments.

const COM_OFF_R: usize = 0;
const COM_OFF_CTX_ISS: usize = COM_OFF_R + R_BYTES;
const COM_END: usize = COM_OFF_CTX_ISS + CTX_BYTES;
const DERIVE_OFF_R: usize = 0;
const DERIVE_OFF_CTX_RED: usize = DERIVE_OFF_R + R_BYTES;
const DERIVE_OFF_SHOW_INDEX: usize = DERIVE_OFF_CTX_RED + CTX_BYTES;
const DERIVE_END: usize = DERIVE_OFF_SHOW_INDEX + SHOW_INDEX_BYTES;

fn put(state: &mut State, off: usize, b: &[u8]) {
    state[off..off + b.len()].copy_from_slice(b);
}

/// The initial state of [`commit`]:
///
/// ```text
/// 0       24         56                               96      100
/// +-------+----------+--------------------------------+-------+
/// | r     | ctx_iss  | zeros                          | DST   |
/// +-------+----------+--------------------------------+-------+
/// ```
fn com_state(r: &Opening, ctx_iss: &Context) -> State {
    let mut s = init_state::<COM_END>(&COM_DST);
    put(&mut s, COM_OFF_R, r);
    put(&mut s, COM_OFF_CTX_ISS, ctx_iss);
    s
}

/// The initial state of [`derive`], with the show index (`i`) encoded in little-endian. The
/// commitment opening `r` doubles as the nullifier key: the commitment binds it, and the distinct
/// DST separates the nullifier from the commitment.
///
/// ```text
/// 0       24         56  58                           96      100
/// +-------+----------+---+----------------------------+-------+
/// | r     | ctx_red  | i | zeros                      | DST   |
/// +-------+----------+---+----------------------------+-------+
/// ```
fn derive_state(r: &Opening, ctx_red: &Context, show_index: ShowIndex) -> State {
    let mut s = init_state::<DERIVE_END>(&DERIVE_DST);
    put(&mut s, DERIVE_OFF_R, r);
    put(&mut s, DERIVE_OFF_CTX_RED, ctx_red);
    put(&mut s, DERIVE_OFF_SHOW_INDEX, &show_index.to_le_bytes());
    s
}

fn prefix<const K: usize>(s: &State) -> [u8; K] {
    s[..K].try_into().unwrap()
}

fn commit(r: &Opening, ctx_iss: &Context) -> Commitment {
    prefix(&keccak800::keccak_p800(com_state(r, ctx_iss)))
}

fn derive(r: &Opening, ctx_red: &Context, show_index: ShowIndex) -> Nullifier {
    prefix(&keccak800::keccak_p800(derive_state(r, ctx_red, show_index)))
}

// Shared constraints.

/// Maximum QuickSilver constraint degree of a redemption proof: at least 16 for the direct
/// show-index range check, or higher when `KeccakParams` requires it (32 for `keccak800::Small`).
const REDEEM_QS_DEGREE: usize = if KeccakParams::QS_DEGREE > 16 { KeccakParams::QS_DEGREE } else { 16 };
/// Maximum binary-selector width so the muxed degree-2 UOV evaluation fits in `REDEEM_QS_DEGREE`.
const MAX_SELECTOR_BITS: usize = REDEEM_QS_DEGREE - 2;
/// Maximum number of Anchors in an [`AnchorSet`] (`2^MAX_SELECTOR_BITS`).
const MAX_ANCHORS: usize = 1 << MAX_SELECTOR_BITS;

/// Number of bits in the binary index of the issuing Anchor among `num_anchors > 0`.
const fn selector_bits(num_anchors: usize) -> usize {
    if num_anchors <= 1 { 0 } else { (num_anchors - 1).ilog2() as usize + 1 }
}

/// Length in bytes of the binary-index selector for `num_anchors` Anchors. Unused high bits in the
/// last byte are constrained to be zero.
const fn selector_bytes(num_anchors: usize) -> usize {
    selector_bits(num_anchors).div_ceil(8)
}

fn encode_selector(b: &mut [u8], num_anchors: usize, i: usize) {
    let n = selector_bytes(num_anchors);
    let le = (i as u32).to_le_bytes();
    b[..n].copy_from_slice(&le[..n]);
}

/// One LSB-to-MSB step of strict less-than `idx < bound` (degree `E = D + 1`).
#[inline(never)]
fn lt_step<Q: Qs, const D: usize, const E: usize>(
    q: &Q,
    lt: &Q::Bit<D>,
    idx_bit: &Q::Bit<1>,
    bound_bit: bool,
) -> Q::Bit<E> {
    let not_idx = q.bit_add_one(idx_bit);
    if bound_bit {
        q.bit_add(&q.bit_lift::<1, E>(&not_idx), &q.bit_mul::<1, D, E>(idx_bit, lt))
    } else {
        q.bit_mul::<1, D, E>(&not_idx, lt)
    }
}

#[inline(never)]
fn constrain_lt_final<Q: Qs, const D: usize>(q: &mut Q, lt: &Q::Bit<D>) {
    q.add_constraint::<D>(&q.bit_to_val(&q.bit_add_one(lt)));
}

/// Constrain the `k`-bit binary index `bits` (`2 <= k <= 30`) to satisfy `idx < num_anchors`.
// Keep per-step helpers out-of-line so all 29 degree instantiations aren't flattened into one
// function (which exceeds Wasm's 50,000-local limit under non-SIMD release/doctest builds).
#[inline(never)]
fn constrain_index_lt<Q: Qs>(q: &mut Q, bits: &[Q::Bit<1>], num_anchors: usize) {
    if num_anchors.is_power_of_two() {
        return;
    }
    let lt = if num_anchors & 1 == 1 { q.bit_add_one(&bits[0]) } else { q.bit_const::<1>(false) };
    macro_rules! steps {
        ($lt:ident; $(($j:expr, $d:expr, $e:expr)),* $(,)?) => {
            $(
                let $lt = lt_step::<Q, $d, $e>(q, &$lt, &bits[$j], (num_anchors >> $j) & 1 == 1);
                if bits.len() == $e {
                    constrain_lt_final::<Q, $e>(q, &$lt);
                    return;
                }
            )*
            unreachable!("selector exceeds MAX_SELECTOR_BITS");
        };
    }
    steps!(
        lt;
        (1, 1, 2), (2, 2, 3), (3, 3, 4), (4, 4, 5), (5, 5, 6), (6, 6, 7), (7, 7, 8), (8, 8, 9),
        (9, 9, 10), (10, 10, 11), (11, 11, 12), (12, 12, 13), (13, 13, 14), (14, 14, 15), (15, 15, 16),
        (16, 16, 17), (17, 17, 18), (18, 18, 19), (19, 19, 20), (20, 20, 21), (21, 21, 22), (22, 22, 23),
        (23, 23, 24), (24, 24, 25), (25, 25, 26), (26, 26, 27), (27, 27, 28), (28, 28, 29), (29, 29, 30),
    );
}

/// Constrain the binary-index selector of the issuing Anchor among `num_anchors > 0` to be a valid
/// bit-string in `0..num_anchors` with zero padding bits. Returns the `ceil(log2(num_anchors))`
/// index bits (LSB first).
fn add_selector_constraints<Q: Qs>(q: &mut Q, num_anchors: usize, wit_off_b: usize) -> Vec<Q::Bit<1>> {
    let k = selector_bits(num_anchors);
    assert!(k <= MAX_SELECTOR_BITS);
    let total = 8 * selector_bytes(num_anchors);
    let mut bits = Vec::with_capacity(k);
    for j in 0..k {
        let bj = q.witness_bit(8 * wit_off_b + j);
        q.add_bit_constraint(&bj);
        bits.push(bj);
    }
    for j in k..total {
        let z = q.witness_bit(8 * wit_off_b + j);
        q.add_constraint::<1>(&q.bit_to_val(&z));
    }
    constrain_index_lt(q, &bits, num_anchors);
    bits
}

/// One level of a binary multiplexer selecting even (`b = 0`) or odd (`b = 1`) entries.
#[inline(never)]
fn mux_level<Q: Qs, const D: usize, const E: usize>(q: &Q, vals: &[Q::Val<D>], b: &Q::Bit<1>) -> Vec<Q::Val<E>> {
    let mut out = Vec::with_capacity(vals.len().div_ceil(2));
    let mut i = 0;
    while i < vals.len() {
        let lo = &vals[i];
        let v = if i + 1 < vals.len() {
            let diff = q.val_add(lo, &vals[i + 1]);
            q.val_add(&q.val_lift::<D, E>(lo), &q.bit_val_mul::<1, D, E>(b, &diff))
        } else {
            q.bit_val_mul::<1, D, E>(&q.bit_add_one(b), lo)
        };
        out.push(v);
        i += 2;
    }
    out
}

#[inline(never)]
fn constrain_sig_eq<Q: Qs, const D: usize, const E: usize>(q: &mut Q, lq: &Q::Val<D>, lout: &Q::Val<OUTPUT_DEGREE>) {
    let x = q.val_add(&q.val_lift::<OUTPUT_DEGREE, E>(lout), &q.val_lift::<D, E>(lq));
    q.add_constraint::<E>(&x);
}

/// Select `vals[idx]` via a binary mux tree over the LSB-first index bits `bits` and constrain it
/// to equal `lout`.
// Keep per-level helpers out-of-line so all 30 mux levels aren't flattened into one function
// (which exceeds Wasm's 50,000-local limit under non-SIMD release/doctest builds).
#[inline(never)]
fn mux_constrain_eq<Q: Qs>(q: &mut Q, vals: Vec<Q::Val<2>>, bits: &[Q::Bit<1>], lout: &Q::Val<OUTPUT_DEGREE>) {
    if bits.is_empty() {
        constrain_sig_eq::<Q, 2, { if 2 > OUTPUT_DEGREE { 2 } else { OUTPUT_DEGREE } }>(q, &vals[0], lout);
        return;
    }
    macro_rules! levels {
        ($vals:ident; $(($j:expr, $d:expr, $e:expr)),* $(,)?) => {
            $(
                let $vals = mux_level::<Q, $d, $e>(q, &$vals, &bits[$j]);
                if bits.len() == $j + 1 {
                    constrain_sig_eq::<Q, $e, { if $e > OUTPUT_DEGREE { $e } else { OUTPUT_DEGREE } }>(
                        q,
                        &$vals[0],
                        lout,
                    );
                    return;
                }
            )*
            unreachable!("selector exceeds MAX_SELECTOR_BITS");
        };
    }
    levels!(
        vals;
        (0, 2, 3), (1, 3, 4), (2, 4, 5), (3, 5, 6), (4, 6, 7), (5, 7, 8), (6, 8, 9), (7, 9, 10),
        (8, 10, 11), (9, 11, 12), (10, 12, 13), (11, 13, 14), (12, 14, 15), (13, 15, 16), (14, 16, 17),
        (15, 17, 18), (16, 18, 19), (17, 19, 20), (18, 20, 21), (19, 21, 22), (20, 22, 23), (21, 23, 24),
        (22, 24, 25), (23, 25, 26), (24, 26, 27), (25, 27, 28), (26, 28, 29), (27, 29, 30), (28, 30, 31),
        (29, 31, 32),
    );
}

/// l(Q(s)) = l(out[0..M]) for the selected Anchor's public map Q, with l derived from chal2.
#[allow(clippy::too_many_arguments)]
fn add_signature_constraint<Q: Qs>(
    q: &mut Q,
    anchors: &[&uov::PublicKey],
    idx_bits: &[Q::Bit<1>],
    wit_off_s: usize,
    out: &[Q::Bit<OUTPUT_DEGREE>],
    chal2: &[u8; QS_CHALLENGE_BYTES],
    dst: &Dst,
) {
    let l = Combination::new(chal2, dst);
    let s: [Q::Val<1>; N] = core::array::from_fn(|i| q.witness_byte(wit_off_s + i));
    let lps: Vec<Q::Val<2>> = anchors.iter().map(|vk| qs_eval_combined_public_map(q, vk, &s, &l)).collect();
    let mut lout = q.val_const::<OUTPUT_DEGREE>(Block::ZERO);
    for k in 0..M {
        let byte = qs_byte::<Q, OUTPUT_DEGREE>(q, out, k);
        lout = q.val_add(&lout, &q.val_scale(l.coeff(k), &byte));
    }
    mux_constrain_eq(q, lps, idx_bits, &lout);
}

struct RedeemInstance<'a> {
    anchors: &'a [&'a uov::PublicKey],
    nf: Nullifier,
    ctx_iss: Context,
    ctx_red: Context,
    challenge_digest: ChallengeDigest,
    max_shows: ShowCount,
}

impl RedeemInstance<'_> {
    fn hash(&self, h: &mut Shake128) {
        h.update(&(self.anchors.len() as u32).to_le_bytes());
        for vk in self.anchors {
            h.update(vk.digest());
        }
        h.update(&self.nf)
            .update(&self.ctx_iss)
            .update(&self.ctx_red)
            .update(&self.challenge_digest)
            .update(&self.max_shows.to_le_bytes());
    }
}

// Endorsements and Anchor Sets.

fn xof(dst: &Dst, seed: &Seed) -> Shake128 {
    let mut h = Hash::new(dst);
    h.update(seed);
    h.xof()
}

fn expand_redeem_seed(dst: &Dst, seed: &Seed) -> ProveSeed {
    let mut rho = [0u8; PROVE_SEED_BYTES];
    xof(dst, seed).squeeze(&mut rho);
    rho
}

/// A non-empty, ordered set of distinct Anchor (issuer) verification keys.
///
/// Order is significant: the keys are hashed in order into the redemption proof transcript, so the
/// Client and Moderator must construct their [`AnchorSet`] with keys in the exact same order.
///
/// The redemption proof—and therefore the redemption request size (see [`redeem_request_bytes`])—depends
/// on the number of Anchors in the set.
#[derive(Clone)]
pub struct AnchorSet<'a> {
    keys: Vec<&'a uov::PublicKey>,
}

impl<'a> AnchorSet<'a> {
    /// Construct an Anchor Set from an ordered sequence of distinct verification keys.
    ///
    /// Order is preserved and bound into redemption proofs; the Client and Moderator must pass the
    /// keys in the exact same order.
    ///
    /// Returns [`Error::InvalidAnchorSet`] if `keys` is empty, has more than `2^30` keys, or has a
    /// repeated key.
    pub fn new(keys: impl IntoIterator<Item = &'a VerifyKey>) -> Result<Self, Error> {
        let keys: Vec<_> = keys.into_iter().map(VerifyKey::uov).collect();
        if keys.is_empty() || keys.len() > MAX_ANCHORS {
            return Err(Error::InvalidAnchorSet);
        }
        let mut digests: Vec<_> = keys.iter().map(|vk| vk.digest()).collect();
        digests.sort_unstable();
        if digests.windows(2).any(|d| d[0] == d[1]) {
            return Err(Error::InvalidAnchorSet);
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
        for (u, vk) in self.keys.iter().enumerate() {
            let eq = t.ct_eq(&vk.eval(s));
            i.conditional_assign(&(u as u64), eq);
            found |= eq;
        }
        if bool::from(found) { Ok(i as usize) } else { Err(Error::InvalidEndorsement) }
    }
}

/// Parameters agreed upon out of band by the Client and Moderator for redemption.
///
/// # Privacy Considerations
///
/// Allowing an untrusted Moderator to vary `anchors` or `max_shows` per Client creates a privacy
/// probing vector: shrinking or varying `anchors` can narrow down which Anchor issued the
/// endorsement, and varying `max_shows` can reveal how many shows a Client has already used in
/// `ctx_red` based on whether the Client refuses to redeem. Higher-level protocols should ensure
/// that `anchors` and `max_shows` are fixed or authenticated across Clients rather than chosen
/// adaptively per request.
#[derive(Clone, Copy)]
pub struct RedeemConfig<'a> {
    anchors: &'a AnchorSet<'a>,
    ctx_iss: Context,
    ctx_red: Context,
    max_shows: ShowCount,
}

impl<'a> RedeemConfig<'a> {
    /// Construct a redemption configuration for `anchors`, `ctx_iss`, `ctx_red`, and per-context
    /// show limit `max_shows`.
    ///
    /// Returns [`Error::ZeroMaxShows`] if `max_shows` is 0.
    pub fn new(
        anchors: &'a AnchorSet<'a>,
        ctx_iss: Context,
        ctx_red: Context,
        max_shows: ShowCount,
    ) -> Result<Self, Error> {
        if max_shows == 0 {
            return Err(Error::ZeroMaxShows);
        }
        Ok(Self { anchors, ctx_iss, ctx_red, max_shows })
    }

    pub fn anchors(&self) -> &'a AnchorSet<'a> {
        self.anchors
    }

    pub fn ctx_iss(&self) -> &Context {
        &self.ctx_iss
    }

    pub fn ctx_red(&self) -> &Context {
        &self.ctx_red
    }

    pub fn max_shows(&self) -> ShowCount {
        self.max_shows
    }
}

/// Client state while awaiting the Anchor's issue response.
///
/// This type intentionally does not implement `Clone` to discourage finalizing the same pending
/// endorsement more than once.
pub struct PendingEndorsement {
    r: Opening,
    t: Commitment,
}

impl core::fmt::Debug for PendingEndorsement {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PendingEndorsement").finish_non_exhaustive()
    }
}

impl PendingEndorsement {
    /// Serialize the pending endorsement into a fixed-size byte array for persistent client
    /// storage.
    ///
    /// The issuance context is not included in the serialized bytes and must be supplied by the
    /// application to [`PendingEndorsement::from_bytes`].
    ///
    /// The output contains secret endorsement material and must be stored securely.
    pub fn to_bytes(&self) -> [u8; PENDING_ENDORSEMENT_BYTES] {
        let mut out = [0u8; PENDING_ENDORSEMENT_BYTES];
        let mut dst = out.as_mut_slice();
        write_slice(&mut dst, &self.r);
        debug_assert!(dst.is_empty());
        out
    }

    /// Deserialize a pending endorsement previously produced by [`PendingEndorsement::to_bytes`]
    /// for the application-supplied issuance context `ctx_iss`, recomputing the commitment from the
    /// opening so inconsistent state is unrepresentable.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes.len() != PENDING_ENDORSEMENT_BYTES`.
    pub fn from_bytes(mut bytes: &[u8], ctx_iss: &Context) -> Result<Self, Error> {
        if bytes.len() != PENDING_ENDORSEMENT_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let r = read_array(&mut bytes);
        debug_assert!(bytes.is_empty());
        let t = commit(&r, ctx_iss);
        Ok(Self { r, t })
    }
}

/// A VOLE-IHAT endorsement.
#[derive(Clone)]
pub struct Endorsement {
    r: Opening,
    s: Preimage,
}

impl core::fmt::Debug for Endorsement {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Endorsement").finish_non_exhaustive()
    }
}

impl Endorsement {
    /// Serialize the endorsement into a fixed-size byte array for persistent client storage.
    ///
    /// The output contains secret endorsement material and must be stored securely.
    pub fn to_bytes(&self) -> [u8; ENDORSEMENT_BYTES] {
        let mut out = [0u8; ENDORSEMENT_BYTES];
        let mut dst = out.as_mut_slice();
        write_slice(&mut dst, &self.r);
        write_slice(&mut dst, &self.s);
        debug_assert!(dst.is_empty());
        out
    }

    /// Deserialize an endorsement previously produced by [`Endorsement::to_bytes`].
    ///
    /// This does not verify the endorsement's UOV signature against an Anchor verification key;
    /// only deserialize bytes from trusted, authenticated local storage.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes.len() != ENDORSEMENT_BYTES`.
    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != ENDORSEMENT_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let r = read_array(&mut bytes);
        let s = read_array(&mut bytes);
        debug_assert!(bytes.is_empty());
        Ok(Self { r, s })
    }
}

#[cfg(test)]
mod tests;
