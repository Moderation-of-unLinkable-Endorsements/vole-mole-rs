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

//! The [PoMFRIT] blind signature.
//!
//! A Client obtains a signature on a message from an Issuer, without the Issuer learning the
//! message or the signature. Anyone can then verify the signature with the Issuer's public key.
//! Unforgeability relies on the one-more preimage resistance of UOV.
//!
//! This is the optimized signature of Algorithm 2 of the paper [PoMFRIT], which avoids evaluating
//! the commitment in the VOLEitH circuit.
//!
//! # Domain Separation
//!
//! The blind signature is a building block for applications such as Privacy Pass tokens.
//! Internally, its domain separation tags identify the blind signature, not the application.
//! Applications should add domain separation to the message that's signed.
//!
//! Because the issuer signs the commitment without checking any properties of the message committed
//! to (as in the ACT and IHAT issuance proofs), PoMFRIT is especially to susceptible to attacks
//! from key reuse. Users need to make sure to use the issuer key for PoMFRIT only.
//!
//! # Example
//!
//! ```
//! use getrandom::{SysRng, rand_core::{Rng, UnwrapErr}};
//! use vole_mole::blind_sign;
//!
//! let mut rng = UnwrapErr(SysRng);
//!
//! let mut sk_bytes = [0; blind_sign::ISSUE_KEY_BYTES];
//! rng.fill_bytes(&mut sk_bytes);
//! let sk = blind_sign::IssueKey::new(&sk_bytes);
//! let vk = blind_sign::VerifyKey::new(sk.verify_key().as_bytes());
//!
//! // Client and Verifier agree on the digest of the challenge that triggered redemption.
//! let challenge_digest = [1; blind_sign::CHALLENGE_DIGEST_BYTES];
//!
//! // Issue.
//! let msg = b"hello";
//! let (pending, request) = blind_sign::issue_request(&vk, msg, &mut rng);
//! let response = blind_sign::issue_response(&sk, &request).unwrap();
//! let sig = pending.finalize_issue(&vk, &response, &challenge_digest).unwrap();
//!
//! // Verify.
//! blind_sign::verify(&vk, msg, &sig, &challenge_digest).expect("valid signature");
//! ```
//!
//! [PoMFRIT]: https://ia.cr/2026/109

mod issue;
mod verify;

pub use issue::{issue_request, issue_response};
pub use verify::verify;

use crate::circuit::add_bit_constraints;
use crate::circuit::uov::{Combination, qs_eval_combined_public_map};
use crate::dst::blind_sign::{
    COMBINE as COMBINE_DST, PROOF as PROOF_DST, REFRESHER as REFRESHER_DST, SEED as SEED_DST, TARGET as TARGET_DST,
};
use crate::read_array;
use crate::uov::{self, M, N, Preimage, Target};
use crate::voleith::block::Block;
use crate::voleith::gf128::{Wide, embed8};
use crate::voleith::hash::Shake128;
use crate::voleith::params::{Layout, QS_CHALLENGE_BYTES};
use crate::voleith::qs::Qs;
use crate::voleith::{self, Binding, PROVE_SEED_BYTES, PendingProof, ProveSeed, Relation};
use rand_core::CryptoRng;

crate::keypair::define_keypair!("An Issuer");

pub const VERSION: u8 = 0;
pub const ISSUE_REQUEST_BYTES: usize = M;
pub const ISSUE_RESPONSE_BYTES: usize = N;
pub const CHALLENGE_DIGEST_BYTES: usize = 32;
const REFRESHER_BYTES: usize = 32;
const SEED_BYTES: usize = 32;
const PENDING_PREFIX_BYTES: usize = SEED_BYTES + uov::PUBLIC_KEY_DIGEST_BYTES;

pub type IssueRequest = [u8; ISSUE_REQUEST_BYTES];
pub type IssueResponse = [u8; ISSUE_RESPONSE_BYTES];
pub type ChallengeDigest = [u8; CHALLENGE_DIGEST_BYTES];
type Refresher = [u8; REFRESHER_BYTES];
type Seed = [u8; SEED_BYTES];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    InvalidRequest,
    InvalidResponse,
    InvalidSignature,
    SigningFailed,
    InvalidEncoding,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::InvalidRequest => "PoMFRIT: invalid request",
            Error::InvalidResponse => "PoMFRIT: invalid response",
            Error::InvalidSignature => "PoMFRIT: invalid signature",
            Error::SigningFailed => "PoMFRIT: failed to derive signature",
            Error::InvalidEncoding => "PoMFRIT: invalid serialized encoding",
        })
    }
}

impl std::error::Error for Error {}

// The PoMFRIT relation (Algorithm 2):
//
//   Instance: h (UOV target), P (UOV public key)
//   Witness:  r (target mask), s (UOV preimage)
//   Constraint: P(s) = h + r
//
// We evaluate P directly on the committed GF(256) elements of s. Rather than checking each of the
// M components, we check a random linear combination l of them, with coefficients in GF(2^128)
// derived from the QuickSilver challenge (Section 8). Since P is quadratic, this constraint has
// degree 2. We also check that each bit of the witness is a bit.

const WIT_OFF_R: usize = 0;
const WIT_OFF_S: usize = WIT_OFF_R + M;
const WITNESS_BYTES: usize = WIT_OFF_S + N;

struct SigRelation<'a> {
    vk: &'a uov::PublicKey,
    h: Target,
    challenge_digest: ChallengeDigest,
}

impl Relation for SigRelation<'_> {
    type Params = voleith::Em128f;
    const DST: &'static [u8] = &PROOF_DST;
    const QS_DEGREE: usize = 2;

    // The witness begins with the target mask r, which the Issuer can derive once it knows the
    // target h. Reusing the witness VOLEs for the CRT masks would let it link redemption to
    // issuance.
    const REUSE_CRT_WITNESS: bool = false;

    fn witness_bytes(&self) -> usize {
        WITNESS_BYTES
    }

    // The witness is r || s. The target mask r is committed in VOLE generation, since its
    // correction is hashed into the target h, which fixes r before h is known. The signature s
    // is a preimage of h + r, so it's only known after VOLE generation and the Issuer's response.
    fn witness_prefix_bytes(&self) -> usize {
        M
    }

    fn hash_instance(&self, h: &mut Shake128) {
        h.update(self.vk.digest()).update(&self.h).update(&self.challenge_digest);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * WITNESS_BYTES);

        // l(P(s)) + l(h) + l(r) = 0.
        let l = Combination::new(chal2, &COMBINE_DST);
        let s: [Q::Val<1>; N] = core::array::from_fn(|i| q.witness_byte(WIT_OFF_S + i));
        let lp = qs_eval_combined_public_map(q, self.vk, &s, &l);
        let mut lr = q.val_const::<1>(Block::ZERO);
        let mut lh = Wide::zero();
        for k in 0..M {
            let r_k = q.witness_byte(WIT_OFF_R + k);
            lr = q.val_add(&lr, &q.val_scale(l.coeff(k), &r_k));
            lh.add_mul(l.coeff(k), embed8(self.h[k]));
        }
        let lrh = q.val_add(&lr, &q.val_const::<1>(lh.reduce()));
        let x = q.val_add(&lp, &q.val_lift::<1, 2>(&lrh));
        q.add_constraint::<2>(&x);
    }
}

const PROOF_LAYOUT: Layout = voleith::layout::<SigRelation>(WITNESS_BYTES);
const PROOF_BYTES: usize = PROOF_LAYOUT.proof_bytes;
const DELAYED: Binding<'static, SigRelation<'static>> = Binding::Delayed { witness_bytes: WITNESS_BYTES };

// The PoMFRIT signature consists of the VOLEitH proof and the refresher (rand). The verifier
// recomputes the refresher commitment (rand_com) from rand.
const SIG_OFF_PROOF: usize = 0;
const SIG_OFF_REFRESHER: usize = SIG_OFF_PROOF + PROOF_BYTES;
pub const SIGNATURE_BYTES: usize = SIG_OFF_REFRESHER + REFRESHER_BYTES;
const _: () = assert!(SIGNATURE_BYTES == 5611);

/// Appendix D.3: rand_com = H(rand)
fn commit_to_refresher(refresher: &Refresher) -> Refresher {
    let mut h = Shake128::new();
    h.update(&REFRESHER_DST).update(refresher);
    h.finalize()
}

/// Algorithm 2: h <- H(vk, pi1, msg), where pi1 is the output of VOLE generation (`chal1` and the
/// partial `proof`), including the correction of the target mask.
///
/// Unlike the paper, the Client samples r for the instance P(s) = h + r rather than borrowing it
/// from the VOLE generator. This simplifies PoMFRIT by not treating the borrowed VOLEs as a special
/// case, at the cost of sending M additional corrections in the proof. On the other hand, the
/// additional corrections must be bound to h, or the Client could easily forge many signatures for
/// the same target.
fn hash_to_target(vk: &uov::PublicKey, chal1: &[u8], proof: &[u8], msg: &[u8]) -> Target {
    let p = &PROOF_LAYOUT;
    let mut h = Shake128::new();
    h.update(&TARGET_DST)
        .update(vk.digest())
        .update(chal1)
        .update(&proof[p.off_vole_check..p.off_correction])
        .update(&proof[p.off_correction..p.off_correction + M])
        .update(msg);
    h.finalize()
}

/// The Client's state for the first step of signing, which is a deterministic function of the
/// public key, the message, and the Client's seed.
struct SigState {
    r: Target,
    h: Target,
    refresher: Refresher,
    pending: PendingProof<SigRelation<'static>>,
}

/// Algorithm 2, Sig1(), up to the masking of the target.
fn sign_start(vk: &uov::PublicKey, msg: &[u8], seed: &Seed) -> SigState {
    // Expand the seed into the prover seed (rho), the refresher, and the target mask (r). vk and
    // msg are absorbed, too: the VOLE commitment depends only on (r, rho), so the same seed for
    // another message or key would otherwise reuse it.
    let mut rho: ProveSeed = [0; PROVE_SEED_BYTES];
    let mut refresher: Refresher = [0; REFRESHER_BYTES];
    let mut r: Target = [0; M];
    let mut x = Shake128::new();
    x.update(&SEED_DST).update(seed).update(vk.digest()).update(msg);
    x.squeeze(&mut rho);
    x.squeeze(&mut refresher);
    x.squeeze(&mut r);

    // Line 4: Step 1 of proof generation (pi1). The witness prefix (r) is known; the instance
    // depends on pi1, and the witness suffix (s) comes from the Issuer's response.
    let refresher_com = commit_to_refresher(&refresher);
    let pending = voleith::vole_gen(DELAYED, &r, &rho, &refresher_com);

    // Line 5: Compute the target, binding it to pi1.
    let h = hash_to_target(vk, pending.chal1(), pending.partial_proof(), msg);
    SigState { r, h, refresher, pending }
}

/// Client state while awaiting the Issuer's issue response.
///
/// This type intentionally does not implement `Clone` to discourage finalizing the same pending
/// signature more than once.
pub struct PendingBlindSignature {
    seed: Seed,
    vk_digest: [u8; uov::PUBLIC_KEY_DIGEST_BYTES],
    msg: Vec<u8>,
    /// The first step of signing. This state is large, so don't serialize it and instead re-compute
    /// it from the seed and message.
    state: Option<Box<SigState>>,
}

impl core::fmt::Debug for PendingBlindSignature {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PendingBlindSignature").finish_non_exhaustive()
    }
}

impl PendingBlindSignature {
    /// Serialize the pending signature for persistent client storage: the 32-byte seed, the
    /// 32-byte issuer verification key digest, then the message.
    ///
    /// The output contains secret material and must be stored securely.
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.seed.as_slice(), &self.vk_digest, &self.msg].concat()
    }

    /// Deserialize a pending signature.
    ///
    /// The first step of proof generation is not serialized and is recomputed when
    /// [`Self::finalize_issue`] is called on the restored state.
    ///
    /// **Warning:** Treat the serialized state as single-use. Finalizing the same pending
    /// signature more than once, even from separate restorations, can compromise unlinkability.
    /// Once finalization succeeds, do not restore or reuse the stored state.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes` is shorter than the 64-byte fixed prefix.
    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() < PENDING_PREFIX_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let seed = read_array(&mut bytes);
        let vk_digest = read_array(&mut bytes);
        Ok(Self { seed, vk_digest, msg: bytes.to_vec(), state: None })
    }
}

#[cfg(test)]
mod tests;
