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

//! VOLE-ACT: An Anonymous Credit Token (ACT) from VOLE-in-the-Head and MAYO.
//!
//! The Moderator chooses the entire initial state of an ACT: the Client's starting balance.
//! This lets the Client obtain a credential without an issuance proof. Hiding any part of the
//! initial state from the Moderator would require adding an issuance proof akin to IHAT.
//!
//! Each spend consumes the credential and returns a new one with the updated balance. The Moderator
//! learns the amount spent, but not the balance, and can't link spends to each other or to
//! issuance. The Moderator can also refund an amount into the updated credential.
//!
//! Credentials are bound to a credential context `ctx_cred`, for example to limit the epoch in
//! which they were issued. Contexts are application-defined 32-byte values (for example, the hash
//! of a label) that the parties agree on out of band. Each spend is also bound to a 32-byte
//! `challenge_digest` (e.g., the hash of a request or spend challenge) so a spend proof cannot be
//! substituted against a different challenge.
//!
//! To prevent double spends, the Moderator must record the nullifier of each accepted spend and
//! reject repeats for as long as it accepts credentials under that key and credential context. In a
//! concurrent Moderator, checking and recording a verified nullifier must be atomic.
//!
//! # Example
//!
//! ```
//! use std::collections::HashSet;
//! use getrandom::{SysRng, rand_core::UnwrapErr};
//! use sha2::{Digest, Sha256};
//! use vole_mole::act;
//!
//! let mut rng = UnwrapErr(SysRng);
//!
//! let ctx_cred: act::Context = Sha256::digest(b"epoch 2026-10-06").into();
//!
//! // Setup: The Moderator generates a key pair and publishes its verification key. It remembers
//! // the nullifier of every credential that's spent, for as long as it accepts credentials for
//! // this key and credential context.
//! let sk = act::IssueKey::generate(&mut rng);
//! // Clients expand the published verification key.
//! let vk = &act::VerifyKey::new(sk.verify_key().as_bytes());
//! let mut spent = HashSet::new();
//!
//! // Issue.
//! //
//! // Client: Request a credential (no zero-knowledge proof required at issuance).
//! let (pending_credential, request) = act::issue_request(&ctx_cred, &mut rng);
//! // Moderator: Respond to a valid request, assigning an initial balance of 100.
//! let response = act::issue_response(&sk, &request, &ctx_cred, 100, &mut rng).expect("valid request");
//! // Client: Finalize the credential.
//! let credential = pending_credential.finalize_issue(vk, &response).unwrap();
//! assert_eq!(credential.balance(), Some(100));
//!
//! // Spend.
//! //
//! // Client and Moderator agree on the digest of the challenge that triggered the spend.
//! let challenge_digest = [1; act::CHALLENGE_DIGEST_BYTES];
//! // Client: Request to spend 30.
//! let (pending_spend, request) =
//!     credential.spend_request(vk, 30, &ctx_cred, &challenge_digest, &mut rng).unwrap();
//! // Moderator: Accept a valid spend of the expected amount, record the nullifier, and refund 5.
//! let pending_refund = act::verify_spend(vk, &request, &ctx_cred, &challenge_digest).expect("valid request");
//! assert_eq!(pending_refund.spend_amount(), 30);
//! assert!(spent.insert(*pending_refund.nullifier()));
//! let response = pending_refund.issue_refund(&sk, 5, &mut rng).unwrap();
//! // Client: Finalize the spend and keep the updated credential.
//! let credential = pending_spend.finalize_spend(vk, &response).unwrap();
//! assert_eq!(credential.balance(), Some(75));
//!
//! // A replayed request has the same nullifier, so the Moderator rejects it.
//! let pending_refund = act::verify_spend(vk, &request, &ctx_cred, &challenge_digest).unwrap();
//! assert!(spent.contains(pending_refund.nullifier()));
//! ```

mod issue;
mod spend;

pub use issue::{ISSUE_REQUEST_BYTES, issue_request, issue_response};
pub use spend::{SPEND_REQUEST_BYTES, SPEND_RESPONSE_BYTES, verify_spend};

use crate::circuit::keccak800::{
    self, InputMap, Params, State, init_state, init_state_with_fixed, input_map, qs_input,
};
use crate::circuit::mayo::{Combination, qs_combine_target, qs_eval_combined_public_map, witness_preimage};
use crate::circuit::{add_bit_constraints, add_output_constraints};
use crate::dst::act::{
    COM as COM_DST, ISSUE_SEED as ISSUE_SEED_DST, SPEND_COMBINE as SPEND_COMBINE_DST, SPEND_PROOF as SPEND_PROOF_DST,
    SPEND_SEED as SPEND_SEED_DST, TAG as TAG_DST,
};
use crate::dst::{Dst, Hash};
use crate::mayo::{self, PREIMAGE_BYTES, Preimage, TARGET_BYTES};
use crate::voleith::hash::Shake128;
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use crate::voleith::{self, PROVE_SEED_BYTES, ProveSeed, Relation};
use crate::{read_array, write_slice};
use rand_core::CryptoRng;

/// The proof parameters. Changing either changes the proof sizes and the wire
/// format, and so requires a new [`VERSION`].
type VoleithParams = voleith::Em128f;
type KeccakParams = keccak800::Small;

const OUTPUT_DEGREE: usize = KeccakParams::OUTPUT_DEGREE;
const COMMITTED_STATES_BYTES: usize = KeccakParams::COMMITTED_STATES_BYTES;

crate::keypair::define_keypair!("A Moderator");

pub const VERSION: u8 = 0;
pub type Balance = u64;
const BALANCE_BYTES: usize = 8;
const BALANCE_BITS: usize = 64;
pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 32;
pub const CHALLENGE_DIGEST_BYTES: usize = 32;
const COMMITMENT_BYTES: usize = 32;
const SALT_BYTES: usize = 16;
const SEED_BYTES: usize = 32;
const R_BYTES: usize = 24;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type ChallengeDigest = [u8; CHALLENGE_DIGEST_BYTES];
type Seed = [u8; SEED_BYTES];
type Commitment = [u8; COMMITMENT_BYTES];
type Salt = [u8; SALT_BYTES];
/// Length of an issue response.
pub const ISSUE_RESPONSE_BYTES: usize = BALANCE_BYTES + SALT_BYTES + PREIMAGE_BYTES;
pub type IssueResponse = [u8; ISSUE_RESPONSE_BYTES];
pub type SpendResponse = [u8; SPEND_RESPONSE_BYTES];
/// Length of a serialized [`Credential`].
pub const CREDENTIAL_BYTES: usize = BALANCE_BYTES + R_BYTES + BALANCE_BYTES + 1 + SALT_BYTES + PREIMAGE_BYTES;
/// Length of a serialized [`PendingCredential`].
pub const PENDING_CREDENTIAL_BYTES: usize = R_BYTES;
/// Length of a serialized [`PendingSpend`].
pub const PENDING_SPEND_BYTES: usize = BALANCE_BYTES + R_BYTES;
type Opening = [u8; R_BYTES];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    WrongModerator,
    InsufficientBalance,
    ChangeOverflow,
    InvalidRequest,
    InvalidResponse,
    SigningFailed,
    InvalidEncoding,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::WrongModerator => "VOLE-ACT: credential wasn't issued by this Moderator for this credential context",
            Error::InsufficientBalance => "VOLE-ACT: insufficient balance",
            Error::ChangeOverflow => "VOLE-ACT: change exceeds the largest balance value",
            Error::InvalidRequest => "VOLE-ACT: invalid request",
            Error::InvalidResponse => "VOLE-ACT: invalid response",
            Error::SigningFailed => "VOLE-ACT: failed to derive signature",
            Error::InvalidEncoding => "VOLE-ACT: invalid serialized encoding",
        })
    }
}

impl std::error::Error for Error {}

// Commitment and tag.

const COM_OFF_T: usize = 0;
const COM_OFF_R: usize = COM_OFF_T + BALANCE_BYTES;
const COM_END: usize = COM_OFF_R + R_BYTES;
const TAG_OFF_C: usize = 0;
const TAG_OFF_X: usize = TAG_OFF_C + COMMITMENT_BYTES;
const TAG_OFF_SALT: usize = TAG_OFF_X + BALANCE_BYTES;
const TAG_OFF_CTX: usize = TAG_OFF_SALT + SALT_BYTES;
const TAG_OFF_INIT: usize = TAG_OFF_CTX + CTX_BYTES;
const TAG_END: usize = TAG_OFF_INIT + 1;

/// The initial state of [`commit`], with `t` encoded in little-endian:
///
/// ```text
/// 0     8        32                                            96      100
/// +-----+--------+---------------------------------------------+-------+
/// | t   | r      | zeros                                       | DST   |
/// +-----+--------+---------------------------------------------+-------+
/// ```
fn com_state(t: Balance, r: &Opening) -> State {
    let mut s = init_state::<COM_END>(&COM_DST);
    s[COM_OFF_T..][..BALANCE_BYTES].copy_from_slice(&t.to_le_bytes());
    s[COM_OFF_R..][..R_BYTES].copy_from_slice(r);
    s
}

/// The initial state of [`tag`], with `x` encoded in little-endian and `is_init` encoded as
/// `0x01` for freshly issued credentials or `0x00` for change credentials:
///
/// ```text
/// 0          32    40    56           88        89       96      100
/// +----------+-----+------+------------+---------+--------+-------+
/// | c        | x   | salt | ctx_cred   | is_init | zeros  | DST   |
/// +----------+-----+------+------------+---------+--------+-------+
/// ```
fn tag_state(c: &Commitment, x: Balance, salt: &Salt, ctx_cred: &Context, is_init: bool) -> State {
    let mut s = init_state_with_fixed::<TAG_END, CTX_BYTES>(&TAG_DST);
    s[TAG_OFF_C..][..COMMITMENT_BYTES].copy_from_slice(c);
    s[TAG_OFF_X..][..BALANCE_BYTES].copy_from_slice(&x.to_le_bytes());
    s[TAG_OFF_SALT..][..SALT_BYTES].copy_from_slice(salt);
    s[TAG_OFF_CTX..][..CTX_BYTES].copy_from_slice(ctx_cred);
    s[TAG_OFF_INIT] = u8::from(is_init);
    s
}

/// The commitment and nullifier of a credential's state: bytes `0..32` (commitment `c`) and
/// `32..56` (nullifier `nf`) of Keccak-p[800, 12], the permutation of
/// [MiniSHAKE](https://eprint.iacr.org/2026/2363), applied to the encoded state.
///
/// Squeezing 56 bytes (448 bits) stays within MiniSHAKE's 68-byte single-block rate, leaving
/// 44 bytes (352 bits) of hidden output capacity alongside the 24-byte secret opening `r`.
fn commit(t: Balance, r: &Opening) -> (Commitment, Nullifier) {
    let out = keccak800::keccak_p800(com_state(t, r));
    (
        out[..COMMITMENT_BYTES].try_into().unwrap(),
        out[COMMITMENT_BYTES..COMMITMENT_BYTES + NF_BYTES].try_into().unwrap(),
    )
}

/// The MAYO target for a credential, a prefix of Keccak-p[800, 12] applied to the encoded inputs:
///
/// - `c`: The credential commitment.
/// - `x`: The initial balance at issuance or the refund for a change credential.
/// - `salt`: A fresh signing salt that.
/// - `ctx_cred`: The credential context to which the signature binds the credential.
/// - `is_init`: `true` for the initial issuance and `false` for re-issuance after a spend.
fn tag(c: &Commitment, x: Balance, salt: &Salt, ctx_cred: &Context, is_init: bool) -> mayo::Target {
    keccak800::keccak_p800(tag_state(c, x, salt, ctx_cred, is_init))[..TARGET_BYTES].try_into().unwrap()
}

// Credentials.

/// Expand an issuance seed into `r`.
fn expand_issue_seed(seed: &Seed) -> Opening {
    let mut h = Hash::new(&ISSUE_SEED_DST);
    h.update(seed);
    let mut h = h.xof();
    let mut r = [0u8; R_BYTES];
    h.squeeze(&mut r);
    r
}

/// Expand a spend seed into `(r, rho)`.
fn expand_spend_seed(seed: &Seed) -> (Opening, ProveSeed) {
    let mut h = Hash::new(&SPEND_SEED_DST);
    h.update(seed);
    let mut h = h.xof();
    let (mut r, mut rho) = ([0u8; R_BYTES], [0u8; PROVE_SEED_BYTES]);
    h.squeeze(&mut r);
    h.squeeze(&mut rho);
    (r, rho)
}

/// A VOLE-ACT credential with a spendable [`balance`](Credential::balance). A newly issued
/// credential starts with the initial balance assigned by the Moderator; an updated credential's
/// balance includes any refund.
///
/// Each credential can only be spent once: after sending a spend request, keep the credential only
/// as long as needed to retry sending the same request (see [`Credential::spend_request`]).
pub struct Credential {
    t: Balance,
    r: Opening,
    x: Balance,
    is_init: bool,
    salt: Salt,
    s: Preimage,
}

impl core::fmt::Debug for Credential {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Credential").finish_non_exhaustive()
    }
}

/// Client state while awaiting the Moderator's issue response.
///
/// Discard the pending credential once [`PendingCredential::finalize_issue`] succeeds. Finalizing
/// it again would produce a duplicate copy of a one-shot [`Credential`].
pub struct PendingCredential {
    r: Opening,
    c: Commitment,
    ctx_cred: Context,
}

impl core::fmt::Debug for PendingCredential {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PendingCredential").finish_non_exhaustive()
    }
}

/// Client state while awaiting the Moderator's spend response.
///
/// Discard the pending spend once [`PendingSpend::finalize_spend`] succeeds. Finalizing it again
/// would produce a duplicate copy of a one-shot [`Credential`].
pub struct PendingSpend {
    t: Balance,
    r: Opening,
    c: Commitment,
    ctx_cred: Context,
}

impl core::fmt::Debug for PendingSpend {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PendingSpend").finish_non_exhaustive()
    }
}

/// Moderator state for a spend request whose proof [`verify_spend`] has verified, awaiting
/// [`PendingRefund::issue_refund`].
///
/// Issue at most one refund per spend (see [`PendingRefund::issue_refund`]).
#[derive(Debug, PartialEq, Eq)]
pub struct PendingRefund {
    nf: Nullifier,
    d: Balance,
    c_next: Commitment,
    vk_digest: [u8; mayo::PUBLIC_KEY_DIGEST_BYTES],
    ctx_cred: Context,
}

impl PendingRefund {
    /// The nullifier of the spent credential.
    pub fn nullifier(&self) -> &Nullifier {
        &self.nf
    }

    /// The amount spent.
    pub fn spend_amount(&self) -> Balance {
        self.d
    }
}

impl Credential {
    /// The total balance available to spend, including any refund, or `None` if the balance
    /// exceeds `Balance::MAX`.
    ///
    /// When this returns `None`, a spend must spend enough that the remaining change fits in
    /// [`Balance`]; otherwise [`Credential::spend_request`] returns [`Error::ChangeOverflow`].
    pub fn balance(&self) -> Option<Balance> {
        self.t.checked_add(self.x)
    }

    /// Serialize the credential into a fixed-size byte array for persistent client storage.
    ///
    /// The output contains secret credential material and must be stored securely. When spending a
    /// persisted credential, atomically delete or replace its stored bytes (for example, with the
    /// serialized [`PendingSpend`]) so a crash or retry cannot spend the same credential twice.
    pub fn to_bytes(&self) -> [u8; CREDENTIAL_BYTES] {
        let mut out = [0u8; CREDENTIAL_BYTES];
        let mut dst = out.as_mut_slice();
        write_slice(&mut dst, &self.t.to_le_bytes());
        write_slice(&mut dst, &self.r);
        write_slice(&mut dst, &self.x.to_le_bytes());
        write_slice(&mut dst, &[u8::from(self.is_init)]);
        write_slice(&mut dst, &self.salt);
        write_slice(&mut dst, &self.s);
        debug_assert!(dst.is_empty());
        out
    }

    /// Deserialize a credential previously produced by [`Credential::to_bytes`].
    ///
    /// This does not verify the credential's MAYO signature against a Moderator verification key;
    /// only deserialize bytes from trusted, authenticated local storage.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes.len() != CREDENTIAL_BYTES`, if the encoded
    /// issuance flag is not `0` or `1`, or if an initial credential encodes a nonzero committed
    /// balance `t`.
    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, Error> {
        if bytes.len() != CREDENTIAL_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let t = u64::from_le_bytes(read_array(&mut bytes));
        let r = read_array(&mut bytes);
        let x = u64::from_le_bytes(read_array(&mut bytes));
        let [init_byte] = read_array(&mut bytes);
        let is_init = match init_byte {
            0 => false,
            1 => true,
            _ => return Err(Error::InvalidEncoding),
        };
        if is_init && t != 0 {
            return Err(Error::InvalidEncoding);
        }
        let salt = read_array(&mut bytes);
        let s = read_array(&mut bytes);
        debug_assert!(bytes.is_empty());
        Ok(Self { t, r, x, is_init, salt, s })
    }
}

impl PendingCredential {
    /// Serialize the pending credential into a fixed-size byte array for persistent client storage.
    ///
    /// The credential context is not included in the serialized bytes and must be supplied by the
    /// application to [`PendingCredential::from_bytes`].
    ///
    /// The output contains secret credential material and must be stored securely. Do not
    /// deserialize and finalize the same bytes more than once, as that would produce duplicate
    /// copies of a one-shot [`Credential`].
    pub fn to_bytes(&self) -> [u8; PENDING_CREDENTIAL_BYTES] {
        self.r
    }

    /// Deserialize a pending credential previously produced by [`PendingCredential::to_bytes`] for
    /// the application-supplied credential context `ctx_cred`, recomputing the commitment from the
    /// opening so inconsistent state is unrepresentable.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes.len() != PENDING_CREDENTIAL_BYTES`.
    pub fn from_bytes(mut bytes: &[u8], ctx_cred: &Context) -> Result<Self, Error> {
        if bytes.len() != PENDING_CREDENTIAL_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let r = read_array(&mut bytes);
        debug_assert!(bytes.is_empty());
        let (c, _) = commit(0, &r);
        Ok(Self { r, c, ctx_cred: *ctx_cred })
    }
}

impl PendingSpend {
    /// Serialize the pending spend into a fixed-size byte array for persistent client storage (for
    /// example, crash recovery while awaiting a spend response).
    ///
    /// The credential context is not included in the serialized bytes and must be supplied by the
    /// application to [`PendingSpend::from_bytes`].
    ///
    /// The output contains secret credential material and must be stored securely. Do not
    /// deserialize and finalize the same bytes more than once, as that would produce duplicate
    /// copies of a one-shot [`Credential`].
    pub fn to_bytes(&self) -> [u8; PENDING_SPEND_BYTES] {
        let mut out = [0u8; PENDING_SPEND_BYTES];
        let mut dst = out.as_mut_slice();
        write_slice(&mut dst, &self.t.to_le_bytes());
        write_slice(&mut dst, &self.r);
        debug_assert!(dst.is_empty());
        out
    }

    /// Deserialize a pending spend previously produced by [`PendingSpend::to_bytes`] for the
    /// application-supplied credential context `ctx_cred`, recomputing the commitment from the
    /// opening so inconsistent state is unrepresentable.
    ///
    /// Returns [`Error::InvalidEncoding`] if `bytes.len() != PENDING_SPEND_BYTES`.
    pub fn from_bytes(mut bytes: &[u8], ctx_cred: &Context) -> Result<Self, Error> {
        if bytes.len() != PENDING_SPEND_BYTES {
            return Err(Error::InvalidEncoding);
        }
        let t = u64::from_le_bytes(read_array(&mut bytes));
        let r = read_array(&mut bytes);
        debug_assert!(bytes.is_empty());
        let (c, _) = commit(t, &r);
        Ok(Self { t, r, c, ctx_cred: *ctx_cred })
    }
}

#[cfg(test)]
mod tests;
