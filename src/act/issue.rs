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

//! Proof-free issuance of credentials with an initial balance assigned by the Moderator.
//!
//! Instead of proving `t = 0` with an issuance ZKP, the Client sends only the 32-byte commitment
//! `c` (the first 32 bytes of `Com(0, r)`). The Moderator samples a fresh signing salt and signs
//! `Tag(c, initial_balance, salt, ctx_cred, is_init = 1)`, domain-separating freshly issued
//! credentials from change credentials (`is_init = 0`).
//!
//! At spend time, `SpendRelation` treats `is_init` as a secret witness bit spliced into `Tag` and
//! enforces `is_init * t_j = 0` for all 64 bits of `t`. A client that cheats at issuance by
//! committing `t != 0` receives a valid signature on `is_init = 1`, which can never pass the spend
//! circuit (choosing `is_init = 1` fails `is_init * t = 0`; choosing `is_init = 0` fails the MAYO
//! signature check on `Tag`). Keeping `is_init` secret preserves unlinkability between first spends
//! and subsequent change spends.

use super::*;

/// Length of an issue request (the bare 32-byte commitment `c`).
pub const ISSUE_REQUEST_BYTES: usize = COMMITMENT_BYTES;

/// Generate a proof-free ACT issuance request for the given credential context.
///
/// The Moderator assigns the credential's initial balance in its response.
pub fn issue_request(ctx_cred: &Context, rng: &mut (impl CryptoRng + ?Sized)) -> (PendingCredential, Vec<u8>) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(ctx_cred, &seed)
}

pub(super) fn issue_request_with_seed(ctx_cred: &Context, seed: &Seed) -> (PendingCredential, Vec<u8>) {
    let r = expand_issue_seed(seed);
    let (c, _) = commit(0, &r);
    (PendingCredential { r, c, ctx_cred: *ctx_cred }, c.to_vec())
}

/// Issue an ACT for the given issuance request, assigning `initial_balance` as the initial balance.
/// Samples a fresh signing salt from `rng`.
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length, and
/// [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(
    sk: &IssueKey,
    request: &[u8],
    ctx_cred: &Context,
    initial_balance: Balance,
    rng: &mut (impl CryptoRng + ?Sized),
) -> Result<IssueResponse, Error> {
    if request.len() != ISSUE_REQUEST_BYTES {
        return Err(Error::InvalidRequest);
    }
    let mut salt = [0u8; SALT_BYTES];
    rng.fill_bytes(&mut salt);
    issue_response_with_salt(sk, request, ctx_cred, initial_balance, &salt)
}

pub(super) fn issue_response_with_salt(
    sk: &IssueKey,
    request: &[u8],
    ctx_cred: &Context,
    initial_balance: Balance,
    salt: &Salt,
) -> Result<IssueResponse, Error> {
    let Ok(c): Result<Commitment, _> = request.try_into() else {
        return Err(Error::InvalidRequest);
    };
    let s = sk.derive_preimage(&tag(&c, initial_balance, salt, ctx_cred, true)).map_err(|_| Error::SigningFailed)?;
    let mut response = [0u8; ISSUE_RESPONSE_BYTES];
    response[..BALANCE_BYTES].copy_from_slice(&initial_balance.to_le_bytes());
    response[BALANCE_BYTES..][..SALT_BYTES].copy_from_slice(salt);
    response[BALANCE_BYTES + SALT_BYTES..].copy_from_slice(&s);
    Ok(response)
}

impl PendingCredential {
    /// Finalize issuance with the Moderator's verification key. The credential's
    /// [`balance`](Credential::balance) is the initial balance assigned by the Moderator.
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the Client's commitment, credential context, and initial balance under `vk`.
    /// The pending credential is left intact so the caller can retry with a valid response.
    pub fn finalize_issue(&self, vk: &VerifyKey, response: &[u8]) -> Result<Credential, Error> {
        if response.len() != ISSUE_RESPONSE_BYTES {
            return Err(Error::InvalidResponse);
        }
        let initial_balance = u64::from_le_bytes(response[..BALANCE_BYTES].try_into().unwrap());
        let salt: Salt = response[BALANCE_BYTES..][..SALT_BYTES].try_into().unwrap();
        let s: Preimage = response[BALANCE_BYTES + SALT_BYTES..].try_into().unwrap();
        if vk.mayo().eval(&s) != tag(&self.c, initial_balance, &salt, &self.ctx_cred, true) {
            return Err(Error::InvalidResponse);
        }
        Ok(Credential { t: 0, r: self.r, x: initial_balance, is_init: true, salt, s })
    }
}
