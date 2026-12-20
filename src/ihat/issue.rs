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

//! Proof-free endorsement issuance.

use super::*;

pub const ISSUE_REQUEST_BYTES: usize = COMMITMENT_BYTES;

/// Generate a proof-free IHAT issuance request for the given issuance context.
pub fn issue_request(ctx_iss: &Context, rng: &mut (impl CryptoRng + ?Sized)) -> (PendingEndorsement, Vec<u8>) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(ctx_iss, &seed)
}

pub(super) fn issue_request_with_seed(ctx_iss: &Context, seed: &Seed) -> (PendingEndorsement, Vec<u8>) {
    let mut r = [0u8; R_BYTES];
    xof(&ISSUE_SEED_DST, seed).squeeze(&mut r);
    let c = commit(&r);
    (PendingEndorsement { r, c, ctx_iss: *ctx_iss }, c.to_vec())
}

/// Respond to an issue request for the issuance context with the Anchor's issuance key.
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length, and
/// [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(sk: &IssueKey, request: &[u8], ctx_iss: &Context) -> Result<IssueResponse, Error> {
    let Ok(c): Result<Commitment, _> = request.try_into() else {
        return Err(Error::InvalidRequest);
    };
    sk.derive_preimage(&tag(&c, ctx_iss)).map_err(|_| Error::SigningFailed)
}

impl PendingEndorsement {
    /// Finalize issuance with the issuing Anchor's verification key.
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the Client's commitment and issuance context under `vk`. The pending
    /// endorsement is left intact so the caller can retry with a valid response.
    pub fn finalize_issue(&self, vk: &VerifyKey, response: &[u8]) -> Result<Endorsement, Error> {
        let Ok(s): Result<Preimage, _> = response.try_into() else {
            return Err(Error::InvalidResponse);
        };
        if vk.uov().eval(&s) != tag(&self.c, &self.ctx_iss) {
            return Err(Error::InvalidResponse);
        }
        Ok(Endorsement { r: self.r, s })
    }
}
