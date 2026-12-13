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

//! Proof-free issuance of tokens with an initial credit assigned by the Issuer.
//!
//! The Client sends only the 32-byte commitment `c = Com(nf, ctx_iss, 0, r)`. The Issuer signs
//! `Tag(c, is_init = 1, t_init, ctx_iss)` without requiring a zero-knowledge proof at issuance:
//! `Tag` binds `ctx_iss` and separates initial tokens from change tokens (`is_init = 0`), and the
//! spend circuit enforces `is_init * t = 0`, so a malformed commitment with `t != 0` or a different
//! `ctx_iss` is unspendable. Because `is_init` is a secret witness bit during spending, initial
//! tokens remain unlinkable from change tokens.

use super::*;

/// Length of an issue request (the bare 32-byte commitment `c`).
pub const ISSUE_REQUEST_BYTES: usize = COMMITMENT_BYTES;

/// Generate an issue request for the issuance context. Returns the Client's pending token and the
/// request to send to the Issuer.
///
/// The request commits to a credit of 0. The Issuer assigns the initial credit in its response, as
/// the token's refund.
pub fn issue_request(ctx_iss: &Context, rng: &mut (impl CryptoRng + ?Sized)) -> (PendingToken, Vec<u8>) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(ctx_iss, &seed)
}

pub(super) fn issue_request_with_seed(ctx_iss: &Context, seed: &Seed) -> (PendingToken, Vec<u8>) {
    let (nf, r) = expand_issue_seed(seed);
    let c = commit(&nf, ctx_iss, 0, &r);
    (PendingToken { nf, r, ctx_iss: *ctx_iss, c }, c.to_vec())
}

/// Respond to an issue request for the issuance context with the Issuer's secret key, assigning
/// the token an initial credit of `t_init`.
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length, and
/// [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(
    sk: &SecretKey,
    request: &[u8],
    ctx_iss: &Context,
    t_init: Credits,
) -> Result<IssueResponse, Error> {
    let Ok(c): Result<Commitment, _> = request.try_into() else {
        return Err(Error::InvalidRequest);
    };
    let s = sk.derive_preimage(&tag(&c, true, t_init, ctx_iss)).map_err(|_| Error::SigningFailed)?;
    let mut response = [0u8; ISSUE_RESPONSE_BYTES];
    response[..CREDIT_BYTES].copy_from_slice(&t_init.to_le_bytes());
    response[CREDIT_BYTES..].copy_from_slice(&s);
    Ok(response)
}

impl PendingToken {
    /// Finalize issuance with the Issuer's public key. The token's balance is the initial credit
    /// assigned by the Issuer, held as its [`refund`](Token::refund).
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the Client's commitment, issuance context, and initial credit under `pk`. The
    /// pending token is left intact so the caller can retry with a valid response.
    pub fn finalize_issue(&self, pk: &PublicKey, response: &[u8]) -> Result<Token, Error> {
        if response.len() != ISSUE_RESPONSE_BYTES {
            return Err(Error::InvalidResponse);
        }
        let t_init = u64::from_le_bytes(response[..CREDIT_BYTES].try_into().unwrap());
        let s: Preimage = response[CREDIT_BYTES..].try_into().unwrap();
        if pk.uov().eval(&s) != tag(&self.c, true, t_init, &self.ctx_iss) {
            return Err(Error::InvalidResponse);
        }
        Ok(Token { nf: self.nf, t: 0, r: self.r, x: t_init, is_init: true, s })
    }
}
