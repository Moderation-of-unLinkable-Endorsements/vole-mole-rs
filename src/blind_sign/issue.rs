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

use super::*;

/// Request issuance of a blind signature for the given message from an Issuer with verification key `vk`.
/// Returns the Client's pending signature and the outbound request.
///
/// Panics if `msg` is longer than `u32::MAX` bytes.
pub fn issue_request(
    vk: &VerifyKey,
    msg: &[u8],
    rng: &mut (impl CryptoRng + ?Sized),
) -> (PendingBlindSignature, IssueRequest) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(vk.mayo(), msg, &seed)
}

pub(super) fn issue_request_with_seed(
    vk: &mayo::PublicKey,
    msg: &[u8],
    seed: &Seed,
) -> (PendingBlindSignature, IssueRequest) {
    let st = sign_start(vk, msg, seed);
    let t: IssueRequest = core::array::from_fn(|i| st.h[i] ^ st.r[i]);
    (PendingBlindSignature { seed: *seed, vk_digest: *vk.digest(), msg: msg.to_vec(), state: Some(Box::new(st)) }, t)
}

/// Respond to an issue request with the Issuer's secret key.
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length, and
/// [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(sk: &IssueKey, request: &[u8]) -> Result<IssueResponse, Error> {
    let t = request.try_into().map_err(|_| Error::InvalidRequest)?;
    sk.derive_preimage(t).map_err(|_| Error::SigningFailed)
}

impl PendingBlindSignature {
    /// Finalize issuance and return the blind signature. `challenge_digest` binds the challenge
    /// that triggered redemption to the signature; the Verifier must verify with the same
    /// `challenge_digest`. It's only bound in the final step of proof generation, so the Client
    /// may defer finalizing until the challenge is known.
    ///
    /// **Warning:** Finalize a pending signature at most once. Finalizing the same pending
    /// signature (e.g., restored with [`PendingBlindSignature::from_bytes`]) with different
    /// challenge digests produces proofs that reuse the same VOLE commitment, which can reveal the
    /// witness and link the signatures to issuance.
    ///
    /// Pass the same `vk` used for [`issue_request`], including when resuming from serialized state.
    /// Returns `Err((self, Error::InvalidResponse))` if `vk` doesn't match the original issuer key,
    /// or if the response has the wrong length or isn't valid for the request under `vk`.
    pub fn finalize_issue(
        mut self,
        vk: &VerifyKey,
        response: &[u8],
        challenge_digest: &ChallengeDigest,
    ) -> Result<Vec<u8>, (Self, Error)> {
        let vk = vk.mayo();
        let Ok(s): Result<Preimage, _> = response.try_into() else {
            return Err((self, Error::InvalidResponse));
        };
        if &self.vk_digest != vk.digest() {
            return Err((self, Error::InvalidResponse));
        }
        let st = self.state.take().unwrap_or_else(|| Box::new(sign_start(vk, &self.msg, &self.seed)));

        // Check that the signature (s) was produced by the Issuer.
        let t: IssueRequest = core::array::from_fn(|i| st.h[i] ^ st.r[i]);
        if vk.eval(&s) != t {
            self.state = Some(st);
            return Err((self, Error::InvalidResponse));
        }

        // Step 2 of proof generation. Bind the instance (including the challenge digest) and the
        // witness suffix (s); the witness prefix (r) was committed in step 1.
        let rel = SigRelation { vk, h: st.h, challenge_digest: *challenge_digest };
        let proof = voleith::prove_commit(&rel, &s, st.pending, Some(&st.refresher));
        let mut sig = Vec::with_capacity(SIGNATURE_BYTES);
        sig.extend_from_slice(&proof);
        sig.extend_from_slice(&st.refresher);
        Ok(sig)
    }
}
