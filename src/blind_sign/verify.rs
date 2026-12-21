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

/// Verify the signature `sig` on `msg` under the Issuer's verification key `vk`, for the digest
/// of the challenge that triggered redemption.
///
/// Returns [`Error::InvalidSignature`] if the signature has the wrong length or is invalid
/// (including if `challenge_digest` doesn't match, or if `msg` is longer than `u32::MAX` bytes).
pub fn verify(vk: &VerifyKey, msg: &[u8], sig: &[u8], challenge_digest: &ChallengeDigest) -> Result<(), Error> {
    if sig.len() != SIGNATURE_BYTES || u32::try_from(msg.len()).is_err() {
        return Err(Error::InvalidSignature);
    }
    let vk = vk.mayo();
    let proof = &sig[SIG_OFF_PROOF..SIG_OFF_REFRESHER];
    let refresher: &Refresher = sig[SIG_OFF_REFRESHER..].try_into().unwrap();

    let refresher_com = commit_to_refresher(refresher);
    let pending = voleith::vole_reconstruct(proof, DELAYED, Some(&refresher_com)).ok_or(Error::InvalidSignature)?;
    let h = hash_to_target(vk, &pending.vole_gen_digest(), msg);
    if !voleith::verify_commit(&SigRelation { vk, h, challenge_digest: *challenge_digest }, pending, Some(refresher)) {
        return Err(Error::InvalidSignature);
    }
    Ok(())
}
