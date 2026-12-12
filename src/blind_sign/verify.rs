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

/// Verify the signature `sig` on `msg` under the Issuer's public key `pk`, for the digest of the
/// challenge that triggered redemption.
///
/// Returns [`Error::InvalidSignature`] if the signature has the wrong length or is invalid
/// (including if `challenge_digest` doesn't match).
pub fn verify(pk: &PublicKey, msg: &[u8], sig: &[u8], challenge_digest: &ChallengeDigest) -> Result<(), Error> {
    if sig.len() != SIGNATURE_BYTES {
        return Err(Error::InvalidSignature);
    }
    let pk = pk.uov();
    let proof = &sig[SIG_OFF_PROOF..SIG_OFF_REFRESHER_COM];
    let refresher_com = &sig[SIG_OFF_REFRESHER_COM..SIG_OFF_REFRESHER];
    let refresher: &Refresher = sig[SIG_OFF_REFRESHER..].try_into().unwrap();

    if commit_to_refresher(refresher) != refresher_com {
        return Err(Error::InvalidSignature);
    }
    let pending = voleith::vole_reconstruct(proof, DELAYED, refresher_com).ok_or(Error::InvalidSignature)?;
    let h = hash_to_target(pk, pending.chal1(), proof, msg);
    if !voleith::verify_commit(&SigRelation { pk, h, challenge_digest: *challenge_digest }, pending, refresher) {
        return Err(Error::InvalidSignature);
    }
    Ok(())
}
