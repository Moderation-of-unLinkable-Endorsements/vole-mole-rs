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

//! Endorsement issuance.

use super::*;

const ISSUE_WIT_OFF_R: usize = 0;
const ISSUE_WIT_OFF_NF_KEY: usize = ISSUE_WIT_OFF_R + R_BYTES;
const ISSUE_WIT_OFF_STATES: usize = ISSUE_WIT_OFF_NF_KEY + NF_KEY_BYTES;
pub(super) const ISSUE_WITNESS_BYTES: usize = ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const COM_TO_WIT: InputMap =
    input_map(&[(COM_OFF_R, ISSUE_WIT_OFF_R, R_BYTES), (COM_OFF_NF_KEY, ISSUE_WIT_OFF_NF_KEY, NF_KEY_BYTES)]);

pub(super) struct IssueRelation<'a> {
    vk: &'a uov::PublicKey,
    t: Commitment,
    ctx_iss: Context,
}

impl Relation for IssueRelation<'_> {
    type Params = VoleithParams;
    const DST: &'static [u8] = &ISSUE_PROOF_DST;
    const QS_DEGREE: usize = KeccakParams::QS_DEGREE;
    // The witness starts with the 16-byte uniform commitment opening `r` that is never revealed
    // and is thus safe to reuse for this purpose.
    const REUSE_CRT_WITNESS: bool = true;

    fn witness_bytes(&self) -> usize {
        ISSUE_WITNESS_BYTES
    }

    fn hash_instance(&self, h: &mut Shake128) {
        h.update(self.vk.digest()).update(&self.t).update(&self.ctx_iss);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * ISSUE_WITNESS_BYTES);
        let public = com_state(&[0; NF_KEY_BYTES], &self.ctx_iss, &[0; R_BYTES]);
        let input = qs_input(q, &public, &COM_TO_WIT);
        let out = KeccakParams::qs_keccak(q, &input, ISSUE_WIT_OFF_STATES, 8 * M);
        add_output_constraints(q, &out, &self.t);
    }
}

pub(super) fn encode_issue_witness(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Vec<u8> {
    let mut w = vec![0u8; ISSUE_WITNESS_BYTES];
    w[ISSUE_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[ISSUE_WIT_OFF_NF_KEY..][..NF_KEY_BYTES].copy_from_slice(nf_key);
    KeccakParams::encode_committed_states(&mut w[ISSUE_WIT_OFF_STATES..], com_state(nf_key, ctx_iss, r));
    w
}

pub(super) const ISSUE_PROOF_BYTES: usize = voleith::proof_bytes::<IssueRelation>(ISSUE_WITNESS_BYTES);
pub const ISSUE_REQUEST_BYTES: usize = M + ISSUE_PROOF_BYTES;
const _: () = assert!(ISSUE_PROOF_BYTES == if KeccakParams::QS_DEGREE == 9 { 6864 } else { 6429 });

/// Generate an IHAT issuance request for the given Anchor and issuance context.
pub fn issue_request(
    vk: &VerifyKey,
    ctx_iss: &Context,
    rng: &mut (impl CryptoRng + ?Sized),
) -> (PendingEndorsement, Vec<u8>) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(vk, ctx_iss, &seed)
}

pub(super) fn issue_request_with_seed(vk: &VerifyKey, ctx_iss: &Context, seed: &Seed) -> (PendingEndorsement, Vec<u8>) {
    let mut x = xof(&ISSUE_SEED_DST, seed);
    let mut nf_key = [0u8; NF_KEY_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; PROVE_SEED_BYTES];
    x.squeeze(&mut nf_key);
    x.squeeze(&mut r);
    x.squeeze(&mut rho);

    let t = commit(&nf_key, ctx_iss, &r);
    let w = encode_issue_witness(&nf_key, ctx_iss, &r);
    let relation = IssueRelation { vk: vk.uov(), t, ctx_iss: *ctx_iss };
    let proof = voleith::prove(&relation, &w, &rho);
    let mut req = Vec::with_capacity(ISSUE_REQUEST_BYTES);
    req.extend_from_slice(&t);
    req.extend_from_slice(&proof);
    (PendingEndorsement { nf_key, r, t }, req)
}

/// Respond to an issue request for the issuance context with the Anchor's issuance key.
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length or its proof doesn't
/// verify for `ctx_iss` and the verification key corresponding to `sk`, and
/// [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(sk: &IssueKey, request: &[u8], ctx_iss: &Context) -> Result<IssueResponse, Error> {
    if request.len() != ISSUE_REQUEST_BYTES {
        return Err(Error::InvalidRequest);
    }
    let t: Commitment = request[..M].try_into().unwrap();
    let relation = IssueRelation { vk: sk.verify_key().uov(), t, ctx_iss: *ctx_iss };
    if !voleith::verify(&relation, &request[M..]) {
        return Err(Error::InvalidRequest);
    }
    sk.derive_preimage(&t).map_err(|_| Error::SigningFailed)
}

impl PendingEndorsement {
    /// Finalize issuance with the issuing Anchor's verification key.
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the Client's commitment under `vk`. The pending endorsement is left intact so
    /// the caller can retry with a valid response.
    pub fn finalize_issue(&self, vk: &VerifyKey, response: &[u8]) -> Result<Endorsement, Error> {
        let Ok(s): Result<Preimage, _> = response.try_into() else {
            return Err(Error::InvalidResponse);
        };
        if vk.uov().eval(&s) != self.t {
            return Err(Error::InvalidResponse);
        }
        Ok(Endorsement { nf_key: self.nf_key, r: self.r, s })
    }
}
