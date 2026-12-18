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

//! Issuance of credentials with an initial balance assigned by the Moderator.

use super::*;

const ISSUE_WIT_OFF_R: usize = 0;
const ISSUE_WIT_OFF_NF: usize = ISSUE_WIT_OFF_R + R_BYTES;
const ISSUE_WIT_OFF_STATES: usize = ISSUE_WIT_OFF_NF + NF_BYTES;
pub(super) const ISSUE_WITNESS_BYTES: usize = ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const ISSUE_COM_TO_WIT: InputMap =
    input_map(&[(COM_OFF_R, ISSUE_WIT_OFF_R, R_BYTES), (COM_OFF_NF, ISSUE_WIT_OFF_NF, NF_BYTES)]);

pub(super) struct IssueRelation<'a> {
    vk: &'a uov::PublicKey,
    c: Commitment,
    ctx_cred: Context,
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
        h.update(self.vk.digest()).update(&self.c).update(&self.ctx_cred);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * ISSUE_WITNESS_BYTES);
        let public = com_state(&[0; NF_BYTES], 0, &[0; R_BYTES]);
        let input = qs_input(q, &public, &ISSUE_COM_TO_WIT);
        let out = KeccakParams::qs_keccak(q, &input, ISSUE_WIT_OFF_STATES, 8 * COMMITMENT_BYTES);
        add_output_constraints(q, &out, &self.c);
    }
}

pub(super) fn encode_issue_witness(nf: &Nullifier, r: &Opening) -> Vec<u8> {
    let mut w = vec![0u8; ISSUE_WITNESS_BYTES];
    w[ISSUE_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[ISSUE_WIT_OFF_NF..][..NF_BYTES].copy_from_slice(nf);
    KeccakParams::encode_committed_states(&mut w[ISSUE_WIT_OFF_STATES..], com_state(nf, 0, r));
    w
}

pub(super) const ISSUE_PROOF_BYTES: usize = voleith::proof_bytes::<IssueRelation>(ISSUE_WITNESS_BYTES);
pub const ISSUE_REQUEST_BYTES: usize = COMMITMENT_BYTES + ISSUE_PROOF_BYTES;
const _: () = assert!(ISSUE_PROOF_BYTES == if KeccakParams::QS_DEGREE == 9 { 7000 } else { 6565 });

/// Generate an ACT issuance request for the given Moderator and credential context.
///
/// The Moderator assigns the credential's initial balance in its response.
pub fn issue_request(
    vk: &VerifyKey,
    ctx_cred: &Context,
    rng: &mut (impl CryptoRng + ?Sized),
) -> (PendingCredential, Vec<u8>) {
    let mut seed = [0u8; SEED_BYTES];
    rng.fill_bytes(&mut seed);
    issue_request_with_seed(vk, ctx_cred, &seed)
}

pub(super) fn issue_request_with_seed(vk: &VerifyKey, ctx_cred: &Context, seed: &Seed) -> (PendingCredential, Vec<u8>) {
    let (nf, r, rho) = expand_seed(&ISSUE_SEED_DST, seed);
    let c = commit(&nf, 0, &r);
    let w = encode_issue_witness(&nf, &r);
    let relation = IssueRelation { vk: vk.uov(), c, ctx_cred: *ctx_cred };
    let proof = voleith::prove(&relation, &w, &rho);
    let mut req = Vec::with_capacity(ISSUE_REQUEST_BYTES);
    req.extend_from_slice(&c);
    req.extend_from_slice(&proof);
    (PendingCredential { nf, r, c, ctx_cred: *ctx_cred }, req)
}

/// Issue an ACT for the given issuance request, assigning `initial_balance` as the initial balance.
///
/// Returns [`Error::InvalidRequest`] if the request is invalid for the issuance key and credential
/// context. Returns [`Error::SigningFailed`] if signature derivation fails.
pub fn issue_response(
    sk: &IssueKey,
    request: &[u8],
    ctx_cred: &Context,
    initial_balance: Balance,
) -> Result<IssueResponse, Error> {
    if request.len() != ISSUE_REQUEST_BYTES {
        return Err(Error::InvalidRequest);
    }
    let c: Commitment = request[..COMMITMENT_BYTES].try_into().unwrap();
    let relation = IssueRelation { vk: sk.verify_key().uov(), c, ctx_cred: *ctx_cred };
    if !voleith::verify(&relation, &request[COMMITMENT_BYTES..]) {
        return Err(Error::InvalidRequest);
    }
    let s = sk.derive_preimage(&tag(&c, initial_balance, ctx_cred)).map_err(|_| Error::SigningFailed)?;
    let mut response = [0u8; ISSUE_RESPONSE_BYTES];
    response[..BALANCE_BYTES].copy_from_slice(&initial_balance.to_le_bytes());
    response[BALANCE_BYTES..].copy_from_slice(&s);
    Ok(response)
}

impl PendingCredential {
    /// Finalize issuance with the Moderator's verification key. The credential's
    /// [`balance`](Credential::balance) is the initial balance assigned by the Moderator.
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the Client's commitment and the initial balance under `vk`. The pending
    /// credential is left intact so the caller can retry with a valid response.
    pub fn finalize_issue(&self, vk: &VerifyKey, response: &[u8]) -> Result<Credential, Error> {
        if response.len() != ISSUE_RESPONSE_BYTES {
            return Err(Error::InvalidResponse);
        }
        let initial_balance = u64::from_le_bytes(response[..BALANCE_BYTES].try_into().unwrap());
        let s: Preimage = response[BALANCE_BYTES..].try_into().unwrap();
        if vk.uov().eval(&s) != tag(&self.c, initial_balance, &self.ctx_cred) {
            return Err(Error::InvalidResponse);
        }
        Ok(Credential { nf: self.nf, t: 0, r: self.r, x: initial_balance, s })
    }
}
