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
//! Issuance of unbound tokens, whose redemption context is chosen at redemption.

use super::*;

const UNBOUND_ISSUE_WIT_OFF_R: usize = 0;
const UNBOUND_ISSUE_WIT_OFF_NF_KEY: usize = UNBOUND_ISSUE_WIT_OFF_R + R_BYTES;
const UNBOUND_ISSUE_WIT_OFF_STATES: usize = UNBOUND_ISSUE_WIT_OFF_NF_KEY + NF_KEY_BYTES;
const UNBOUND_ISSUE_WITNESS_BYTES: usize = UNBOUND_ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const UNBOUND_COM_TO_WIT: InputMap = input_map(&[
    (UNBOUND_COM_OFF_R, UNBOUND_ISSUE_WIT_OFF_R, R_BYTES),
    (UNBOUND_COM_OFF_NF_KEY, UNBOUND_ISSUE_WIT_OFF_NF_KEY, NF_KEY_BYTES),
]);

struct UnboundIssueRelation {
    t: Commitment,
    ctx_iss: Context,
}

impl Relation for UnboundIssueRelation {
    const WITNESS_BYTES: usize = UNBOUND_ISSUE_WITNESS_BYTES;
    const DST: Dst = UNBOUND_ISSUE_PROOF_DST;

    fn hash_instance(&self, h: &mut Shake128) {
        h.update(&self.t).update(&self.ctx_iss);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * UNBOUND_ISSUE_WITNESS_BYTES);
        let public = unbound_com_state(&[0; NF_KEY_BYTES], &self.ctx_iss, &[0; R_BYTES]);
        let input = qs_input(q, &public, &UNBOUND_COM_TO_WIT);
        let out = qs_keccak(q, &input, UNBOUND_ISSUE_WIT_OFF_STATES, 8 * M);
        add_output_constraints(q, &out, &self.t);
    }
}

pub(super) fn encode_unbound_issue_witness(nf_key: &NfKey, ctx_iss: &Context, r: &Opening) -> Vec<u8> {
    let mut w = vec![0u8; UNBOUND_ISSUE_WITNESS_BYTES];
    w[UNBOUND_ISSUE_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[UNBOUND_ISSUE_WIT_OFF_NF_KEY..][..NF_KEY_BYTES].copy_from_slice(nf_key);
    keccak800::encode_committed_states(&mut w[UNBOUND_ISSUE_WIT_OFF_STATES..], unbound_com_state(nf_key, ctx_iss, r));
    w
}

pub const UNBOUND_ISSUE_PROOF_BYTES: usize = voleith::proof_bytes::<UnboundIssueRelation>();
pub const UNBOUND_ISSUE_REQUEST_BYTES: usize = M + UNBOUND_ISSUE_PROOF_BYTES;
const _: () = assert!(UNBOUND_ISSUE_PROOF_BYTES == 6864);

pub fn unbound_issue_request(ctx_iss: &Context) -> (PendingUnboundToken, Vec<u8>) {
    unbound_issue_request_with_seed(ctx_iss, &random_seed())
}

pub fn unbound_issue_request_with_seed(ctx_iss: &Context, seed: &Seed) -> (PendingUnboundToken, Vec<u8>) {
    let mut x = xof(&UNBOUND_ISSUE_SEED_DST, seed);
    let mut nf_key = [0u8; NF_KEY_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; 16];
    x.squeeze(&mut nf_key);
    x.squeeze(&mut r);
    x.squeeze(&mut rho);

    let t = unbound_commit(&nf_key, ctx_iss, &r);
    let w = encode_unbound_issue_witness(&nf_key, ctx_iss, &r);
    let proof = voleith::prove(&UnboundIssueRelation { t, ctx_iss: *ctx_iss }, &w, &rho);
    let mut req = Vec::with_capacity(UNBOUND_ISSUE_REQUEST_BYTES);
    req.extend_from_slice(&t);
    req.extend_from_slice(&proof);
    (PendingUnboundToken { nf_key, r, t }, req)
}

pub fn unbound_issue_response(sk: &SecretKey, request: &[u8], ctx_iss: &Context) -> Option<IssueResponse> {
    if request.len() != UNBOUND_ISSUE_REQUEST_BYTES {
        return None;
    }
    let t: Commitment = request[..M].try_into().unwrap();
    if !voleith::verify(&UnboundIssueRelation { t, ctx_iss: *ctx_iss }, &request[M..]) {
        return None;
    }
    sk.derive_preimage(&t).ok()
}

impl PendingUnboundToken {
    pub fn finalize_issue(self, pk: &PublicKey, response: &IssueResponse) -> Option<UnboundToken> {
        (pk.eval(response) == self.t).then_some(UnboundToken { nf_key: self.nf_key, r: self.r, s: *response })
    }
}
