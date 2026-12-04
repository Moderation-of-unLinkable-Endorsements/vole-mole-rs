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
//! Issuance of bound tokens.

use super::*;

const ISSUE_WIT_OFF_R: usize = 0;
const ISSUE_WIT_OFF_CTX_RED: usize = ISSUE_WIT_OFF_R + R_BYTES;
const ISSUE_WIT_OFF_NF: usize = ISSUE_WIT_OFF_CTX_RED + CTX_BYTES;
const ISSUE_WIT_OFF_STATES: usize = ISSUE_WIT_OFF_NF + NF_BYTES;
const ISSUE_WITNESS_BYTES: usize = ISSUE_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const COM_TO_WIT: InputMap = input_map(&[
    (COM_OFF_R, ISSUE_WIT_OFF_R, R_BYTES),
    (COM_OFF_CTX_RED, ISSUE_WIT_OFF_CTX_RED, CTX_BYTES),
    (COM_OFF_NF, ISSUE_WIT_OFF_NF, NF_BYTES),
]);

struct IssueRelation {
    t: Commitment,
    ctx_iss: Context,
}

impl Relation for IssueRelation {
    const WITNESS_BYTES: usize = ISSUE_WITNESS_BYTES;
    const DST: Dst = ISSUE_PROOF_DST;

    fn hash_instance(&self, h: &mut Shake128) {
        h.update(&self.t).update(&self.ctx_iss);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * ISSUE_WITNESS_BYTES);
        let public = com_state(&[0; NF_BYTES], &self.ctx_iss, &[0; CTX_BYTES], &[0; R_BYTES]);
        let input = qs_input(q, &public, &COM_TO_WIT);
        let out = qs_keccak(q, &input, ISSUE_WIT_OFF_STATES, 8 * M);
        add_output_constraints(q, &out, &self.t);
    }
}

pub(super) fn encode_issue_witness(nf: &Nullifier, ctx_iss: &Context, ctx_red: &Context, r: &Opening) -> Vec<u8> {
    let mut w = vec![0u8; ISSUE_WITNESS_BYTES];
    w[ISSUE_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[ISSUE_WIT_OFF_CTX_RED..][..CTX_BYTES].copy_from_slice(ctx_red);
    w[ISSUE_WIT_OFF_NF..][..NF_BYTES].copy_from_slice(nf);
    keccak800::encode_committed_states(&mut w[ISSUE_WIT_OFF_STATES..], com_state(nf, ctx_iss, ctx_red, r));
    w
}

pub const ISSUE_PROOF_BYTES: usize = voleith::proof_bytes::<IssueRelation>();
pub const ISSUE_REQUEST_BYTES: usize = M + ISSUE_PROOF_BYTES;
const _: () = assert!(ISSUE_PROOF_BYTES == 7272);

pub fn issue_request(ctx_iss: &Context, ctx_red: &Context) -> (PendingToken, Vec<u8>) {
    issue_request_with_seed(ctx_iss, ctx_red, &random_seed())
}

pub fn issue_request_with_seed(ctx_iss: &Context, ctx_red: &Context, seed: &Seed) -> (PendingToken, Vec<u8>) {
    let mut x = xof(&ISSUE_SEED_DST, seed);
    let mut nf = [0u8; NF_BYTES];
    let mut r = [0u8; R_BYTES];
    let mut rho = [0u8; 16];
    x.squeeze(&mut nf);
    x.squeeze(&mut r);
    x.squeeze(&mut rho);

    let t = commit(&nf, ctx_iss, ctx_red, &r);
    let w = encode_issue_witness(&nf, ctx_iss, ctx_red, &r);
    let proof = voleith::prove(&IssueRelation { t, ctx_iss: *ctx_iss }, &w, &rho);
    let mut req = Vec::with_capacity(ISSUE_REQUEST_BYTES);
    req.extend_from_slice(&t);
    req.extend_from_slice(&proof);
    (PendingToken { nf, r, t }, req)
}

pub fn issue_response(sk: &SecretKey, request: &[u8], ctx_iss: &Context) -> Option<IssueResponse> {
    if request.len() != ISSUE_REQUEST_BYTES {
        return None;
    }
    let t: Commitment = request[..M].try_into().unwrap();
    if !voleith::verify(&IssueRelation { t, ctx_iss: *ctx_iss }, &request[M..]) {
        return None;
    }
    sk.derive_preimage(&t).ok()
}

impl PendingToken {
    pub fn finalize_issue(self, pk: &PublicKey, response: &IssueResponse) -> Option<Token> {
        (pk.eval(response) == self.t).then_some(Token { nf: self.nf, r: self.r, s: *response })
    }
}
