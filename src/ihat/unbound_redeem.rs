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
//! Redemption of unbound tokens, with the nullifier derived from the redemption context.

use super::*;

const UNBOUND_REDEEM_WIT_OFF_R: usize = 0;
const UNBOUND_REDEEM_WIT_OFF_NF_KEY: usize = UNBOUND_REDEEM_WIT_OFF_R + R_BYTES;
const UNBOUND_REDEEM_WIT_OFF_S: usize = UNBOUND_REDEEM_WIT_OFF_NF_KEY + NF_KEY_BYTES;
const UNBOUND_REDEEM_WIT_OFF_COM_STATES: usize = UNBOUND_REDEEM_WIT_OFF_S + N;
const UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES: usize = UNBOUND_REDEEM_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES;
const UNBOUND_REDEEM_WIT_OFF_B: usize = UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES + COMMITTED_STATES_BYTES;
const UNBOUND_REDEEM_WITNESS_BYTES: usize = UNBOUND_REDEEM_WIT_OFF_B + SELECTOR_BYTES;
const UNBOUND_REDEEM_COM_TO_WIT: InputMap = input_map(&[
    (UNBOUND_COM_OFF_R, UNBOUND_REDEEM_WIT_OFF_R, R_BYTES),
    (UNBOUND_COM_OFF_NF_KEY, UNBOUND_REDEEM_WIT_OFF_NF_KEY, NF_KEY_BYTES),
]);
const UNBOUND_REDEEM_DERIVE_TO_WIT: InputMap =
    input_map(&[(DERIVE_OFF_NF_KEY, UNBOUND_REDEEM_WIT_OFF_NF_KEY, NF_KEY_BYTES)]);

struct UnboundRedeemRelation<'a>(RedeemInstance<'a>);

impl Relation for UnboundRedeemRelation<'_> {
    const WITNESS_BYTES: usize = UNBOUND_REDEEM_WITNESS_BYTES;
    const DST: Dst = UNBOUND_REDEEM_PROOF_DST;

    fn hash_instance(&self, h: &mut Shake128) {
        self.0.hash(h);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
        let x = &self.0;
        add_bit_constraints(q, 8 * UNBOUND_REDEEM_WIT_OFF_B);
        let b = add_selector_constraints(q, x.anchors.len(), UNBOUND_REDEEM_WIT_OFF_B);
        let com_public = unbound_com_state(&[0; NF_KEY_BYTES], &x.ctx_iss, &[0; R_BYTES]);
        let com_in = qs_input(q, &com_public, &UNBOUND_REDEEM_COM_TO_WIT);
        let com_out = qs_keccak(q, &com_in, UNBOUND_REDEEM_WIT_OFF_COM_STATES, STATE_BITS);
        let der_public = derive_state(&[0; NF_KEY_BYTES], &x.ctx_red);
        let der_in = qs_input(q, &der_public, &UNBOUND_REDEEM_DERIVE_TO_WIT);
        let der_out = qs_keccak(q, &der_in, UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES, 8 * NF_BYTES);
        add_output_constraints(q, &der_out, &x.nf);
        add_signature_constraint(
            q,
            x.anchors,
            &b,
            UNBOUND_REDEEM_WIT_OFF_S,
            &com_out,
            chal2,
            &UNBOUND_REDEEM_COMBINE_DST,
        );
    }
}

pub(super) fn encode_unbound_redeem_witness(
    nf_key: &NfKey,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
    s: &Preimage,
    i: usize,
) -> Vec<u8> {
    let mut w = vec![0u8; UNBOUND_REDEEM_WITNESS_BYTES];
    w[UNBOUND_REDEEM_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[UNBOUND_REDEEM_WIT_OFF_NF_KEY..][..NF_KEY_BYTES].copy_from_slice(nf_key);
    w[UNBOUND_REDEEM_WIT_OFF_S..][..N].copy_from_slice(s);
    keccak800::encode_committed_states(
        &mut w[UNBOUND_REDEEM_WIT_OFF_COM_STATES..],
        unbound_com_state(nf_key, ctx_iss, r),
    );
    keccak800::encode_committed_states(&mut w[UNBOUND_REDEEM_WIT_OFF_DERIVE_STATES..], derive_state(nf_key, ctx_red));
    encode_selector(&mut w[UNBOUND_REDEEM_WIT_OFF_B..], i);
    w
}

pub const UNBOUND_REDEEM_PROOF_BYTES: usize = voleith::proof_bytes::<UnboundRedeemRelation>();
pub const UNBOUND_REDEEM_REQUEST_BYTES: usize = NF_BYTES + UNBOUND_REDEEM_PROOF_BYTES;
const _: () = assert!(UNBOUND_REDEEM_PROOF_BYTES == 12423);

impl UnboundToken {
    pub fn redeem_request(
        &self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
    ) -> Result<Vec<u8>, Error> {
        self.redeem_request_with_seed(anchors, ctx_iss, ctx_red, challenge_digest, &random_seed())
    }

    pub fn redeem_request_with_seed(
        &self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<Vec<u8>, Error> {
        let i = anchors.find_issuer(&unbound_commit(&self.nf_key, ctx_iss, &self.r), &self.s)?;
        let nf = derive(&self.nf_key, ctx_red);
        let w = encode_unbound_redeem_witness(&self.nf_key, ctx_iss, ctx_red, &self.r, &self.s, i);
        let rel = UnboundRedeemRelation(RedeemInstance {
            anchors: &anchors.keys,
            nf,
            ctx_iss: *ctx_iss,
            ctx_red: *ctx_red,
            challenge_digest: *challenge_digest,
        });
        let proof = voleith::prove(&rel, &w, &expand_redeem_seed(&UNBOUND_REDEEM_SEED_DST, seed));
        let mut req = Vec::with_capacity(UNBOUND_REDEEM_REQUEST_BYTES);
        req.extend_from_slice(&nf);
        req.extend_from_slice(&proof);
        Ok(req)
    }
}

pub fn unbound_finalize_redeem(
    anchors: &AnchorSet,
    request: &[u8],
    ctx_iss: &Context,
    ctx_red: &Context,
    challenge_digest: &ChallengeDigest,
) -> Option<Nullifier> {
    if request.len() != UNBOUND_REDEEM_REQUEST_BYTES {
        return None;
    }
    let nf: Nullifier = request[..NF_BYTES].try_into().unwrap();
    let rel = UnboundRedeemRelation(RedeemInstance {
        anchors: &anchors.keys,
        nf,
        ctx_iss: *ctx_iss,
        ctx_red: *ctx_red,
        challenge_digest: *challenge_digest,
    });
    voleith::verify(&rel, &request[NF_BYTES..]).then_some(nf)
}
