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
//! Redemption of bound tokens.

use super::*;

const REDEEM_WIT_OFF_R: usize = 0;
const REDEEM_WIT_OFF_S: usize = REDEEM_WIT_OFF_R + R_BYTES;
const REDEEM_WIT_OFF_STATES: usize = REDEEM_WIT_OFF_S + N;
const REDEEM_WIT_OFF_B: usize = REDEEM_WIT_OFF_STATES + COMMITTED_STATES_BYTES;
const REDEEM_WITNESS_BYTES: usize = REDEEM_WIT_OFF_B + SELECTOR_BYTES;
const REDEEM_COM_TO_WIT: InputMap = input_map(&[(COM_OFF_R, REDEEM_WIT_OFF_R, R_BYTES)]);

struct RedeemRelation<'a>(RedeemInstance<'a>);

impl Relation for RedeemRelation<'_> {
    const WITNESS_BYTES: usize = REDEEM_WITNESS_BYTES;
    const DST: Dst = REDEEM_PROOF_DST;

    fn hash_instance(&self, h: &mut Shake128) {
        self.0.hash(h);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
        let x = &self.0;
        add_bit_constraints(q, 8 * REDEEM_WIT_OFF_B);
        let b = add_selector_constraints(q, x.anchors.len(), REDEEM_WIT_OFF_B);
        let public = com_state(&x.nf, &x.ctx_iss, &x.ctx_red, &[0; R_BYTES]);
        let input = qs_input(q, &public, &REDEEM_COM_TO_WIT);
        let out = qs_keccak(q, &input, REDEEM_WIT_OFF_STATES, STATE_BITS);
        add_signature_constraint(q, x.anchors, &b, REDEEM_WIT_OFF_S, &out, chal2, &REDEEM_COMBINE_DST);
    }
}

pub(super) fn encode_redeem_witness(
    nf: &Nullifier,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
    s: &Preimage,
    i: usize,
) -> Vec<u8> {
    let mut w = vec![0u8; REDEEM_WITNESS_BYTES];
    w[REDEEM_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[REDEEM_WIT_OFF_S..][..N].copy_from_slice(s);
    keccak800::encode_committed_states(&mut w[REDEEM_WIT_OFF_STATES..], com_state(nf, ctx_iss, ctx_red, r));
    encode_selector(&mut w[REDEEM_WIT_OFF_B..], i);
    w
}

pub const REDEEM_PROOF_BYTES: usize = voleith::proof_bytes::<RedeemRelation>();
pub const REDEEM_REQUEST_BYTES: usize = NF_BYTES + REDEEM_PROOF_BYTES;
const _: () = assert!(REDEEM_PROOF_BYTES == 8751);

impl Token {
    pub fn redeem_request(
        self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
    ) -> Result<Vec<u8>, Error> {
        self.redeem_request_with_seed(anchors, ctx_iss, ctx_red, challenge_digest, &random_seed())
    }

    pub fn redeem_request_with_seed(
        self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<Vec<u8>, Error> {
        let i = anchors.find_issuer(&commit(&self.nf, ctx_iss, ctx_red, &self.r), &self.s)?;
        let w = encode_redeem_witness(&self.nf, ctx_iss, ctx_red, &self.r, &self.s, i);
        let rel = RedeemRelation(RedeemInstance {
            anchors: &anchors.keys,
            nf: self.nf,
            ctx_iss: *ctx_iss,
            ctx_red: *ctx_red,
            challenge_digest: *challenge_digest,
        });
        let proof = voleith::prove(&rel, &w, &expand_redeem_seed(&REDEEM_SEED_DST, seed));
        let mut req = Vec::with_capacity(REDEEM_REQUEST_BYTES);
        req.extend_from_slice(&self.nf);
        req.extend_from_slice(&proof);
        Ok(req)
    }
}

pub fn finalize_redeem(
    anchors: &AnchorSet,
    request: &[u8],
    ctx_iss: &Context,
    ctx_red: &Context,
    challenge_digest: &ChallengeDigest,
) -> Option<Nullifier> {
    if request.len() != REDEEM_REQUEST_BYTES {
        return None;
    }
    let nf: Nullifier = request[..NF_BYTES].try_into().unwrap();
    let rel = RedeemRelation(RedeemInstance {
        anchors: &anchors.keys,
        nf,
        ctx_iss: *ctx_iss,
        ctx_red: *ctx_red,
        challenge_digest: *challenge_digest,
    });
    voleith::verify(&rel, &request[NF_BYTES..]).then_some(nf)
}
