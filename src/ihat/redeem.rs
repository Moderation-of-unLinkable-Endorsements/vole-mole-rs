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

//! Token redemption, with the nullifier derived from the redemption context.

use super::*;

const REDEEM_WIT_OFF_R: usize = 0;
const REDEEM_WIT_OFF_NF_KEY: usize = REDEEM_WIT_OFF_R + R_BYTES;
const REDEEM_WIT_OFF_S: usize = REDEEM_WIT_OFF_NF_KEY + NF_KEY_BYTES;
const REDEEM_WIT_OFF_COM_STATES: usize = REDEEM_WIT_OFF_S + N;
const REDEEM_WIT_OFF_DERIVE_STATES: usize = REDEEM_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES;
const REDEEM_WIT_OFF_B: usize = REDEEM_WIT_OFF_DERIVE_STATES + COMMITTED_STATES_BYTES;
pub(super) const REDEEM_WITNESS_BYTES: usize = REDEEM_WIT_OFF_B + SELECTOR_BYTES;
const REDEEM_COM_TO_WIT: InputMap =
    input_map(&[(COM_OFF_R, REDEEM_WIT_OFF_R, R_BYTES), (COM_OFF_NF_KEY, REDEEM_WIT_OFF_NF_KEY, NF_KEY_BYTES)]);
const REDEEM_DERIVE_TO_WIT: InputMap = input_map(&[(DERIVE_OFF_NF_KEY, REDEEM_WIT_OFF_NF_KEY, NF_KEY_BYTES)]);

pub(super) struct RedeemRelation<'a>(RedeemInstance<'a>);

impl Relation for RedeemRelation<'_> {
    type Params = VoleithParams;
    const WITNESS_BYTES: usize = REDEEM_WITNESS_BYTES;
    const DST: Dst = REDEEM_PROOF_DST;
    // The witness starts with the 16-byte uniform commitment opening `r` that is never revealed
    // and is thus safe to reuse for this purpose.
    const REUSE_CRT_WITNESS: bool = true;

    fn hash_instance(&self, h: &mut Shake128) {
        self.0.hash(h);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
        let x = &self.0;
        add_bit_constraints(q, 8 * REDEEM_WIT_OFF_B);
        let b = add_selector_constraints(q, x.anchors.len(), REDEEM_WIT_OFF_B);
        let com_public = com_state(&[0; NF_KEY_BYTES], &x.ctx_iss, &[0; R_BYTES]);
        let com_in = qs_input(q, &com_public, &REDEEM_COM_TO_WIT);
        let com_out = qs_keccak(q, &com_in, REDEEM_WIT_OFF_COM_STATES, 8 * M);
        let der_public = derive_state(&[0; NF_KEY_BYTES], &x.ctx_red);
        let der_in = qs_input(q, &der_public, &REDEEM_DERIVE_TO_WIT);
        let der_out = qs_keccak(q, &der_in, REDEEM_WIT_OFF_DERIVE_STATES, 8 * NF_BYTES);
        add_output_constraints(q, &der_out, &x.nf);
        add_signature_constraint(q, x.anchors, &b, REDEEM_WIT_OFF_S, &com_out, chal2, &REDEEM_COMBINE_DST);
    }
}

pub(super) fn encode_redeem_witness(
    nf_key: &NfKey,
    ctx_iss: &Context,
    ctx_red: &Context,
    r: &Opening,
    s: &Preimage,
    i: usize,
) -> Vec<u8> {
    let mut w = vec![0u8; REDEEM_WITNESS_BYTES];
    w[REDEEM_WIT_OFF_R..][..R_BYTES].copy_from_slice(r);
    w[REDEEM_WIT_OFF_NF_KEY..][..NF_KEY_BYTES].copy_from_slice(nf_key);
    w[REDEEM_WIT_OFF_S..][..N].copy_from_slice(s);
    keccak800::encode_committed_states(&mut w[REDEEM_WIT_OFF_COM_STATES..], com_state(nf_key, ctx_iss, r));
    keccak800::encode_committed_states(&mut w[REDEEM_WIT_OFF_DERIVE_STATES..], derive_state(nf_key, ctx_red));
    encode_selector(&mut w[REDEEM_WIT_OFF_B..], i);
    w
}

pub const REDEEM_PROOF_BYTES: usize = voleith::proof_bytes::<RedeemRelation>();
pub const REDEEM_REQUEST_BYTES: usize = NF_BYTES + REDEEM_PROOF_BYTES;
const _: () = assert!(REDEEM_PROOF_BYTES == 12423);

impl Token {
    /// Generate a redemption request for the issuing Anchor in the Anchor Set, and the issuance and
    /// redemption contexts. `challenge_digest` binds the challenge that triggered redemption to the
    /// proof; the Moderator must verify with the same digest and an [`AnchorSet`] containing the
    /// same keys in the exact same order. The token isn't consumed, so it can be redeemed again in
    /// other redemption contexts.
    ///
    /// Returns [`Error::InvalidToken`] if no Anchor in `anchors` issued the token for `ctx_iss`.
    pub fn redeem_request(
        &self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        rng: &mut (impl CryptoRng + ?Sized),
    ) -> Result<Vec<u8>, Error> {
        let mut seed = [0u8; SEED_BYTES];
        rng.fill_bytes(&mut seed);
        self.redeem_request_with_seed(anchors, ctx_iss, ctx_red, challenge_digest, &seed)
    }

    pub(super) fn redeem_request_with_seed(
        &self,
        anchors: &AnchorSet,
        ctx_iss: &Context,
        ctx_red: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<Vec<u8>, Error> {
        let i = anchors.find_issuer(&commit(&self.nf_key, ctx_iss, &self.r), &self.s)?;
        let nf = derive(&self.nf_key, ctx_red);
        let w = encode_redeem_witness(&self.nf_key, ctx_iss, ctx_red, &self.r, &self.s, i);
        let rel = RedeemRelation(RedeemInstance {
            anchors: &anchors.keys,
            nf,
            ctx_iss: *ctx_iss,
            ctx_red: *ctx_red,
            challenge_digest: *challenge_digest,
        });
        let proof = voleith::prove(&rel, &w, &expand_redeem_seed(&REDEEM_SEED_DST, seed));
        let mut req = Vec::with_capacity(REDEEM_REQUEST_BYTES);
        req.extend_from_slice(&nf);
        req.extend_from_slice(&proof);
        Ok(req)
    }
}

/// Parse the unverified nullifier from a redemption request without running proof verification.
///
/// This lets a Moderator do a read-only lookup in its spent-nullifier store and reject replayed
/// requests before paying for VOLEitH verification in [`finalize_redeem`].
///
/// **Warning:** This function does not verify the redemption proof. Reading the spent-nullifier
/// store before verification is OK, but wait to write/record the nullifier until
/// [`finalize_redeem`] succeeds. Writing before verification lets unauthenticated requests DoS the
/// double-spend store or poison valid nullifiers.
///
/// Returns [`Error::InvalidRequest`] if `request.len() != REDEEM_REQUEST_BYTES`.
pub fn parse_unverified_redeem_request(request: &[u8]) -> Result<Nullifier, Error> {
    if request.len() != REDEEM_REQUEST_BYTES {
        return Err(Error::InvalidRequest);
    }
    Ok(request[..NF_BYTES].try_into().unwrap())
}

/// Verify a redemption request for the Anchor Set, the issuance and redemption contexts, and the
/// digest of the challenge that triggered redemption. Returns the nullifier of the redeemed token.
///
/// `anchors` must contain the same keys in the exact same order as the [`AnchorSet`] used by the
/// Client in [`Token::redeem_request`].
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length or its proof doesn't
/// verify (including if `anchors` has a different order or `challenge_digest` doesn't match).
///
/// Call [`parse_unverified_redeem_request`] beforehand to reject already-redeemed nullifiers
/// before verifying the proof.
///
/// It's the caller's responsibility to record the nullifier of every token it accepts for `ctx_iss`
/// and `ctx_red`, and to reject a request whose nullifier it has already recorded. The record must
/// cover every Anchor Set the caller accepts for these contexts, since a token is valid under any
/// Anchor Set that contains its Anchor. Records must be kept for as long as tokens for these
/// contexts are accepted (so contexts that expire, e.g., an issuance epoch, bound the storage
/// required).
pub fn finalize_redeem(
    anchors: &AnchorSet,
    request: &[u8],
    ctx_iss: &Context,
    ctx_red: &Context,
    challenge_digest: &ChallengeDigest,
) -> Result<Nullifier, Error> {
    let nf = parse_unverified_redeem_request(request)?;
    let rel = RedeemRelation(RedeemInstance {
        anchors: &anchors.keys,
        nf,
        ctx_iss: *ctx_iss,
        ctx_red: *ctx_red,
        challenge_digest: *challenge_digest,
    });
    if !voleith::verify(&rel, &request[NF_BYTES..]) {
        return Err(Error::InvalidRequest);
    }
    Ok(nf)
}
