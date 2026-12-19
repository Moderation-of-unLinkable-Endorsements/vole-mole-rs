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

//! Spending from a credential, and issuance of the updated credential.

use subtle::ConstantTimeEq;

use super::*;
use subtle::Choice;

const SPEND_WIT_OFF_R: usize = 0;
const SPEND_WIT_OFF_T: usize = SPEND_WIT_OFF_R + R_BYTES;
const SPEND_WIT_OFF_X: usize = SPEND_WIT_OFF_T + BALANCE_BYTES;
const SPEND_WIT_OFF_C: usize = SPEND_WIT_OFF_X + BALANCE_BYTES;
const SPEND_WIT_OFF_NF_NEXT: usize = SPEND_WIT_OFF_C + COMMITMENT_BYTES;
const SPEND_WIT_OFF_T_NEXT: usize = SPEND_WIT_OFF_NF_NEXT + NF_BYTES;
const SPEND_WIT_OFF_R_NEXT: usize = SPEND_WIT_OFF_T_NEXT + BALANCE_BYTES;
const SPEND_WIT_OFF_S: usize = SPEND_WIT_OFF_R_NEXT + R_BYTES;
/// Packed 1-byte checkpoint carries and issuance flag field:
/// - bits 0..3: checkpoint carries `k1_16, k1_32, k1_48` of `t + x`
/// - bits 3..6: checkpoint carries `k2_16, k2_32, k2_48` of `t_next + d`
/// - bit 6: secret `is_init` flag (`1` for freshly issued credentials, `0` for change credentials)
/// - bit 7: unused padding, constrained to 0
pub(super) const SPEND_WIT_OFF_CARRIES: usize = SPEND_WIT_OFF_S + N;
pub(super) const SPEND_BIT_IS_INIT: usize = 6;
const SPEND_WIT_OFF_COM_STATES: usize = SPEND_WIT_OFF_CARRIES + 1;
const SPEND_WIT_OFF_TAG_STATES: usize = SPEND_WIT_OFF_COM_STATES + COMMITTED_STATES_BYTES;
const SPEND_WIT_OFF_COM_NEXT_STATES: usize = SPEND_WIT_OFF_TAG_STATES + COMMITTED_STATES_BYTES;
pub(super) const SPEND_WITNESS_BYTES: usize = SPEND_WIT_OFF_COM_NEXT_STATES + COMMITTED_STATES_BYTES;

const SPEND_COM_TO_WIT: InputMap =
    input_map(&[(COM_OFF_R, SPEND_WIT_OFF_R, R_BYTES), (COM_OFF_T, SPEND_WIT_OFF_T, BALANCE_BYTES)]);
const SPEND_TAG_TO_WIT: InputMap =
    input_map(&[(TAG_OFF_C, SPEND_WIT_OFF_C, COMMITMENT_BYTES), (TAG_OFF_X, SPEND_WIT_OFF_X, BALANCE_BYTES)]);
const SPEND_COM_NEXT_TO_WIT: InputMap = input_map(&[
    (COM_OFF_NF, SPEND_WIT_OFF_NF_NEXT, NF_BYTES),
    (COM_OFF_T, SPEND_WIT_OFF_T_NEXT, BALANCE_BYTES),
    (COM_OFF_R, SPEND_WIT_OFF_R_NEXT, R_BYTES),
]);

/// The carries k_1..k_64 of a + b, with k_(i+1) at bit i.
fn carries(a: u64, b: u64) -> u64 {
    let (mut k, mut out) = (0u64, 0u64);
    for i in 0..BALANCE_BITS {
        let (ai, bi) = ((a >> i) & 1, (b >> i) & 1);
        k = (ai & bi) | (ai & k) | (bi & k);
        out |= k << i;
    }
    out
}

/// Pack the 16-bit checkpoint carries of `t + x` and `t_next + d` (bits 0..6) and the secret
/// `is_init` flag (bit 6) into one byte, leaving bit 7 as zero padding.
pub(super) fn encode_carries(t: Balance, x: Balance, t_next: Balance, d: Balance, is_init: bool) -> u8 {
    let k1 = carries(t, x);
    let k2 = carries(t_next, d);
    let c1 = (((k1 >> 15) & 1) | (((k1 >> 31) & 1) << 1) | (((k1 >> 47) & 1) << 2)) as u8;
    let c2 = (((k2 >> 15) & 1) | (((k2 >> 31) & 1) << 1) | (((k2 >> 47) & 1) << 2)) as u8;
    c1 | (c2 << 3) | (u8::from(is_init) << SPEND_BIT_IS_INIT)
}

/// One bit of the sparse-carry check `t + x == t_next + d`: constrains sum bit `bit` to match and
/// returns the next carry pair `(k1, k2)` at degree `E = D + 1`.
fn carry_step<Q: Qs, const D: usize, const E: usize>(
    q: &mut Q,
    bit: usize,
    d_pub: Balance,
    (k1, k2): (Q::Bit<D>, Q::Bit<D>),
) -> (Q::Bit<E>, Q::Bit<E>) {
    let t = q.witness_bit(8 * SPEND_WIT_OFF_T + bit);
    let x = q.witness_bit(8 * SPEND_WIT_OFF_X + bit);
    let tn = q.witness_bit(8 * SPEND_WIT_OFF_T_NEXT + bit);
    let db = q.bit_const::<1>((d_pub >> bit) & 1 == 1);

    let p1 = q.bit_add(&t, &x);
    let p2 = q.bit_add(&tn, &db);
    let sum_diff = q.bit_add(&q.bit_lift::<1, D>(&q.bit_add(&p1, &p2)), &q.bit_add(&k1, &k2));
    q.add_constraint::<D>(&q.bit_to_val(&sum_diff));

    // maj(a, b, k) = (a & b) ^ ((a ^ b) & k)
    let g1 = q.bit_mul::<1, 1, 2>(&t, &x);
    let next1 = q.bit_add(&q.bit_lift::<2, E>(&g1), &q.bit_mul::<1, D, E>(&p1, &k1));
    let g2 = q.bit_mul::<1, 1, 2>(&tn, &db);
    let next2 = q.bit_add(&q.bit_lift::<2, E>(&g2), &q.bit_mul::<1, D, E>(&p2, &k2));
    (next1, next2)
}

/// Constrain the 65-bit equality `t + x == t_next + d` in four 16-bit chunks (max degree 17),
/// using 6 committed checkpoint carry bits in bits `0..6` of `SPEND_WIT_OFF_CARRIES`, with unused
/// bit 7 constrained to zero (bit 6 holds the secret `is_init` flag).
pub(super) fn add_balance_constraints<Q: Qs>(q: &mut Q, d: Balance) {
    let off = 8 * SPEND_WIT_OFF_CARRIES;
    let pad = q.witness_bit(off + 7);
    q.add_constraint::<1>(&q.bit_to_val(&pad));
    for chunk in 0..4 {
        let base = 16 * chunk;
        let k = if chunk == 0 {
            (q.bit_const::<1>(false), q.bit_const::<1>(false))
        } else {
            (q.witness_bit(off + chunk - 1), q.witness_bit(off + 2 + chunk))
        };
        let k = carry_step::<Q, 1, 2>(q, base, d, k);
        let k = carry_step::<Q, 2, 3>(q, base + 1, d, k);
        let k = carry_step::<Q, 3, 4>(q, base + 2, d, k);
        let k = carry_step::<Q, 4, 5>(q, base + 3, d, k);
        let k = carry_step::<Q, 5, 6>(q, base + 4, d, k);
        let k = carry_step::<Q, 6, 7>(q, base + 5, d, k);
        let k = carry_step::<Q, 7, 8>(q, base + 6, d, k);
        let k = carry_step::<Q, 8, 9>(q, base + 7, d, k);
        let k = carry_step::<Q, 9, 10>(q, base + 8, d, k);
        let k = carry_step::<Q, 10, 11>(q, base + 9, d, k);
        let k = carry_step::<Q, 11, 12>(q, base + 10, d, k);
        let k = carry_step::<Q, 12, 13>(q, base + 11, d, k);
        let k = carry_step::<Q, 13, 14>(q, base + 12, d, k);
        let k = carry_step::<Q, 14, 15>(q, base + 13, d, k);
        let k = carry_step::<Q, 15, 16>(q, base + 14, d, k);
        let (k1, k2) = carry_step::<Q, 16, 17>(q, base + 15, d, k);
        if chunk < 3 {
            let c1 = q.witness_bit(off + chunk);
            let c2 = q.witness_bit(off + 3 + chunk);
            q.add_constraint::<17>(&q.bit_to_val(&q.bit_add(&k1, &q.bit_lift::<1, 17>(&c1))));
            q.add_constraint::<17>(&q.bit_to_val(&q.bit_add(&k2, &q.bit_lift::<1, 17>(&c2))));
        } else {
            // 65th bit (carry-out of bit 63) must match.
            q.add_constraint::<17>(&q.bit_to_val(&q.bit_add(&k1, &k2)));
        }
    }
}

pub(super) struct SpendRelation<'a> {
    pub(super) vk: &'a uov::PublicKey,
    pub(super) nf: Nullifier,
    pub(super) d: Balance,
    pub(super) c_next: Commitment,
    pub(super) ctx_cred: Context,
    pub(super) challenge_digest: ChallengeDigest,
}

impl Relation for SpendRelation<'_> {
    type Params = VoleithParams;
    const DST: Dst = SPEND_PROOF_DST;
    const QS_DEGREE: usize = if KeccakParams::QS_DEGREE > 17 { KeccakParams::QS_DEGREE } else { 17 };
    // The first 16 witness bytes are a prefix of the uniform, secret opening `r`, so they
    // are safe to reuse for CRT masking.
    const REUSE_CRT_WITNESS: bool = true;

    fn witness_bytes(&self) -> usize {
        SPEND_WITNESS_BYTES
    }

    fn hash_instance(&self, h: &mut Shake128) {
        h.update(self.vk.digest())
            .update(&self.nf)
            .update(&self.d.to_le_bytes())
            .update(&self.c_next)
            .update(&self.ctx_cred)
            .update(&self.challenge_digest);
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * SPEND_WITNESS_BYTES);

        // Balance conservation: t + x == t_next + d (65-bit exact equality, max degree 17).
        add_balance_constraints(q, self.d);

        // Lazy t = 0 check for proof-free issuance: freshly issued credentials (is_init = 1) must
        // have committed balance t = 0. Keeping b_init secret preserves unlinkability between first
        // spends and change spends.
        let b_init = q.witness_bit(8 * SPEND_WIT_OFF_CARRIES + SPEND_BIT_IS_INIT);
        for j in 0..BALANCE_BITS {
            let tj = q.witness_bit(8 * SPEND_WIT_OFF_T + j);
            let p = q.bit_mul::<1, 1, 2>(&b_init, &tj);
            q.add_constraint::<2>(&q.bit_to_val(&p));
        }

        // V1: Com() and Tag().
        let public = com_state(&self.nf, 0, &[0; R_BYTES]);
        let input = qs_input(q, &public, &SPEND_COM_TO_WIT);
        let com_out = KeccakParams::qs_keccak(q, &input, SPEND_WIT_OFF_COM_STATES, 8 * COMMITMENT_BYTES);
        for (i, o) in com_out.iter().enumerate() {
            let ci = q.witness_bit(8 * SPEND_WIT_OFF_C + i);
            let x = q.bit_add(o, &q.bit_lift::<1, OUTPUT_DEGREE>(&ci));
            let v = q.bit_to_val(&x);
            q.add_constraint::<OUTPUT_DEGREE>(&v);
        }

        let tag_public = tag_state(&[0; COMMITMENT_BYTES], 0, &self.ctx_cred, false);
        let mut input = qs_input(q, &tag_public, &SPEND_TAG_TO_WIT);
        input[8 * TAG_OFF_INIT] = b_init;
        let tag_out = KeccakParams::qs_keccak(q, &input, SPEND_WIT_OFF_TAG_STATES, 8 * M);

        let l = Combination::new(chal2, &SPEND_COMBINE_DST);
        let s: [Q::Val<1>; N] = core::array::from_fn(|i| q.witness_byte(SPEND_WIT_OFF_S + i));
        let lp = qs_eval_combined_public_map(q, self.vk, &s, &l);
        let mut ly = q.val_const::<OUTPUT_DEGREE>(Block::ZERO);
        for k in 0..M {
            let byte = qs_byte::<Q, OUTPUT_DEGREE>(q, &tag_out, k);
            ly = q.val_add(&ly, &q.val_scale(l.coeff(k), &byte));
        }
        let x = q.val_add(&ly, &q.val_lift::<2, OUTPUT_DEGREE>(&lp));
        q.add_constraint::<OUTPUT_DEGREE>(&x);

        // V2: Com() of the updated state.
        let public = com_state(&[0; NF_BYTES], 0, &[0; R_BYTES]);
        let input = qs_input(q, &public, &SPEND_COM_NEXT_TO_WIT);
        let out = KeccakParams::qs_keccak(q, &input, SPEND_WIT_OFF_COM_NEXT_STATES, 8 * COMMITMENT_BYTES);
        add_output_constraints(q, &out, &self.c_next);
    }
}

pub(super) struct SpendState {
    pub(super) nf: Nullifier,
    pub(super) t: Balance,
    pub(super) r: Opening,
    pub(super) x: Balance,
    pub(super) is_init: bool,
    pub(super) s: Preimage,
    pub(super) nf_next: Nullifier,
    pub(super) t_next: Balance,
    pub(super) r_next: Opening,
}

pub(super) fn encode_spend_witness(st: &SpendState, d: Balance, ctx_cred: &Context) -> Vec<u8> {
    let mut w = vec![0u8; SPEND_WITNESS_BYTES];
    let mut put = |off: usize, b: &[u8]| w[off..off + b.len()].copy_from_slice(b);
    let com_in = com_state(&st.nf, st.t, &st.r);
    let c: Commitment = keccak800::keccak_p800(com_in)[..COMMITMENT_BYTES].try_into().unwrap();
    put(SPEND_WIT_OFF_R, &st.r);
    put(SPEND_WIT_OFF_T, &st.t.to_le_bytes());
    put(SPEND_WIT_OFF_X, &st.x.to_le_bytes());
    put(SPEND_WIT_OFF_C, &c);
    put(SPEND_WIT_OFF_NF_NEXT, &st.nf_next);
    put(SPEND_WIT_OFF_T_NEXT, &st.t_next.to_le_bytes());
    put(SPEND_WIT_OFF_R_NEXT, &st.r_next);
    put(SPEND_WIT_OFF_S, &st.s);
    put(SPEND_WIT_OFF_CARRIES, &[encode_carries(st.t, st.x, st.t_next, d, st.is_init)]);
    KeccakParams::encode_committed_states(&mut w[SPEND_WIT_OFF_COM_STATES..], com_in);
    KeccakParams::encode_committed_states(
        &mut w[SPEND_WIT_OFF_TAG_STATES..],
        tag_state(&c, st.x, ctx_cred, st.is_init),
    );
    KeccakParams::encode_committed_states(
        &mut w[SPEND_WIT_OFF_COM_NEXT_STATES..],
        com_state(&st.nf_next, st.t_next, &st.r_next),
    );
    w
}

pub(super) const SPEND_PROOF_BYTES: usize = voleith::proof_bytes::<SpendRelation>(SPEND_WITNESS_BYTES);
pub const SPEND_REQUEST_BYTES: usize = NF_BYTES + BALANCE_BYTES + COMMITMENT_BYTES + SPEND_PROOF_BYTES;
pub const SPEND_RESPONSE_BYTES: usize = BALANCE_BYTES + N;
const _: () = assert!(SPEND_PROOF_BYTES == if KeccakParams::QS_DEGREE == 9 { 17776 } else { 13501 });

const REQ_OFF_D: usize = NF_BYTES;
const REQ_OFF_C_NEXT: usize = REQ_OFF_D + BALANCE_BYTES;
const REQ_OFF_PROOF: usize = REQ_OFF_C_NEXT + COMMITMENT_BYTES;

impl Credential {
    /// Generate a request to spend `d` from the credential's balance, where the credential was
    /// issued by the Moderator with verification key `vk` for the credential context.
    /// `challenge_digest` binds the challenge that triggered the spend to the proof;
    /// [`verify_spend`] must be called with the same digest. Returns the pending spend and the
    /// request to send to the Moderator.
    ///
    /// The request reveals the credential's nullifier, so once a request has been sent the
    /// credential must not be used for another spend request; doing so links the requests and will
    /// be rejected by the Moderator as a double spend. Keep the credential only as long as needed
    /// to retry sending the same request.
    ///
    /// Note that `d == 0` is permitted by the spend circuit (a zero-amount spend refreshes the
    /// credential and folds any pending refund into its balance); Moderators that do not wish to
    /// allow zero-amount spends must reject `d == 0`.
    ///
    /// Returns:
    /// - [`Error::WrongModerator`] if the credential wasn't issued by `vk` for `ctx_cred`,
    /// - [`Error::InsufficientBalance`] if `d` exceeds the credential's balance (including any
    ///   refund),
    /// - [`Error::ChangeOverflow`] if the change left over after applying the spend and refund
    ///   exceeds [`Balance::MAX`].
    pub fn spend_request(
        &self,
        vk: &VerifyKey,
        d: Balance,
        ctx_cred: &Context,
        challenge_digest: &ChallengeDigest,
        rng: &mut (impl CryptoRng + ?Sized),
    ) -> Result<(PendingSpend, Vec<u8>), Error> {
        let mut seed = [0u8; SEED_BYTES];
        rng.fill_bytes(&mut seed);
        self.spend_request_with_seed(vk, d, ctx_cred, challenge_digest, &seed)
    }

    pub(super) fn spend_request_with_seed(
        &self,
        vk: &VerifyKey,
        d: Balance,
        ctx_cred: &Context,
        challenge_digest: &ChallengeDigest,
        seed: &Seed,
    ) -> Result<(PendingSpend, Vec<u8>), Error> {
        let expected_tag = tag(&commit(&self.nf, self.t, &self.r), self.x, ctx_cred, self.is_init);
        if !bool::from(vk.uov().eval(&self.s).ct_eq(&expected_tag)) {
            return Err(Error::WrongModerator);
        }
        let (lo, carry) = self.t.overflowing_add(self.x);
        let (t_next, borrow) = lo.overflowing_sub(d);
        let carry = Choice::from(u8::from(carry));
        let borrow = Choice::from(u8::from(borrow));
        if bool::from(carry ^ borrow) {
            return Err(if bool::from(carry) { Error::ChangeOverflow } else { Error::InsufficientBalance });
        }

        let (nf_next, r_next, rho) = expand_spend_seed(seed);
        let c_next = commit(&nf_next, t_next, &r_next);
        let st = SpendState {
            nf: self.nf,
            t: self.t,
            r: self.r,
            x: self.x,
            is_init: self.is_init,
            s: self.s,
            nf_next,
            t_next,
            r_next,
        };
        let w = encode_spend_witness(&st, d, ctx_cred);
        let rel = SpendRelation {
            vk: vk.uov(),
            nf: self.nf,
            d,
            c_next,
            ctx_cred: *ctx_cred,
            challenge_digest: *challenge_digest,
        };
        let proof = voleith::prove(&rel, &w, &rho);

        let mut req = Vec::with_capacity(SPEND_REQUEST_BYTES);
        req.extend_from_slice(&self.nf);
        req.extend_from_slice(&d.to_le_bytes());
        req.extend_from_slice(&c_next);
        req.extend_from_slice(&proof);
        Ok((PendingSpend { nf: nf_next, t: t_next, r: r_next, c: c_next, ctx_cred: *ctx_cred }, req))
    }
}

/// Verify a spend request with the Moderator's verification key: check the spend proof for the
/// given key, credential context, and challenge digest. On success, returns the [`PendingRefund`]
/// holding the nullifier of the spent credential, the amount spent, and the state needed to
/// respond with [`PendingRefund::issue_refund`].
///
/// Returns [`Error::InvalidRequest`] if the request has the wrong length or its proof doesn't
/// verify (including if `ctx_cred` or `challenge_digest` doesn't match).
///
/// Note that `d == 0` satisfies the spend circuit; callers must enforce `d > 0` or
/// `d == expected_amount` as required by the application.
///
/// It's the caller's responsibility to check that the amount spent is what it expects, to record
/// the nullifier of every credential spent under this key and credential context, and to reject a
/// request whose nullifier it has already recorded. Records must be kept for as long as
/// credentials for this key and credential context are accepted. The nullifier may be recorded once
/// this function succeeds, before calling [`PendingRefund::issue_refund`].
pub fn verify_spend(
    vk: &VerifyKey,
    request: &[u8],
    ctx_cred: &Context,
    challenge_digest: &ChallengeDigest,
) -> Result<PendingRefund, Error> {
    if request.len() != SPEND_REQUEST_BYTES {
        return Err(Error::InvalidRequest);
    }
    let nf: Nullifier = request[..NF_BYTES].try_into().unwrap();
    let d = u64::from_le_bytes(request[REQ_OFF_D..REQ_OFF_C_NEXT].try_into().unwrap());
    let c_next: Commitment = request[REQ_OFF_C_NEXT..REQ_OFF_PROOF].try_into().unwrap();
    let rel = SpendRelation { vk: vk.uov(), nf, d, c_next, ctx_cred: *ctx_cred, challenge_digest: *challenge_digest };
    if !voleith::verify(&rel, &request[REQ_OFF_PROOF..]) {
        return Err(Error::InvalidRequest);
    }
    let vk_digest = *vk.uov().digest();
    Ok(PendingRefund { nf, d, c_next, vk_digest, ctx_cred: *ctx_cred })
}

impl PendingRefund {
    /// Respond to the verified spend request with the Moderator's issuance key: sign the updated
    /// state with the given refund. Returns the response to send to the Client.
    ///
    /// Issue at most one refund per spend: once a response has been sent, don't call this method
    /// again, as the Client could then choose between responses with different refunds.
    ///
    /// Returns [`Error::WrongModerator`] if `sk` doesn't correspond to the verification key used by
    /// [`verify_spend`] (for example after a key rotation), and [`Error::SigningFailed`] if signature
    /// derivation fails.
    pub fn issue_refund(&self, sk: &IssueKey, refund: Balance) -> Result<SpendResponse, Error> {
        if *sk.verify_key().uov().digest() != self.vk_digest {
            return Err(Error::WrongModerator);
        }
        let s =
            sk.derive_preimage(&tag(&self.c_next, refund, &self.ctx_cred, false)).map_err(|_| Error::SigningFailed)?;
        let mut response = [0u8; SPEND_RESPONSE_BYTES];
        response[..BALANCE_BYTES].copy_from_slice(&refund.to_le_bytes());
        response[BALANCE_BYTES..].copy_from_slice(&s);
        Ok(response)
    }
}

impl PendingSpend {
    /// Finalize the spend with the Moderator's verification key.
    ///
    /// Returns [`Error::InvalidResponse`] if `response` has the wrong length or isn't a valid
    /// signature of the updated state and the refund under `vk`. The pending spend is left intact
    /// so the caller can retry with a valid response.
    pub fn finalize_spend(&self, vk: &VerifyKey, response: &[u8]) -> Result<Credential, Error> {
        if response.len() != SPEND_RESPONSE_BYTES {
            return Err(Error::InvalidResponse);
        }
        let x = u64::from_le_bytes(response[..BALANCE_BYTES].try_into().unwrap());
        let s: Preimage = response[BALANCE_BYTES..].try_into().unwrap();
        if vk.uov().eval(&s) != tag(&self.c, x, &self.ctx_cred, false) {
            return Err(Error::InvalidResponse);
        }
        Ok(Credential { nf: self.nf, t: self.t, r: self.r, x, is_init: false, s })
    }
}
