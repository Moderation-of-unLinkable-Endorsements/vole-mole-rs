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

//! Known-answer tests and unit tests for VOLE-ACT.

use serde_json::{Value, json};

use super::*;
use crate::circuit::keccak800::{NUM_COMMITTED_STATES, SEGMENT_START};
use crate::kat::*;
use crate::voleith::params::QS_DEGREE;

fn spend_witness(tok: &Token, p: &PendingSpend, d: Credits, ctx_iss: &Context) -> Vec<u8> {
    let st = spend::SpendState {
        nf: tok.nf,
        t: tok.t,
        r: tok.r,
        x: tok.x,
        s: tok.s,
        nf_next: p.nf,
        t_next: p.t,
        r_next: p.r,
    };
    spend::encode_spend_witness(&st, d, ctx_iss)
}

struct KatSpend {
    seed: Seed,
    challenge_digest: ChallengeDigest,
    d: Credits,
    refund: Credits,
}

struct KatCase {
    issue_seed: Seed,
    ctx_iss: Context,
    initial_credits: Credits,
    issuer_sk: [u8; SECRET_KEY_BYTES],
    spends: Vec<KatSpend>,
}

fn kat_cases() -> Vec<KatCase> {
    let spend = |seed, challenge_digest, d, refund| KatSpend { seed, challenge_digest, d, refund };
    vec![
        // Spend nothing, then spend the only credit.
        KatCase {
            issue_seed: [0; SEED_BYTES],
            ctx_iss: [0; CTX_BYTES],
            initial_credits: 1,
            issuer_sk: filled(0x60),
            spends: vec![
                spend([0; SEED_BYTES], [0; CHALLENGE_DIGEST_BYTES], 0, 0),
                spend([0x01; SEED_BYTES], filled(0x70), 1, 0),
            ],
        },
        // Spend with a refund, then spend the whole balance, including the refund.
        KatCase {
            issue_seed: filled(0x50),
            ctx_iss: filled(0x10),
            initial_credits: 100,
            issuer_sk: filled(0x61),
            spends: vec![spend(filled(0x90), filled(0x71), 30, 3), spend(filled(0xa0), filled(0x72), 73, 5)],
        },
        // Maximum credit values: t + x overflows 64 bits in the second spend.
        KatCase {
            issue_seed: [0xff; SEED_BYTES],
            ctx_iss: [0xff; CTX_BYTES],
            initial_credits: Credits::MAX,
            issuer_sk: filled(0x62),
            spends: vec![
                spend([0xff; SEED_BYTES], [0xff; CHALLENGE_DIGEST_BYTES], 1, Credits::MAX),
                spend([0xfe; SEED_BYTES], [0xfe; CHALLENGE_DIGEST_BYTES], Credits::MAX, Credits::MAX),
            ],
        },
    ]
}

fn generate_kat() -> Value {
    let mut cases = vec![];
    for (i, kat) in kat_cases().iter().enumerate() {
        let sk = SecretKey::new(&kat.issuer_sk);
        let pk = sk.public_key();
        let vk = VerifyingKey::new(pk.as_bytes());
        assert_eq!(&vk, sk.verifying_key());
        let (pending, request) = issue::issue_request_with_seed(&kat.ctx_iss, &kat.issue_seed);
        let response = issue_response(&sk, &request, &kat.ctx_iss, kat.initial_credits)
            .unwrap_or_else(|e| panic!("issuance proof of case {i} verifies: {e}"));
        let (nf, r) = (pending.nf, pending.r);
        let mut token = pending.finalize_issue(pk, &kat.ctx_iss, &response).expect("issuance finalizes");
        assert_eq!((token.t, token.x), (0, kat.initial_credits));
        assert_eq!(token.balance(), Some(kat.initial_credits));

        // Each spend must use a distinct seed, so that no nullifier repeats.
        let mut nullifiers = std::collections::HashSet::from([nf]);
        let mut spends = vec![];
        for s in &kat.spends {
            let prev = Token::from_bytes(&token.to_bytes()).unwrap();
            let (pend, request) =
                token.spend_request_with_seed(pk, &kat.ctx_iss, &s.challenge_digest, s.d, &s.seed).unwrap();
            assert!(nullifiers.insert(pend.nf), "repeated nullifier in case {i}");
            let witness = spend_witness(&prev, &pend, s.d, &kat.ctx_iss);
            assert_eq!(parse_unverified_spend_request(&request), Some((prev.nf, s.d)));
            let (verified_nf, verified_d, verified) = verify_spend(&vk, &request, &kat.ctx_iss, &s.challenge_digest)
                .unwrap_or_else(|| panic!("spend proof of case {i} verifies"));
            assert!(verified_nf == prev.nf && verified_d == s.d);
            let spend_resp =
                issue_refund(&sk, verified, s.refund).unwrap_or_else(|(_, e)| panic!("refund of case {i} signs: {e}"));
            let (nf_next, t_next, r_next) = (pend.nf, pend.t, pend.r);
            token = pend.finalize_spend(pk, &kat.ctx_iss, &spend_resp).expect("spend finalizes");
            assert!(token.t == t_next && token.x == s.refund);
            assert_eq!(token.balance(), t_next.checked_add(s.refund));
            spends.push(json!({
                "spend_seed": hex(&s.seed),
                "challenge_digest": hex(&s.challenge_digest),
                "d": s.d,
                "refund": s.refund,
                "nf_next": hex(&nf_next),
                "t_next": t_next,
                "r_next": hex(&r_next),
                "spend_witness": hex(&witness),
                "spend_request": hex(&request),
                "spend_response": hex(&spend_resp),
            }));
        }

        cases.push(json!({
            "issue_seed": hex(&kat.issue_seed),
            "ctx_iss": hex(&kat.ctx_iss),
            "initial_credits": kat.initial_credits,
            "issuer_sk": hex(&kat.issuer_sk),
            "nf": hex(&nf),
            "r": hex(&r),
            "commitment": hex(&commit(&nf, &kat.ctx_iss, 0, &r)),
            "issue_witness": hex(&issue::encode_issue_witness(&nf, &kat.ctx_iss, &r)),
            "issue_request": hex(&request),
            "issue_response": hex(&response),
            "spends": spends,
        }));
    }

    json!({
        "description": "VOLE-ACT issuance and spend known-answer tests, generated by src/act/tests.rs. Byte \
            strings are hex encoded, and credit amounts (initial_credits, d, refund, t_next) are numbers. \
            issuer_sk is the Issuer's compact secret key. The token is spent once for each entry of spends, \
            and each spend after the first spends the change token of the previous one.",
        "version": VERSION,
        "voleith_params": params_name::<VoleithParams>(),
        "qs_degree": QS_DEGREE,
        "committed_states": &SEGMENT_START[1..=NUM_COMMITTED_STATES],
        "issue_witness_bytes": issue::ISSUE_WITNESS_BYTES,
        "issue_proof_bytes": ISSUE_PROOF_BYTES,
        "spend_witness_bytes": spend::SPEND_WITNESS_BYTES,
        "spend_proof_bytes": SPEND_PROOF_BYTES,
        "cases": cases,
    })
}

#[test]
fn act_kat_is_generated() {
    check_or_regenerate("act_kat.json", &generate_kat(), &|key, _| match key {
        "issue_request" => {
            Some((COMMITMENT_BYTES, voleith::layout::<issue::IssueRelation>(issue::ISSUE_WITNESS_BYTES)))
        }
        "spend_request" => Some((
            NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES,
            voleith::layout::<spend::SpendRelation>(spend::SPEND_WITNESS_BYTES),
        )),
        _ => None,
    });
}

fn issue_token(sk: &SecretKey, initial_credits: Credits, ctx_iss: &Context, seed_byte: u8) -> Token {
    let (pending, req) = issue::issue_request_with_seed(ctx_iss, &[seed_byte; SEED_BYTES]);
    let resp = issue_response(sk, &req, ctx_iss, initial_credits).expect("valid issue request");
    pending.finalize_issue(sk.public_key(), ctx_iss, &resp).expect("valid issue response")
}

#[test]
fn zero_initial_credit() {
    let sk = SecretKey::new(&[1u8; SECRET_KEY_BYTES]);
    let ctx: Context = *b"act-ctx-zero-000";
    let (pending, valid_req) = issue::issue_request_with_seed(&ctx, &[2u8; SEED_BYTES]);
    assert_eq!(issue_response(&sk, &valid_req, &ctx, 0), Err(Error::ZeroInitialCredit));
    assert_eq!(issue_response(&sk, &[], &ctx, 0), Err(Error::ZeroInitialCredit));

    // Even if a malicious Issuer signs Tag(c, 0), finalize_issue rejects initial_credits == 0.
    let c = commit(&pending.nf, &ctx, 0, &pending.r);
    let s = sk.derive_preimage(&tag(&c, 0)).unwrap();
    let zero_resp = encode_signed_credits(0, &s);
    assert!(pending.finalize_issue(sk.public_key(), &ctx, &zero_resp).is_err());
}

#[test]
fn issue_negative_cases() {
    let sk = SecretKey::new(&[10u8; SECRET_KEY_BYTES]);
    let other_sk = SecretKey::new(&[11u8; SECRET_KEY_BYTES]);
    assert_eq!(format!("{sk:?}"), "SecretKey { .. }");
    assert_eq!(format!("{:?}", sk.public_key()), "PublicKey { .. }");
    assert_ne!(sk.public_key(), other_sk.public_key());

    let ctx: Context = *b"act-ctx-iss-0001";
    let wrong_ctx: Context = *b"act-ctx-iss-0002";
    let initial_credits = 100;

    let (pending, req) = issue::issue_request_with_seed(&ctx, &[12u8; SEED_BYTES]);
    assert_eq!(req.len(), ISSUE_REQUEST_BYTES);

    // Malformed request lengths.
    assert_eq!(issue_response(&sk, &[], &ctx, initial_credits), Err(Error::InvalidRequest));
    assert_eq!(issue_response(&sk, &req[..ISSUE_REQUEST_BYTES - 1], &ctx, initial_credits), Err(Error::InvalidRequest));
    let mut too_long = req.clone();
    too_long.push(0);
    assert_eq!(issue_response(&sk, &too_long, &ctx, initial_credits), Err(Error::InvalidRequest));

    // Wrong issuance context.
    assert_eq!(issue_response(&sk, &req, &wrong_ctx, initial_credits), Err(Error::InvalidRequest));

    // Commitment and proof byte tampering.
    for pos in [0, COMMITMENT_BYTES - 1, COMMITMENT_BYTES, COMMITMENT_BYTES + ISSUE_PROOF_BYTES / 2, req.len() - 1] {
        let mut tampered = req.clone();
        tampered[pos] ^= 1;
        assert_eq!(
            issue_response(&sk, &tampered, &ctx, initial_credits),
            Err(Error::InvalidRequest),
            "tampered issue byte {pos}"
        );
    }

    // Wrong issuer key, wrong ctx_iss, malformed lengths, or tampered response during
    // finalize_issue (preserving pending on error).
    let resp = issue_response(&sk, &req, &ctx, initial_credits).unwrap();
    assert_eq!(resp.len(), ISSUE_RESPONSE_BYTES);
    let pending = pending.finalize_issue(other_sk.public_key(), &ctx, &resp).unwrap_err();
    let pending = pending.finalize_issue(sk.public_key(), &wrong_ctx, &resp).unwrap_err();
    let pending = pending.finalize_issue(sk.public_key(), &ctx, &[]).unwrap_err();
    let pending = pending.finalize_issue(sk.public_key(), &ctx, &resp[..ISSUE_RESPONSE_BYTES - 1]).unwrap_err();
    let mut long_resp = resp.to_vec();
    long_resp.push(0);
    let mut pending = pending.finalize_issue(sk.public_key(), &ctx, &long_resp).unwrap_err();
    for pos in [0, CREDIT_BYTES, ISSUE_RESPONSE_BYTES - 1] {
        let mut bad_resp = resp;
        bad_resp[pos] ^= 1;
        pending = pending.finalize_issue(sk.public_key(), &ctx, &bad_resp).unwrap_err();
    }
    let token = pending.finalize_issue(sk.public_key(), &ctx, &resp).unwrap();
    assert_eq!(token.balance(), Some(initial_credits));
}

#[test]
fn spend_negative_cases() {
    let sk = SecretKey::new(&[20u8; SECRET_KEY_BYTES]);
    let other_sk = SecretKey::new(&[21u8; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    // Independently expanded verifying key (no SecretKey required for verification).
    assert_eq!(VERIFYING_KEY_BYTES, PUBLIC_KEY_BYTES);
    let vk = VerifyingKey::new(pk.as_bytes());
    let other_vk = other_sk.verifying_key();
    let ctx: Context = *b"act-ctx-spd-0001";
    let wrong_ctx: Context = *b"act-ctx-spd-0002";
    let cd: ChallengeDigest = [0x42; CHALLENGE_DIGEST_BYTES];
    let wrong_cd: ChallengeDigest = [0x43; CHALLENGE_DIGEST_BYTES];

    let token = issue_token(&sk, 10, &ctx, 22);

    // Wrong issuer key or issuance context.
    let (token, err) =
        token.spend_request_with_seed(other_sk.public_key(), &ctx, &cd, 1, &[23u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::WrongIssuer);
    let (token, err) = token.spend_request_with_seed(pk, &wrong_ctx, &cd, 1, &[23u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::WrongIssuer);

    // Insufficient balance on freshly issued token (t == 0, x == 10).
    let (token, err) = token.spend_request_with_seed(pk, &ctx, &cd, 11, &[23u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::InsufficientBalance);

    // Valid spend producing a token with refund x = 5 (credit = 6, refund = 5, total = 11).
    let (pend, sreq) = token.spend_request_with_seed(pk, &ctx, &cd, 4, &[24u8; SEED_BYTES]).unwrap();
    assert_eq!(sreq.len(), SPEND_REQUEST_BYTES);

    // Malformed spend request lengths.
    assert!(verify_spend(&vk, &[], &ctx, &cd).is_none());
    assert!(verify_spend(&vk, &sreq[..SPEND_REQUEST_BYTES - 1], &ctx, &cd).is_none());
    let mut too_long = sreq.clone();
    too_long.push(0);
    assert!(verify_spend(&vk, &too_long, &ctx, &cd).is_none());

    // Wrong issuance context, wrong challenge digest, or wrong verifying key.
    assert!(verify_spend(&vk, &sreq, &wrong_ctx, &cd).is_none());
    assert!(verify_spend(&vk, &sreq, &ctx, &wrong_cd).is_none());
    assert!(verify_spend(other_vk, &sreq, &ctx, &cd).is_none());

    // Spend request byte tampering across nf, d, c_next, and proof.
    let proof_off = NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES;
    for pos in
        [0, NF_BYTES, NF_BYTES + CREDIT_BYTES, proof_off, proof_off + SPEND_PROOF_BYTES / 2, SPEND_REQUEST_BYTES - 1]
    {
        let mut tampered = sreq.clone();
        tampered[pos] ^= 1;
        assert!(verify_spend(&vk, &tampered, &ctx, &cd).is_none(), "tampered spend byte {pos}");
    }

    // Verify-only (no-update) flow: discard VerifiedSpend without issuing a refund.
    let (nf_only, d_only, _verified_unused) = verify_spend(&vk, &sreq, &ctx, &cd).expect("valid spend");
    assert_eq!(d_only, 4);

    // Verify, test VerifiedSpend serialization + WrongIssuer recovery, and issue refund.
    let (nf, d, verified) = verify_spend(&vk, &sreq, &ctx, &cd).expect("valid spend");
    assert_eq!((nf, d), (nf_only, 4));
    assert_eq!(format!("{verified:?}"), "VerifiedSpend { .. }");
    let vs_bytes = verified.to_bytes();
    assert!(VerifiedSpend::from_trusted_bytes(&vs_bytes[..VERIFIED_SPEND_BYTES - 1]).is_none());
    assert!(VerifiedSpend::from_trusted_bytes(&[0u8; VERIFIED_SPEND_BYTES + 1]).is_none());
    let verified = VerifiedSpend::from_trusted_bytes(&vs_bytes).unwrap();
    // Passing the wrong SecretKey returns (verified, Error::WrongIssuer) without discarding it.
    let (verified, err) = issue_refund(&other_sk, verified, 5).unwrap_err();
    assert_eq!(err, Error::WrongIssuer);
    let sresp = issue_refund(&sk, verified, 5).expect("valid refund after key retry");
    assert_eq!(sresp.len(), SPEND_RESPONSE_BYTES);

    // Malformed or tampered spend responses, wrong ctx_iss, and wrong pk (preserving pend on error).
    let pend = pend.finalize_spend(other_sk.public_key(), &ctx, &sresp).unwrap_err();
    let pend = pend.finalize_spend(pk, &wrong_ctx, &sresp).unwrap_err();
    let pend = pend.finalize_spend(pk, &ctx, &[]).unwrap_err();
    let pend = pend.finalize_spend(pk, &ctx, &sresp[..SPEND_RESPONSE_BYTES - 1]).unwrap_err();
    let mut long_resp = sresp.to_vec();
    long_resp.push(0);
    let mut pend = pend.finalize_spend(pk, &ctx, &long_resp).unwrap_err();
    for pos in [0, CREDIT_BYTES, SPEND_RESPONSE_BYTES - 1] {
        let mut bad_resp = sresp;
        bad_resp[pos] ^= 1;
        pend = pend.finalize_spend(pk, &ctx, &bad_resp).unwrap_err();
    }

    // Insufficient balance with non-zero refund (6 + 5 = 11 < 12).
    let next_token = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((next_token.t, next_token.x), (6, 5));
    assert_eq!(next_token.balance(), Some(11));
    let (_, err) = next_token.spend_request_with_seed(pk, &ctx, &cd, 12, &[25u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::InsufficientBalance);
}

#[test]
fn spend_u64_max_boundaries() {
    let sk = SecretKey::new(&[30u8; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let vk = sk.verifying_key();
    let ctx: Context = *b"act-ctx-max-0001";
    let cd: ChallengeDigest = [0x77; CHALLENGE_DIGEST_BYTES];

    // Start with freshly issued token: t = 0, x = u64::MAX.
    let tok_max = issue_token(&sk, u64::MAX, &ctx, 31);
    assert_eq!((tok_max.t, tok_max.x), (0, u64::MAX));
    assert_eq!(tok_max.balance(), Some(u64::MAX));

    // Obtain a token with t = u64::MAX, x = u64::MAX via a 0-credit spend with refund = u64::MAX.
    let (pend, sreq) = tok_max.spend_request_with_seed(pk, &ctx, &cd, 0, &[32u8; SEED_BYTES]).unwrap();
    let (_, d, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("valid 0-spend");
    assert_eq!(d, 0);
    let sresp = issue_refund(&sk, verified, u64::MAX).unwrap();
    let tok_max_max = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((tok_max_max.t, tok_max_max.x), (u64::MAX, u64::MAX));
    assert_eq!(tok_max_max.balance(), None);

    // t = u64::MAX, x = u64::MAX: d < u64::MAX overflows change, preserving token.
    let (tok_max_max, err) = tok_max_max.spend_request_with_seed(pk, &ctx, &cd, 0, &[33u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::ChangeOverflow);
    let (tok_max_max, err) =
        tok_max_max.spend_request_with_seed(pk, &ctx, &cd, u64::MAX - 1, &[33u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::ChangeOverflow);
    // t = u64::MAX, x = u64::MAX, d = u64::MAX -> t_next = u64::MAX (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_max.spend_request_with_seed(pk, &ctx, &cd, u64::MAX, &[34u8; SEED_BYTES]).unwrap();
    let (_, d, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("max+max-max verifies");
    assert_eq!(d, u64::MAX);
    let sresp = issue_refund(&sk, verified, 0).unwrap();
    let after = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((after.t, after.x), (u64::MAX, 0));
    assert_eq!(after.balance(), Some(u64::MAX));

    // Obtain a token with t = u64::MAX, x = 1.
    let tok_max2 = issue_token(&sk, u64::MAX, &ctx, 35);
    let (pend, sreq) = tok_max2.spend_request_with_seed(pk, &ctx, &cd, 0, &[36u8; SEED_BYTES]).unwrap();
    let (_, _, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("valid 0-spend with refund 1");
    let sresp = issue_refund(&sk, verified, 1).unwrap();
    let tok_max_1 = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((tok_max_1.t, tok_max_1.x), (u64::MAX, 1));
    assert_eq!(tok_max_1.balance(), None);

    // t = u64::MAX, x = 1, d = 0 -> ChangeOverflow (carry = 1, borrow = 0).
    let (tok_max_1, err) = tok_max_1.spend_request_with_seed(pk, &ctx, &cd, 0, &[37u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::ChangeOverflow);
    // t = u64::MAX, x = 1, d = 1 -> t_next = u64::MAX (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_1.spend_request_with_seed(pk, &ctx, &cd, 1, &[38u8; SEED_BYTES]).unwrap();
    let (_, d, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("max+1-1 verifies");
    assert_eq!(d, 1);
    let sresp = issue_refund(&sk, verified, 1).unwrap();
    let tok_max_1 = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((tok_max_1.t, tok_max_1.x), (u64::MAX, 1));

    // t = u64::MAX, x = 1, d = 2 -> t_next = u64::MAX - 1 (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_1.spend_request_with_seed(pk, &ctx, &cd, 2, &[39u8; SEED_BYTES]).unwrap();
    let (_, d, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("max+1-2 verifies");
    assert_eq!(d, 2);
    let sresp = issue_refund(&sk, verified, 0).unwrap();
    let after = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((after.t, after.x), (u64::MAX - 1, 0));

    // Spend entire balance down to 0, then verify 0-balance token rejects d = 1 and accepts d = 0.
    let (pend, sreq) = after.spend_request_with_seed(pk, &ctx, &cd, u64::MAX - 1, &[40u8; SEED_BYTES]).unwrap();
    let (_, _, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("max-1 - max-1 verifies");
    let sresp = issue_refund(&sk, verified, 0).unwrap();
    let tok_zero = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((tok_zero.t, tok_zero.x), (0, 0));
    assert_eq!(tok_zero.balance(), Some(0));
    let (tok_zero, err) = tok_zero.spend_request_with_seed(pk, &ctx, &cd, 1, &[41u8; SEED_BYTES]).unwrap_err();
    assert_eq!(err, Error::InsufficientBalance);
    let (pend, sreq) = tok_zero.spend_request_with_seed(pk, &ctx, &cd, 0, &[42u8; SEED_BYTES]).unwrap();
    let (_, _, verified) = verify_spend(vk, &sreq, &ctx, &cd).expect("0-0 verifies");
    let sresp = issue_refund(&sk, verified, 0).unwrap();
    let tok_zero_next = pend.finalize_spend(pk, &ctx, &sresp).unwrap();
    assert_eq!((tok_zero_next.t, tok_zero_next.x), (0, 0));
}

#[test]
fn serialization_roundtrip_and_validation() {
    let ctx_iss: Context = [0x11; CTX_BYTES];
    let wrong_ctx: Context = [0x99; CTX_BYTES];
    let cd: ChallengeDigest = [0x55; CHALLENGE_DIGEST_BYTES];
    let sk = SecretKey::new(&[0x22; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let vk = sk.verifying_key();

    // PendingToken roundtrip, redacted Debug, validation, and tamper detection.
    assert_eq!(PENDING_TOKEN_BYTES, 40);
    assert_eq!(PENDING_SPEND_BYTES, 48);
    assert_eq!(VERIFIED_SPEND_BYTES, 64);
    let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &[0x33; SEED_BYTES]);
    assert_eq!(format!("{pending:?}"), "PendingToken { .. }");
    let pending_bytes = pending.to_bytes();
    assert!(PendingToken::from_bytes(&pending_bytes[..PENDING_TOKEN_BYTES - 1]).is_none());
    assert!(PendingToken::from_bytes(&[0u8; PENDING_TOKEN_BYTES + 1]).is_none());

    let pending2 = PendingToken::from_bytes(&pending_bytes).unwrap();
    assert_eq!(pending2.to_bytes(), pending_bytes);
    let resp = issue_response(&sk, &req, &ctx_iss, 100).unwrap();
    // Finalizing with the wrong ctx_iss or flipping any field recomputes a different commitment.
    let bad_ctx_pending = PendingToken::from_bytes(&pending_bytes).unwrap();
    assert!(bad_ctx_pending.finalize_issue(pk, &wrong_ctx, &resp).is_err());
    for off in [0, NF_BYTES] {
        let mut tampered = pending_bytes;
        tampered[off] ^= 1;
        let bad_pending = PendingToken::from_bytes(&tampered).unwrap();
        assert!(bad_pending.finalize_issue(pk, &ctx_iss, &resp).is_err());
    }
    let token = pending2.finalize_issue(pk, &ctx_iss, &resp).unwrap();
    assert_eq!(format!("{token:?}"), "Token { .. }");

    // Token roundtrip and validation.
    let token_bytes = token.to_bytes();
    assert!(Token::from_bytes(&token_bytes[..TOKEN_BYTES - 1]).is_none());
    assert!(Token::from_bytes(&[0u8; TOKEN_BYTES + 1]).is_none());
    let token2 = Token::from_bytes(&token_bytes).unwrap();
    assert_eq!(token2.to_bytes(), token_bytes);
    assert_eq!((token2.t, token2.x), (0, 100));
    assert_eq!(token2.balance(), Some(100));

    // PendingSpend roundtrip, redacted Debug, validation (including t == 0 change), and tamper detection.
    let (pend_spend, sreq) = token2.spend_request_with_seed(pk, &ctx_iss, &cd, 100, &[0x44; SEED_BYTES]).unwrap();
    assert_eq!(format!("{pend_spend:?}"), "PendingSpend { .. }");
    let pend_bytes = pend_spend.to_bytes();
    assert!(PendingSpend::from_bytes(&pend_bytes[..PENDING_SPEND_BYTES - 1]).is_none());
    assert!(PendingSpend::from_bytes(&[0u8; PENDING_SPEND_BYTES + 1]).is_none());
    let pend_spend2 = PendingSpend::from_bytes(&pend_bytes).unwrap();
    assert_eq!(pend_spend2.to_bytes(), pend_bytes);
    let (_, _, verified) = verify_spend(vk, &sreq, &ctx_iss, &cd).unwrap();
    let sresp = issue_refund(&sk, verified, 25).unwrap();
    // Finalizing with the wrong ctx_iss or flipping any field recomputes a different commitment.
    let bad_ctx_pend = PendingSpend::from_bytes(&pend_bytes).unwrap();
    assert!(bad_ctx_pend.finalize_spend(pk, &wrong_ctx, &sresp).is_err());
    for off in [0, NF_BYTES, NF_BYTES + CREDIT_BYTES] {
        let mut tampered = pend_bytes;
        tampered[off] ^= 1;
        let bad_pend = PendingSpend::from_bytes(&tampered).unwrap();
        assert!(bad_pend.finalize_spend(pk, &ctx_iss, &sresp).is_err());
    }
    let change = pend_spend2.finalize_spend(pk, &ctx_iss, &sresp).unwrap();
    assert_eq!((change.t, change.x), (0, 25));
    assert_eq!(change.balance(), Some(25));
}

#[test]
fn pre_verify_parsing_zero_spend_and_error_variants() {
    let ctx_iss: Context = [0x61; CTX_BYTES];
    let cd: ChallengeDigest = [0x65; CHALLENGE_DIGEST_BYTES];
    let sk = SecretKey::new(&[0x62; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let vk = sk.verifying_key();

    // Spend with d == 0 satisfies the circuit; parse_unverified_spend_request lets callers inspect d beforehand.
    let token = issue_token(&sk, 40, &ctx_iss, 0x63);
    let expected_nf = token.nf;
    let (pend_spend, mut sreq) = token.spend_request_with_seed(pk, &ctx_iss, &cd, 0, &[0x64; SEED_BYTES]).unwrap();
    assert!(parse_unverified_spend_request(&sreq[..SPEND_REQUEST_BYTES - 1]).is_none());
    assert!(parse_unverified_spend_request(&vec![0u8; SPEND_REQUEST_BYTES + 1]).is_none());
    assert_eq!(parse_unverified_spend_request(&sreq), Some((expected_nf, 0)));

    let (nf, d, verified) = verify_spend(vk, &sreq, &ctx_iss, &cd).unwrap();
    assert_eq!(nf, expected_nf);
    assert_eq!(d, 0);
    let sresp = issue_refund(&sk, verified, 15).unwrap();
    let refreshed = pend_spend.finalize_spend(pk, &ctx_iss, &sresp).unwrap();
    assert_eq!((refreshed.t, refreshed.x), (40, 15));
    assert_eq!(refreshed.balance(), Some(55));

    // Corrupted proof still parses header via parse_unverified_spend_request, but fails verify_spend.
    sreq[NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES] ^= 1;
    assert_eq!(parse_unverified_spend_request(&sreq), Some((expected_nf, 0)));
    assert!(verify_spend(vk, &sreq, &ctx_iss, &cd).is_none());
    assert!(verify_spend(vk, &sreq[..10], &ctx_iss, &cd).is_none());
}
