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

//! Known-answer tests.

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
    d: Credits,
    refund: Credits,
}

struct KatCase {
    issue_seed: Seed,
    ctx_iss: Context,
    t_init: Credits,
    issuer_sk: [u8; SECRET_KEY_BYTES],
    spends: Vec<KatSpend>,
}

fn kat_cases() -> Vec<KatCase> {
    let spend = |seed, d, refund| KatSpend { seed, d, refund };
    vec![
        // Spend nothing, then spend the only credit.
        KatCase {
            issue_seed: [0; SEED_BYTES],
            ctx_iss: [0; CTX_BYTES],
            t_init: 1,
            issuer_sk: filled(0x60),
            spends: vec![spend([0; SEED_BYTES], 0, 0), spend([0x01; SEED_BYTES], 1, 0)],
        },
        // Spend with a refund, then spend the whole balance, including the refund.
        KatCase {
            issue_seed: filled(0x50),
            ctx_iss: filled(0x10),
            t_init: 100,
            issuer_sk: filled(0x61),
            spends: vec![spend(filled(0x90), 30, 3), spend(filled(0xa0), 73, 5)],
        },
        // Maximum credit values: t + x overflows 64 bits in the second spend.
        KatCase {
            issue_seed: [0xff; SEED_BYTES],
            ctx_iss: [0xff; CTX_BYTES],
            t_init: Credits::MAX,
            issuer_sk: filled(0x62),
            spends: vec![
                spend([0xff; SEED_BYTES], 1, Credits::MAX),
                spend([0xfe; SEED_BYTES], Credits::MAX, Credits::MAX),
            ],
        },
    ]
}

fn generate_kat() -> Value {
    let mut cases = vec![];
    for (i, kat) in kat_cases().iter().enumerate() {
        let sk = SecretKey::new(&kat.issuer_sk);
        let pk = sk.public_key();
        let (pending, request) = issue::issue_request_with_seed(kat.t_init, &kat.ctx_iss, &kat.issue_seed).unwrap();
        let response = issue_response(&sk, &request, kat.t_init, &kat.ctx_iss)
            .unwrap()
            .unwrap_or_else(|| panic!("issuance proof of case {i} verifies"));
        let (nf, r) = (pending.nf, pending.r);
        let mut token = pending.finalize_issue(pk, &response).expect("issuance finalizes");

        // Each spend must use a distinct seed, so that no nullifier repeats.
        let mut nullifiers = std::collections::HashSet::from([nf]);
        let mut spends = vec![];
        for s in &kat.spends {
            let prev = token.clone();
            let (pend, request) = token.spend_request_with_seed(pk, s.d, &kat.ctx_iss, &s.seed).unwrap();
            assert!(nullifiers.insert(pend.nf), "repeated nullifier in case {i}");
            let witness = spend_witness(&prev, &pend, s.d, &kat.ctx_iss);
            let resp = spend_response(&sk, &request, &kat.ctx_iss, s.refund)
                .unwrap_or_else(|| panic!("spend proof of case {i} verifies"));
            assert!(resp.nf == prev.nf && resp.d == s.d);
            let (nf_next, t_next, r_next) = (pend.nf, pend.t, pend.r);
            token = pend.finalize_spend(pk, &resp.response).expect("spend finalizes");
            assert!(token.credit() == t_next && token.refund() == s.refund);
            spends.push(json!({
                "spend_seed": hex(&s.seed),
                "d": s.d,
                "refund": s.refund,
                "nf_next": hex(&nf_next),
                "t_next": t_next,
                "r_next": hex(&r_next),
                "spend_witness": hex(&witness),
                "spend_request": hex(&request),
                "spend_response": hex(&resp.response),
            }));
        }

        cases.push(json!({
            "issue_seed": hex(&kat.issue_seed),
            "ctx_iss": hex(&kat.ctx_iss),
            "t_init": kat.t_init,
            "issuer_sk": hex(&kat.issuer_sk),
            "nf": hex(&nf),
            "r": hex(&r),
            "commitment": hex(&commit(&nf, &kat.ctx_iss, kat.t_init, &r)),
            "issue_witness": hex(&issue::encode_issue_witness(&nf, &kat.ctx_iss, kat.t_init, &r)),
            "issue_request": hex(&request),
            "issue_response": hex(&response),
            "spends": spends,
        }));
    }

    json!({
        "description": "VOLE-ACT issuance and spend known-answer tests, generated by src/act/tests.rs. Byte \
            strings are hex encoded, and credit amounts (t_init, d, refund, t_next) are numbers. issuer_sk is \
            the Issuer's compact secret key. The token is spent once for each entry of spends, and each spend \
            after the first spends the change token of the previous one.",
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
        "issue_request" => Some((COMMITMENT_BYTES, Layout::new::<VoleithParams>(issue::ISSUE_WITNESS_BYTES))),
        "spend_request" => {
            Some((NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES, Layout::new::<VoleithParams>(spend::SPEND_WITNESS_BYTES)))
        }
        _ => None,
    });
}

fn issue_token(sk: &SecretKey, t_init: Credits, ctx_iss: &Context, seed_byte: u8) -> Token {
    let (pending, req) = issue::issue_request_with_seed(t_init, ctx_iss, &[seed_byte; SEED_BYTES]).unwrap();
    let resp = issue_response(sk, &req, t_init, ctx_iss).unwrap().expect("valid issue request");
    pending.finalize_issue(sk.public_key(), &resp).expect("valid issue response")
}

#[test]
fn zero_initial_credit() {
    let sk = SecretKey::new(&[1u8; SECRET_KEY_BYTES]);
    let ctx: Context = *b"act-ctx-zero-000";
    assert_eq!(issue::issue_request_with_seed(0, &ctx, &[2u8; SEED_BYTES]).err(), Some(Error::ZeroInitialCredit));
    let (_, valid_req) = issue::issue_request_with_seed(10, &ctx, &[2u8; SEED_BYTES]).unwrap();
    assert_eq!(issue_response(&sk, &valid_req, 0, &ctx), Err(Error::ZeroInitialCredit));
    assert_eq!(issue_response(&sk, &[], 0, &ctx), Err(Error::ZeroInitialCredit));
}

#[test]
fn issue_negative_cases() {
    let sk = SecretKey::new(&[10u8; SECRET_KEY_BYTES]);
    let other_sk = SecretKey::new(&[11u8; SECRET_KEY_BYTES]);
    let ctx: Context = *b"act-ctx-iss-0001";
    let wrong_ctx: Context = *b"act-ctx-iss-0002";
    let t_init = 100;

    let (pending, req) = issue::issue_request_with_seed(t_init, &ctx, &[12u8; SEED_BYTES]).unwrap();
    assert_eq!(req.len(), ISSUE_REQUEST_BYTES);

    // Malformed request lengths.
    assert_eq!(issue_response(&sk, &[], t_init, &ctx), Ok(None));
    assert_eq!(issue_response(&sk, &req[..ISSUE_REQUEST_BYTES - 1], t_init, &ctx), Ok(None));
    let mut too_long = req.clone();
    too_long.push(0);
    assert_eq!(issue_response(&sk, &too_long, t_init, &ctx), Ok(None));

    // Wrong issuance context or initial credit.
    assert_eq!(issue_response(&sk, &req, t_init, &wrong_ctx), Ok(None));
    assert_eq!(issue_response(&sk, &req, t_init + 1, &ctx), Ok(None));
    assert_eq!(issue_response(&sk, &req, t_init - 1, &ctx), Ok(None));

    // Commitment and proof byte tampering.
    for pos in [0, COMMITMENT_BYTES - 1, COMMITMENT_BYTES, COMMITMENT_BYTES + ISSUE_PROOF_BYTES / 2, req.len() - 1] {
        let mut tampered = req.clone();
        tampered[pos] ^= 1;
        assert_eq!(issue_response(&sk, &tampered, t_init, &ctx), Ok(None), "tampered issue byte {pos}");
    }

    // Wrong issuer key or tampered response during finalize_issue.
    let resp = issue_response(&sk, &req, t_init, &ctx).unwrap().unwrap();
    assert!(pending.clone().finalize_issue(other_sk.public_key(), &resp).is_none());
    for pos in [0, ISSUE_RESPONSE_BYTES - 1] {
        let mut bad_resp = resp;
        bad_resp[pos] ^= 1;
        assert!(pending.clone().finalize_issue(sk.public_key(), &bad_resp).is_none());
    }
    assert!(pending.finalize_issue(sk.public_key(), &resp).is_some());
}

#[test]
fn spend_negative_cases() {
    let sk = SecretKey::new(&[20u8; SECRET_KEY_BYTES]);
    let other_sk = SecretKey::new(&[21u8; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let ctx: Context = *b"act-ctx-spd-0001";
    let wrong_ctx: Context = *b"act-ctx-spd-0002";

    let token = issue_token(&sk, 10, &ctx, 22);

    // Wrong issuer key or issuance context.
    assert_eq!(
        token.clone().spend_request_with_seed(other_sk.public_key(), 1, &ctx, &[23u8; SEED_BYTES]).err(),
        Some(Error::WrongIssuer),
    );
    assert_eq!(
        token.clone().spend_request_with_seed(pk, 1, &wrong_ctx, &[23u8; SEED_BYTES]).err(),
        Some(Error::WrongIssuer),
    );

    // Insufficient balance (x == 0).
    assert_eq!(
        token.clone().spend_request_with_seed(pk, 11, &ctx, &[23u8; SEED_BYTES]).err(),
        Some(Error::InsufficientBalance),
    );

    // Valid spend producing a token with refund x = 5 (credit = 6, refund = 5, total = 11).
    let (pend, sreq) = token.spend_request_with_seed(pk, 4, &ctx, &[24u8; SEED_BYTES]).unwrap();
    assert_eq!(sreq.len(), SPEND_REQUEST_BYTES);

    // Malformed spend request lengths.
    assert!(spend_response(&sk, &[], &ctx, 5).is_none());
    assert!(spend_response(&sk, &sreq[..SPEND_REQUEST_BYTES - 1], &ctx, 5).is_none());
    let mut too_long = sreq.clone();
    too_long.push(0);
    assert!(spend_response(&sk, &too_long, &ctx, 5).is_none());

    // Wrong issuance context or wrong issuer secret key.
    assert!(spend_response(&sk, &sreq, &wrong_ctx, 5).is_none());
    assert!(spend_response(&other_sk, &sreq, &ctx, 5).is_none());

    // Spend request byte tampering across nf, d, c_next, and proof.
    let proof_off = NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES;
    for pos in
        [0, NF_BYTES, NF_BYTES + CREDIT_BYTES, proof_off, proof_off + SPEND_PROOF_BYTES / 2, SPEND_REQUEST_BYTES - 1]
    {
        let mut tampered = sreq.clone();
        tampered[pos] ^= 1;
        assert!(spend_response(&sk, &tampered, &ctx, 5).is_none(), "tampered spend byte {pos}");
    }

    let sr = spend_response(&sk, &sreq, &ctx, 5).expect("valid spend");
    assert_eq!(sr.response.len(), SPEND_RESPONSE_BYTES);

    // Malformed or tampered spend responses and wrong issuer pk.
    assert!(pend.clone().finalize_spend(other_sk.public_key(), &sr.response).is_none());
    assert!(pend.clone().finalize_spend(pk, &[]).is_none());
    assert!(pend.clone().finalize_spend(pk, &sr.response[..SPEND_RESPONSE_BYTES - 1]).is_none());
    let mut long_resp = sr.response.clone();
    long_resp.push(0);
    assert!(pend.clone().finalize_spend(pk, &long_resp).is_none());
    for pos in [0, CREDIT_BYTES, SPEND_RESPONSE_BYTES - 1] {
        let mut bad_resp = sr.response.clone();
        bad_resp[pos] ^= 1;
        assert!(pend.clone().finalize_spend(pk, &bad_resp).is_none(), "tampered spend response byte {pos}");
    }

    // Insufficient balance with non-zero refund (6 + 5 = 11 < 12).
    let next_token = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((next_token.credit(), next_token.refund()), (6, 5));
    assert_eq!(
        next_token.spend_request_with_seed(pk, 12, &ctx, &[25u8; SEED_BYTES]).err(),
        Some(Error::InsufficientBalance),
    );
}

#[test]
fn spend_u64_max_boundaries() {
    let sk = SecretKey::new(&[30u8; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let ctx: Context = *b"act-ctx-max-0001";

    // Start with t = u64::MAX, x = 0.
    let tok_max = issue_token(&sk, u64::MAX, &ctx, 31);

    // Obtain a token with t = u64::MAX, x = u64::MAX via a 0-credit spend with refund = u64::MAX.
    let (pend, sreq) = tok_max.clone().spend_request_with_seed(pk, 0, &ctx, &[32u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, u64::MAX).expect("valid 0-spend");
    let tok_max_max = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((tok_max_max.credit(), tok_max_max.refund()), (u64::MAX, u64::MAX));

    // t = u64::MAX, x = u64::MAX: d < u64::MAX overflows change.
    assert_eq!(
        tok_max_max.clone().spend_request_with_seed(pk, 0, &ctx, &[33u8; SEED_BYTES]).err(),
        Some(Error::ChangeOverflow),
    );
    assert_eq!(
        tok_max_max.clone().spend_request_with_seed(pk, u64::MAX - 1, &ctx, &[33u8; SEED_BYTES]).err(),
        Some(Error::ChangeOverflow),
    );
    // t = u64::MAX, x = u64::MAX, d = u64::MAX -> t_next = u64::MAX (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_max.spend_request_with_seed(pk, u64::MAX, &ctx, &[34u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 0).expect("max+max-max verifies");
    assert_eq!(sr.d, u64::MAX);
    let after = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((after.credit(), after.refund()), (u64::MAX, 0));

    // Obtain a token with t = u64::MAX, x = 1.
    let (pend, sreq) = tok_max.clone().spend_request_with_seed(pk, 0, &ctx, &[35u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 1).expect("valid 0-spend with refund 1");
    let tok_max_1 = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((tok_max_1.credit(), tok_max_1.refund()), (u64::MAX, 1));

    // t = u64::MAX, x = 1, d = 0 -> ChangeOverflow (carry = 1, borrow = 0).
    assert_eq!(
        tok_max_1.clone().spend_request_with_seed(pk, 0, &ctx, &[36u8; SEED_BYTES]).err(),
        Some(Error::ChangeOverflow),
    );
    // t = u64::MAX, x = 1, d = 1 -> t_next = u64::MAX (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_1.clone().spend_request_with_seed(pk, 1, &ctx, &[37u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 0).expect("max+1-1 verifies");
    assert_eq!(sr.d, 1);
    let after = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((after.credit(), after.refund()), (u64::MAX, 0));

    // t = u64::MAX, x = 1, d = 2 -> t_next = u64::MAX - 1 (carry = 1, borrow = 1).
    let (pend, sreq) = tok_max_1.spend_request_with_seed(pk, 2, &ctx, &[38u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 0).expect("max+1-2 verifies");
    assert_eq!(sr.d, 2);
    let after = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((after.credit(), after.refund()), (u64::MAX - 1, 0));

    // Spend entire balance down to 0, then verify 0-balance token rejects d = 1 and accepts d = 0.
    let (pend, sreq) = tok_max.spend_request_with_seed(pk, u64::MAX, &ctx, &[39u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 0).expect("max-max verifies");
    let tok_zero = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((tok_zero.credit(), tok_zero.refund()), (0, 0));
    assert_eq!(
        tok_zero.clone().spend_request_with_seed(pk, 1, &ctx, &[40u8; SEED_BYTES]).err(),
        Some(Error::InsufficientBalance),
    );
    let (pend, sreq) = tok_zero.spend_request_with_seed(pk, 0, &ctx, &[41u8; SEED_BYTES]).unwrap();
    let sr = spend_response(&sk, &sreq, &ctx, 0).expect("0-0 verifies");
    let tok_zero_next = pend.finalize_spend(pk, &sr.response).unwrap();
    assert_eq!((tok_zero_next.credit(), tok_zero_next.refund()), (0, 0));
}
