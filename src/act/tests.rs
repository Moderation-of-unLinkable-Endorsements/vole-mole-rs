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
        "issue_request" => Some((COMMITMENT_BYTES, Layout::new::<VoleithParams>(issue::ISSUE_WITNESS_BYTES, true))),
        "spend_request" => Some((
            NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES,
            Layout::new::<VoleithParams>(spend::SPEND_WITNESS_BYTES, true),
        )),
        _ => None,
    });
}
