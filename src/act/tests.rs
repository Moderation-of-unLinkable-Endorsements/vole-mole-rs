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

use super::*;
use crate::kat::*;

fn pending_fields(t: &PendingToken) -> (Nullifier, Opening, Commitment) {
    (t.nf, t.r, t.c)
}

fn issue_witness(t: &PendingToken, ctx_iss: &Context) -> Vec<u8> {
    issue::encode_issue_witness(&t.nf, ctx_iss, t.t_init, &t.r)
}

fn pending_spend(p: &PendingSpend) -> (Nullifier, Credits, Opening) {
    (p.nf, p.t, p.r)
}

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

#[test]
fn act_kat() {
    let recs = records(include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/testdata/act_kat.txt")));
    let mut it = recs.iter();
    let mut cases = 0;
    while let Some(r) = it.next() {
        let seed = arr(get(r, "issue_seed"));
        let ctx_iss = arr(get(r, "ctx_iss"));
        let t_init: u64 = get(r, "t_init").parse().unwrap();
        let sk = SecretKey::new(&arr(get(r, "issuer_sk")));
        let pk = sk.public_key();

        let (pending, req) = issue::issue_request_with_seed(t_init, &ctx_iss, &seed).unwrap();
        let (nf, opening, c) = pending_fields(&pending);
        assert_eq!(nf.to_vec(), unhex(get(r, "nf")), "case {cases}: nf");
        assert_eq!(opening.to_vec(), unhex(get(r, "r")), "case {cases}: r");
        assert_eq!(c.to_vec(), unhex(get(r, "commitment")), "case {cases}: commitment");
        let w = issue_witness(&pending, &ctx_iss);
        assert_eq!(w, unhex(get(r, "issue_witness")), "case {cases}: issue_witness");
        check_request(
            &format!("case {cases}: issue_request"),
            &req,
            &unhex(get(r, "issue_request")),
            COMMITMENT_BYTES,
            Layout::new::<VoleithParams>(w.len()),
        );
        let resp = issue_response(&sk, &req, t_init, &ctx_iss).unwrap().expect("issue proof verifies");
        assert_eq!(resp.to_vec(), unhex(get(r, "issue_response")), "case {cases}: issue_response");
        let mut token = pending.finalize_issue(pk, &resp).unwrap();

        let n: usize = get(r, "spend_count").parse().unwrap();
        for j in 0..n {
            let s = it.next().unwrap();
            let d: u64 = get(s, "d").parse().unwrap();
            let refund: u64 = get(s, "refund").parse().unwrap();
            let prev = token.clone();
            let (pend, sreq) = token.spend_request_with_seed(pk, d, &ctx_iss, &arr(get(s, "spend_seed"))).unwrap();
            let (nf_next, t_next, r_next) = pending_spend(&pend);
            assert_eq!(nf_next.to_vec(), unhex(get(s, "nf_next")), "case {cases}.{j}: nf_next");
            assert_eq!(t_next, get(s, "t_next").parse::<u64>().unwrap());
            assert_eq!(r_next.to_vec(), unhex(get(s, "r_next")));
            let sw = spend_witness(&prev, &pend, d, &ctx_iss);
            assert_eq!(sw, unhex(get(s, "spend_witness")), "case {cases}.{j}: spend_witness");
            check_request(
                &format!("case {cases}.{j}: spend_request"),
                &sreq,
                &unhex(get(s, "spend_request")),
                NF_BYTES + CREDIT_BYTES + COMMITMENT_BYTES,
                Layout::new::<VoleithParams>(sw.len()),
            );
            let sr = spend_response(&sk, &sreq, &ctx_iss, refund).expect("spend proof verifies");
            assert_eq!(sr.nf, prev.nf);
            assert_eq!(sr.d, d);
            assert_eq!(sr.response, unhex(get(s, "spend_response")), "case {cases}.{j}: spend_response");
            token = pend.finalize_spend(pk, &sr.response).unwrap();
            assert_eq!(token.credit(), t_next);
            assert_eq!(token.refund(), refund);
        }
        cases += 1;
    }
    assert_eq!(cases, 3);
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

fn generate_kat() -> String {
    use crate::circuit::keccak800::{NUM_COMMITTED_STATES, SEGMENT_START};
    use crate::voleith::params::QS_DEGREE;
    use std::fmt::Write as _;

    let mut out = String::new();
    writeln!(out, "# VOLE-ACT v{VERSION} issuance and spend KATs.").unwrap();
    writeln!(out, "# QuickSilver degrees: issuance {QS_DEGREE}, spend {QS_DEGREE}.").unwrap();
    let states: String = SEGMENT_START[1..=NUM_COMMITTED_STATES].iter().map(|s| format!(" s{s}")).collect();
    writeln!(out, "# Committed states:{states}.").unwrap();
    writeln!(out, "# Witness bytes: issuance {}, spend {}.", issue::ISSUE_WITNESS_BYTES, spend::SPEND_WITNESS_BYTES)
        .unwrap();
    writeln!(out, "# Proof bytes: issuance {ISSUE_PROOF_BYTES}, spend {SPEND_PROOF_BYTES}.").unwrap();
    out.push_str(
        "# Fields are hex bytes, except t_init, spend_count, d, refund, and t_next (decimal).\n\
         # issuer_sk is a compact test-only UOV key. Each token is spent spend_count times; each\n\
         # spend after the first spends the change token of the previous one.\n",
    );

    for (i, kat) in kat_cases().iter().enumerate() {
        let sk = SecretKey::new(&kat.issuer_sk);
        let pk = sk.public_key();
        let (pending, request) = issue::issue_request_with_seed(kat.t_init, &kat.ctx_iss, &kat.issue_seed).unwrap();
        let response = issue_response(&sk, &request, kat.t_init, &kat.ctx_iss)
            .unwrap()
            .unwrap_or_else(|| panic!("issuance proof of case {i} verifies"));
        let (nf, r) = (pending.nf, pending.r);
        let mut token = pending.finalize_issue(pk, &response).expect("issuance finalizes");
        write!(
            out,
            "\nissue_seed {}\nctx_iss {}\nt_init {}\nissuer_sk {}\nnf {}\nr {}\ncommitment {}\nissue_witness {}\nissue_request {}\nissue_response {}\nspend_count {}\n",
            hex(&kat.issue_seed),
            hex(&kat.ctx_iss),
            kat.t_init,
            hex(&kat.issuer_sk),
            hex(&nf),
            hex(&r),
            hex(&commit(&nf, &kat.ctx_iss, kat.t_init, &r)),
            hex(&issue::encode_issue_witness(&nf, &kat.ctx_iss, kat.t_init, &r)),
            hex(&request),
            hex(&response),
            kat.spends.len(),
        )
        .unwrap();

        // Each spend must use a distinct seed, so that no nullifier repeats.
        let mut nullifiers = std::collections::HashSet::from([nf]);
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
            write!(
                out,
                "\nspend_seed {}\nd {}\nrefund {}\nnf_next {}\nt_next {t_next}\nr_next {}\nspend_witness {}\nspend_request {}\nspend_response {}\n",
                hex(&s.seed),
                s.d,
                s.refund,
                hex(&nf_next),
                hex(&r_next),
                hex(&witness),
                hex(&request),
                hex(&resp.response),
            )
            .unwrap();
        }
    }
    out
}

#[test]
fn act_kat_is_generated() {
    check_or_regenerate("act_kat.txt", &generate_kat());
}
