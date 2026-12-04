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
