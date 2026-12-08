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

fn pending_fields(t: &PendingToken) -> (NfKey, Opening, Commitment) {
    (t.nf_key, t.r, t.t)
}

fn issue_witness(t: &PendingToken, ctx_iss: &Context) -> Vec<u8> {
    issue::encode_issue_witness(&t.nf_key, ctx_iss, &t.r)
}

fn redeem_witness(t: &Token, ctx_iss: &Context, ctx_red: &Context, i: usize) -> Vec<u8> {
    redeem::encode_redeem_witness(&t.nf_key, ctx_iss, ctx_red, &t.r, &t.s, i)
}

fn derive_nf(t: &Token, ctx_red: &Context) -> Nullifier {
    derive(&t.nf_key, ctx_red)
}

fn keys(r: &Record) -> Vec<SecretKey> {
    all(r, "anchor_sk").iter().map(|h| SecretKey::new(&arr(h))).collect()
}

#[test]
fn ihat_kat() {
    let recs = records(include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/testdata/ihat_kat.txt")));
    assert_eq!(recs.len(), 3);
    for (case, r) in recs.iter().enumerate() {
        let seed = arr(get(r, "issue_seed"));
        let ctx_iss = arr(get(r, "ctx_iss"));
        let issuer: usize = get(r, "issuer").parse().unwrap();
        let sks = keys(r);
        let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();

        let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &seed);
        let (nf_key, opening, t) = pending_fields(&pending);
        assert_eq!(nf_key.to_vec(), unhex(get(r, "nf_key")), "case {case}: nf_key");
        assert_eq!(opening.to_vec(), unhex(get(r, "r")), "case {case}: r");
        assert_eq!(t.to_vec(), unhex(get(r, "commitment")), "case {case}: commitment");
        let w = issue_witness(&pending, &ctx_iss);
        assert_eq!(w, unhex(get(r, "issue_witness")), "case {case}: issue_witness");
        check_request(
            &format!("case {case}: issue_request"),
            &req,
            &unhex(get(r, "issue_request")),
            M,
            Layout::new::<VoleithParams>(w.len()),
        );

        let resp = issue_response(&sks[issuer], &req, &ctx_iss).expect("issue proof verifies");
        assert_eq!(resp.to_vec(), unhex(get(r, "issue_response")), "case {case}: issue_response");
        let token = pending.finalize_issue(sks[issuer].public_key(), &resp).unwrap();

        let n: usize = get(r, "redemption_count").parse().unwrap();
        let seeds = all(r, "redeem_seed");
        let ctxs = all(r, "ctx_red");
        let cds = all(r, "challenge_digest");
        let nfs = all(r, "nf");
        let wits = all(r, "redeem_witness");
        let reqs = all(r, "redeem_request");
        assert_eq!(reqs.len(), n);
        for j in 0..n {
            let ctx_red = arr(ctxs[j]);
            let cd = arr(cds[j]);
            assert_eq!(derive_nf(&token, &ctx_red).to_vec(), unhex(nfs[j]));
            let rw = redeem_witness(&token, &ctx_iss, &ctx_red, issuer);
            assert_eq!(rw, unhex(wits[j]), "case {case}.{j}: redeem_witness");
            let rreq = token.redeem_request_with_seed(&anchors, &ctx_iss, &ctx_red, &cd, &arr(seeds[j])).unwrap();
            check_request(
                &format!("case {case}.{j}: redeem_request"),
                &rreq,
                &unhex(reqs[j]),
                NF_BYTES,
                Layout::new::<VoleithParams>(rw.len()),
            );
            let got = finalize_redeem(&anchors, &rreq, &ctx_iss, &ctx_red, &cd).expect("verifies");
            assert_eq!(got.to_vec(), unhex(nfs[j]));
        }
    }
}

/// Each token is redeemed for this many redemption contexts.
const REDEMPTION_COUNT: usize = 2;

fn generate_kat() -> String {
    use crate::circuit::keccak800::{NUM_COMMITTED_STATES, SEGMENT_START};
    use crate::voleith::params::QS_DEGREE;
    use std::fmt::Write as _;

    let mut out = String::new();
    writeln!(out, "# VOLE-IHAT v{VERSION} issuance and redemption KATs for unbound tokens.").unwrap();
    writeln!(out, "# QuickSilver degrees: issuance {QS_DEGREE}, redemption {QS_DEGREE}.").unwrap();
    let states: String = SEGMENT_START[1..=NUM_COMMITTED_STATES].iter().map(|s| format!(" s{s}")).collect();
    writeln!(out, "# Committed states:{states}.").unwrap();
    writeln!(
        out,
        "# Witness bytes: issuance {}, redemption {}.",
        issue::ISSUE_WITNESS_BYTES,
        redeem::REDEEM_WITNESS_BYTES
    )
    .unwrap();
    writeln!(out, "# Proof bytes: issuance {ISSUE_PROOF_BYTES}, redemption {REDEEM_PROOF_BYTES}.").unwrap();
    out.push_str(
        "# Fields are hex bytes, except anchor_count, issuer (zero-based), and redemption_count, which are decimal.\n\
         # anchor_sk repeats once per Anchor, in Anchor Set order; compact test-only UOV keys.\n\
         # Each token is redeemed redemption_count times, each with redeem_seed through redeem_request.\n",
    );

    for i in 0..3 {
        let (mut seed, mut redeem_seed): (Seed, Seed) = ([0; SEED_BYTES], [0; SEED_BYTES]);
        let (mut ctx_iss, mut ctx_red): (Context, Context) = ([0; CTX_BYTES], [0; CTX_BYTES]);
        let mut challenge_digest: ChallengeDigest = [0; CHALLENGE_DIGEST_BYTES];
        if i == 1 {
            seed = filled(0x50);
            redeem_seed = filled(0x90);
            ctx_iss = filled(0x10);
            ctx_red = filled(0x20);
            challenge_digest = filled(0x70);
        } else if i == 2 {
            seed = [0xff; SEED_BYTES];
            redeem_seed = [0xff; SEED_BYTES];
            ctx_iss = [0xff; CTX_BYTES];
            ctx_red = [0xff; CTX_BYTES];
            challenge_digest = [0xff; CHALLENGE_DIGEST_BYTES];
        }
        let anchor_count = [1, 3, MAX_ANCHORS][i];
        let issuer = [0, 1, MAX_ANCHORS - 1][i];
        let key_bytes: Vec<[u8; SECRET_KEY_BYTES]> =
            (0..anchor_count).map(|u| filled(if u == issuer { 0x60 } else { 0x61 + u as u8 })).collect();
        let sks: Vec<SecretKey> = key_bytes.iter().map(SecretKey::new).collect();
        let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();

        let (pending, request) = issue::issue_request_with_seed(&ctx_iss, &seed);
        let response = issue_response(&sks[issuer], &request, &ctx_iss).expect("issue proof verifies");
        let (nf_key, r) = (pending.nf_key, pending.r);
        let token = pending.finalize_issue(sks[issuer].public_key(), &response).expect("issuance finalizes");
        assert!(token.nf_key == nf_key && token.r == r && token.s == response);

        write!(
            out,
            "\nissue_seed {}\nctx_iss {}\nanchor_count {anchor_count}\nissuer {issuer}",
            hex(&seed),
            hex(&ctx_iss)
        )
        .unwrap();
        for sk in &key_bytes {
            write!(out, "\nanchor_sk {}", hex(sk)).unwrap();
        }
        write!(
            out,
            "\nnf_key {}\nr {}\ncommitment {}\nissue_witness {}\nissue_request {}\nissue_response {}\nredemption_count {REDEMPTION_COUNT}",
            hex(&nf_key),
            hex(&r),
            hex(&commit(&nf_key, &ctx_iss, &r)),
            hex(&issue::encode_issue_witness(&nf_key, &ctx_iss, &r)),
            hex(&request),
            hex(&response),
        )
        .unwrap();

        for j in 0..REDEMPTION_COUNT {
            // Redeem the same token for another redemption context.
            if j > 0 {
                ctx_red[0] ^= 0x80;
                redeem_seed[0] ^= 0x01;
            }
            let nf = derive(&nf_key, &ctx_red);
            let redeem_witness = redeem::encode_redeem_witness(&nf_key, &ctx_iss, &ctx_red, &r, &response, issuer);
            let redeem_request =
                token.redeem_request_with_seed(&anchors, &ctx_iss, &ctx_red, &challenge_digest, &redeem_seed).unwrap();
            let redeemed_nf = finalize_redeem(&anchors, &redeem_request, &ctx_iss, &ctx_red, &challenge_digest);
            assert_eq!(redeemed_nf, Some(nf), "redemption {j} of case {i} verifies");
            write!(
                out,
                "\nredeem_seed {}\nctx_red {}\nchallenge_digest {}\nnf {}\nredeem_witness {}\nredeem_request {}",
                hex(&redeem_seed),
                hex(&ctx_red),
                hex(&challenge_digest),
                hex(&nf),
                hex(&redeem_witness),
                hex(&redeem_request),
            )
            .unwrap();
        }
        out.push('\n');
    }
    out
}

#[test]
fn ihat_kat_is_generated() {
    check_or_regenerate("ihat_kat.txt", &generate_kat());
}
