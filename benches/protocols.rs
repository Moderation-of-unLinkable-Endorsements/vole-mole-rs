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

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use getrandom::{SysRng, rand_core::UnwrapErr};
use std::hint::black_box;
use std::time::Duration;
use vole_mole::{act, blind_sign, ihat};

fn filled<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add(i as u8))
}

fn distinct_public_key(u: usize) -> ihat::PublicKey {
    let mut b: [u8; 32] = filled(0x80);
    b[0] = u as u8;
    b[1] = (u >> 8) as u8;
    ihat::PublicKey::new(ihat::SecretKey::new(&b).public_key().as_bytes())
}

fn bench_ihat(c: &mut Criterion) {
    let ctx_iss: ihat::Context = filled(0x10);
    let ctx_red: ihat::Context = filled(0x20);
    let cd: ihat::ChallengeDigest = filled(0x70);
    let sk = ihat::SecretKey::new(&filled(0x60));
    let pk = sk.public_key();
    let others: Vec<ihat::PublicKey> = (0..63).map(distinct_public_key).collect();
    let anchor_set = |n: usize| ihat::AnchorSet::new(others[..n - 1].iter().chain([pk])).unwrap();

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("ihat");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("IssueRequest", |b| b.iter(|| black_box(ihat::issue_request(&ctx_iss, &mut rng))));
    let (pending, req) = ihat::issue_request(&ctx_iss, &mut rng);
    g.bench_function("IssueResponse", |b| b.iter(|| black_box(ihat::issue_response(&sk, &req, &ctx_iss).unwrap())));
    let resp = ihat::issue_response(&sk, &req, &ctx_iss).unwrap();
    g.bench_function("FinalizeIssue", |b| b.iter(|| black_box(pending.finalize_issue(pk, &resp).unwrap())));
    let token = pending.finalize_issue(pk, &resp).unwrap();
    for n in [1, 8, 64] {
        let anchors = anchor_set(n);
        let config = ihat::RedeemConfig::new(&anchors, ctx_iss, ctx_red, 1).unwrap();
        g.bench_with_input(BenchmarkId::new("RedeemRequest", n), &n, |b, _| {
            b.iter(|| black_box(token.redeem_request(&config, &cd, 0, &mut rng).unwrap()))
        });
        let rreq = token.redeem_request(&config, &cd, 0, &mut rng).unwrap();
        g.bench_with_input(BenchmarkId::new("FinalizeRedeem", n), &n, |b, _| {
            b.iter(|| black_box(ihat::finalize_redeem(&config, &rreq, &cd).unwrap()))
        });
    }
    g.finish();
}

fn bench_act(c: &mut Criterion) {
    const T_INIT: u64 = 1000;
    const D: u64 = 1;
    let ctx_iss: act::Context = filled(0x10);
    let sk = act::SecretKey::new(&filled(0x60));
    let pk = sk.public_key();

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("act");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("IssueRequest", |b| b.iter(|| black_box(act::issue_request(T_INIT, &ctx_iss, &mut rng).unwrap())));
    let (pending, req) = act::issue_request(T_INIT, &ctx_iss, &mut rng).unwrap();
    g.bench_function("IssueResponse", |b| {
        b.iter(|| black_box(act::issue_response(&sk, &req, T_INIT, &ctx_iss).unwrap()))
    });
    let resp = act::issue_response(&sk, &req, T_INIT, &ctx_iss).unwrap();
    g.bench_function("FinalizeIssue", |b| b.iter(|| black_box(pending.finalize_issue(pk, &resp).unwrap())));

    let token = pending.finalize_issue(pk, &resp).unwrap();
    g.bench_function("SpendRequest", |b| b.iter(|| black_box(token.spend_request(pk, D, &ctx_iss, &mut rng).unwrap())));
    let (pend, sreq) = token.spend_request(pk, D, &ctx_iss, &mut rng).unwrap();
    g.bench_function("SpendResponse", |b| b.iter(|| black_box(act::spend_response(&sk, &sreq, &ctx_iss, 0).unwrap())));
    let sresp = act::spend_response(&sk, &sreq, &ctx_iss, 0).unwrap().response;
    g.bench_function("FinalizeSpend", |b| b.iter(|| black_box(pend.finalize_spend(pk, &sresp).unwrap())));
    g.finish();
}

fn bench_blind_sign(c: &mut Criterion) {
    let sk = blind_sign::SecretKey::new(&filled(0x60));
    let pk = sk.public_key();
    let msg = [0x10; 32];
    let cd = [0x30; blind_sign::CHALLENGE_DIGEST_BYTES];

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("blind_sign");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("IssueRequest", |b| b.iter(|| black_box(blind_sign::issue_request(pk, &msg, &mut rng))));
    let (pending, req) = blind_sign::issue_request(pk, &msg, &mut rng);
    g.bench_function("IssueResponse", |b| b.iter(|| black_box(blind_sign::issue_response(&sk, &req).unwrap())));
    let resp = blind_sign::issue_response(&sk, &req).unwrap();
    let pending_bytes = pending.to_bytes();
    g.bench_function("FinalizeIssue", |b| {
        b.iter_batched(
            || {
                let (p, req) = blind_sign::issue_request(pk, &msg, &mut rng);
                (p, blind_sign::issue_response(&sk, &req).unwrap())
            },
            |(p, resp)| black_box(p.finalize_issue(pk, &resp, &cd).unwrap()),
            BatchSize::SmallInput,
        )
    });
    g.bench_function("FinalizeIssueFromBytes", |b| {
        b.iter_batched(
            || blind_sign::PendingBlindSignature::from_bytes(&pending_bytes).unwrap(),
            |p| black_box(p.finalize_issue(pk, &resp, &cd).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let sig = pending.finalize_issue(pk, &resp, &cd).unwrap();
    g.bench_function("Verify", |b| b.iter(|| black_box(blind_sign::verify(pk, &msg, &sig, &cd)).unwrap()));
    g.finish();
}

criterion_group!(benches, bench_ihat, bench_act, bench_blind_sign);
criterion_main!(benches);
