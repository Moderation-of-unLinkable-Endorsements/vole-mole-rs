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

//! Benchmarks mirroring tests/ihat/bench_ihat.cpp and tests/act/bench_act.cpp.

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use getrandom::{SysRng, rand_core::UnwrapErr};
use std::hint::black_box;
use std::time::Duration;
use vole_mole::{act, ihat};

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
    let pending_bytes = pending.to_bytes();
    g.bench_function("FinalizeIssue", |b| {
        b.iter_batched(
            || ihat::PendingToken::from_bytes(&pending_bytes).unwrap(),
            |p| black_box(p.finalize_issue(pk, &ctx_iss, &resp).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let token = pending.finalize_issue(pk, &ctx_iss, &resp).unwrap();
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
    const INITIAL_CREDITS: u64 = 1000;
    const D: u64 = 1;
    let ctx_iss: act::Context = filled(0x10);
    let cd: act::ChallengeDigest = filled(0x70);
    let sk = act::SecretKey::new(&filled(0x60));
    let pk = sk.public_key();
    let vk = sk.verifying_key();

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("act");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("IssueRequest", |b| b.iter(|| black_box(act::issue_request(&ctx_iss, &mut rng))));
    let (pending, req) = act::issue_request(&ctx_iss, &mut rng);
    g.bench_function("IssueResponse", |b| {
        b.iter(|| black_box(act::issue_response(&sk, &req, &ctx_iss, INITIAL_CREDITS).unwrap()))
    });
    let resp = act::issue_response(&sk, &req, &ctx_iss, INITIAL_CREDITS).unwrap();
    let pending_bytes = pending.to_bytes();
    g.bench_function("FinalizeIssue", |b| {
        b.iter_batched(
            || act::PendingToken::from_bytes(&pending_bytes).unwrap(),
            |p| black_box(p.finalize_issue(pk, &ctx_iss, &resp).unwrap()),
            BatchSize::SmallInput,
        )
    });

    let token = {
        let (p, r) = act::issue_request(&ctx_iss, &mut rng);
        p.finalize_issue(pk, &ctx_iss, &act::issue_response(&sk, &r, &ctx_iss, INITIAL_CREDITS).unwrap()).unwrap()
    };
    let token_bytes = token.to_bytes();
    g.bench_function("SpendRequest", |b| {
        b.iter_batched(
            || act::Token::from_bytes(&token_bytes).unwrap(),
            |t| black_box(t.spend_request(pk, &ctx_iss, &cd, D, &mut rng).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let (pend, sreq) = token.spend_request(pk, &ctx_iss, &cd, D, &mut rng).unwrap();
    g.bench_function("VerifySpend", |b| b.iter(|| black_box(act::verify_spend(vk, &sreq, &ctx_iss, &cd).unwrap())));
    let (_, _, verified) = act::verify_spend(vk, &sreq, &ctx_iss, &cd).unwrap();
    let verified_bytes = verified.to_bytes();
    g.bench_function("IssueRefund", |b| {
        b.iter_batched(
            || act::VerifiedSpend::from_trusted_bytes(&verified_bytes).unwrap(),
            |v| black_box(act::issue_refund(&sk, v, 0).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let sresp = act::issue_refund(&sk, verified, 0).unwrap();
    let pend_bytes = pend.to_bytes();
    g.bench_function("FinalizeSpend", |b| {
        b.iter_batched(
            || act::PendingSpend::from_bytes(&pend_bytes).unwrap(),
            |p| black_box(p.finalize_spend(pk, &ctx_iss, &sresp).unwrap()),
            BatchSize::SmallInput,
        )
    });
    g.finish();
}

criterion_group!(benches, bench_ihat, bench_act);
criterion_main!(benches);
