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

//! Benchmarks for IHAT, ACT, PoMFRIT blind signatures, and the VRF prototype.

use criterion::{BatchSize, BenchmarkId, Criterion, criterion_group, criterion_main};
use getrandom::{SysRng, rand_core::UnwrapErr};
use std::hint::black_box;
use std::time::Duration;
use vole_mole::{act, blind_sign, ihat, vrf};

fn filled<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add(i as u8))
}

fn distinct_verify_key(u: usize) -> ihat::VerifyKey {
    let mut b: [u8; 32] = filled(0x80);
    b[0] = u as u8;
    b[1] = (u >> 8) as u8;
    ihat::VerifyKey::new(ihat::IssueKey::new(&b).verify_key().as_bytes())
}

fn bench_ihat(c: &mut Criterion) {
    let ctx_iss: ihat::Context = filled(0x10);
    let ctx_red: ihat::Context = filled(0x20);
    let cd: ihat::ChallengeDigest = filled(0x70);
    let sk = ihat::IssueKey::new(&filled(0x60));
    let pk = sk.verify_key();
    let others: Vec<ihat::VerifyKey> = (0..63).map(distinct_verify_key).collect();
    let anchor_set = |n: usize| ihat::AnchorSet::new(others[..n - 1].iter().chain([pk])).unwrap();

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("ihat");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("issue_request", |b| b.iter(|| black_box(ihat::issue_request(&ctx_iss, &mut rng))));
    let (pending_endorsement, req) = ihat::issue_request(&ctx_iss, &mut rng);
    g.bench_function("issue_response", |b| {
        b.iter(|| black_box(ihat::issue_response(&sk, &req, &ctx_iss, &mut rng).unwrap()))
    });
    let resp = ihat::issue_response(&sk, &req, &ctx_iss, &mut rng).unwrap();
    g.bench_function("finalize_issue", |b| {
        b.iter(|| black_box(pending_endorsement.finalize_issue(pk, &resp).unwrap()))
    });
    let endorsement = pending_endorsement.finalize_issue(pk, &resp).unwrap();
    for n in [1, 8, 64] {
        let anchors = anchor_set(n);
        let config = ihat::RedeemConfig::new(&anchors, ctx_iss, ctx_red, 1).unwrap();
        g.bench_with_input(BenchmarkId::new("redeem_request", n), &n, |b, _| {
            b.iter(|| black_box(endorsement.redeem_request(&config, &cd, 0, &mut rng).unwrap()))
        });
        let rreq = endorsement.redeem_request(&config, &cd, 0, &mut rng).unwrap();
        g.bench_with_input(BenchmarkId::new("finalize_redeem", n), &n, |b, _| {
            b.iter(|| black_box(ihat::finalize_redeem(&config, &rreq, &cd).unwrap()))
        });
    }
    g.finish();
}

fn bench_act(c: &mut Criterion) {
    const T_INIT: u64 = 1000;
    const D: u64 = 1;
    let ctx_cred: act::Context = filled(0x10);
    let cd: act::ChallengeDigest = filled(0x70);
    let sk = act::IssueKey::new(&filled(0x60));
    let pk = sk.verify_key();

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("act");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("issue_request", |b| b.iter(|| black_box(act::issue_request(&ctx_cred, &mut rng))));
    let (pending_credential, req) = act::issue_request(&ctx_cred, &mut rng);
    g.bench_function("issue_response", |b| {
        b.iter(|| black_box(act::issue_response(&sk, &req, &ctx_cred, T_INIT, &mut rng).unwrap()))
    });
    let resp = act::issue_response(&sk, &req, &ctx_cred, T_INIT, &mut rng).unwrap();
    g.bench_function("finalize_issue", |b| b.iter(|| black_box(pending_credential.finalize_issue(pk, &resp).unwrap())));

    let credential = pending_credential.finalize_issue(pk, &resp).unwrap();
    g.bench_function("spend_request", |b| {
        b.iter(|| black_box(credential.spend_request(pk, D, &ctx_cred, &cd, &mut rng).unwrap()))
    });
    let (pending_spend, sreq) = credential.spend_request(pk, D, &ctx_cred, &cd, &mut rng).unwrap();
    g.bench_function("verify_spend", |b| b.iter(|| black_box(act::verify_spend(pk, &sreq, &ctx_cred, &cd).unwrap())));
    g.bench_function("issue_refund", |b| {
        b.iter_batched(
            || act::verify_spend(pk, &sreq, &ctx_cred, &cd).unwrap(),
            |pending_refund| black_box(pending_refund.issue_refund(&sk, 0, &mut rng).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let sresp = act::verify_spend(pk, &sreq, &ctx_cred, &cd).unwrap().issue_refund(&sk, 0, &mut rng).unwrap();
    let pending_spend_bytes = pending_spend.to_bytes();
    g.bench_function("finalize_spend", |b| {
        b.iter_batched(
            || act::PendingSpend::from_bytes(&pending_spend_bytes, &ctx_cred).unwrap(),
            |pending_spend| black_box(pending_spend.finalize_spend(pk, &sresp).unwrap()),
            BatchSize::SmallInput,
        )
    });
    g.finish();
}

fn bench_blind_sign(c: &mut Criterion) {
    let sk = blind_sign::IssueKey::new(&filled(0x60));
    let vk = sk.verify_key();
    let msg = [0x10; 32];
    let cd = [0x30; blind_sign::CHALLENGE_DIGEST_BYTES];

    let mut rng = UnwrapErr(SysRng);
    let mut g = c.benchmark_group("blind_sign");
    g.sample_size(30).measurement_time(Duration::from_secs(3));

    g.bench_function("issue_request", |b| b.iter(|| black_box(blind_sign::issue_request(vk, &msg, &mut rng))));
    let (pending, req) = blind_sign::issue_request(vk, &msg, &mut rng);
    g.bench_function("issue_response", |b| b.iter(|| black_box(blind_sign::issue_response(&sk, &req).unwrap())));
    let resp = blind_sign::issue_response(&sk, &req).unwrap();
    let pending_bytes = pending.to_bytes();
    g.bench_function("finalize_issue", |b| {
        b.iter_batched(
            || {
                let (p, req) = blind_sign::issue_request(vk, &msg, &mut rng);
                (p, blind_sign::issue_response(&sk, &req).unwrap())
            },
            |(p, resp)| black_box(p.finalize_issue(vk, &resp, &cd).unwrap()),
            BatchSize::SmallInput,
        )
    });
    g.bench_function("finalize_issue_from_bytes", |b| {
        b.iter_batched(
            || blind_sign::PendingBlindSignature::from_bytes(&pending_bytes).unwrap(),
            |p| black_box(p.finalize_issue(vk, &resp, &cd).unwrap()),
            BatchSize::SmallInput,
        )
    });
    let sig = pending.finalize_issue(vk, &resp, &cd).unwrap();
    g.bench_function("verify", |b| b.iter(|| black_box(blind_sign::verify(vk, &msg, &sig, &cd)).unwrap()));
    g.finish();
}

fn bench_vrf(c: &mut Criterion) {
    let sk = vrf::SecretKey::new(&filled(0x60));
    let pk = sk.public_key();
    let mut rng = UnwrapErr(SysRng);

    let mut g = c.benchmark_group("vrf");
    g.sample_size(30).measurement_time(Duration::from_secs(2));

    for n in [1, 4, 8, 16] {
        let inputs: Vec<Vec<u8>> = (0..n).map(|i| format!("key transparency label {i}").into_bytes()).collect();
        let input_refs: Vec<&[u8]> = inputs.iter().map(Vec::as_slice).collect();
        g.bench_with_input(BenchmarkId::new("evaluate_batch", n), &n, |b, _| {
            b.iter(|| black_box(vrf::evaluate_batch(&sk, &input_refs, &mut rng)))
        });
        let (outputs, proof) = vrf::evaluate_batch(&sk, &input_refs, &mut rng);
        g.bench_with_input(BenchmarkId::new("verify_batch", n), &n, |b, _| {
            b.iter(|| black_box(vrf::verify_batch(&pk, &input_refs, &outputs, &proof).unwrap()))
        });
    }
    g.finish();
}

criterion_group!(benches, bench_ihat, bench_act, bench_blind_sign, bench_vrf);
criterion_main!(benches);
