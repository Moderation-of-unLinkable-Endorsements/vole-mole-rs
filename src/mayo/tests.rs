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

use super::*;
use crate::kat::unhex;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

/// The first two vectors of MAYO-C's `KAT/PQCsignKAT_24_MAYO_2.rsp` (NIST Round 3, commit
/// eb67d6afa1fa58c1f1cd56de39782531831a60d4).
const KAT: &str = include_str!("../../testdata/mayo_2_kat.rsp");

const SALT_BYTES: usize = 24;
const SIG_BYTES: usize = PREIMAGE_BYTES + SALT_BYTES;

struct Kat {
    pk: Vec<u8>,
    sk: Vec<u8>,
    sm: Vec<u8>,
}

fn kats() -> Vec<Kat> {
    KAT.split("count = ")
        .skip(1)
        .map(|entry| {
            let field = |name: &str| {
                let prefix = format!("{name} = ");
                unhex(&entry.lines().find_map(|l| l.strip_prefix(&prefix)).unwrap().to_lowercase())
            };
            Kat { pk: field("pk"), sk: field("sk"), sm: field("sm") }
        })
        .collect()
}

/// The target and Lambda of a MAYO signature: t || seed = SHAKE256(SHAKE256(msg) || salt).
fn message_target(msg: &[u8], salt: &[u8]) -> (Target, Box<[MVec; N]>) {
    let mut digest = [0u8; 32];
    shake256(&[msg], &mut digest);
    let mut t = [0u8; TARGET_BYTES + LAMBDA_SEED_BYTES];
    shake256(&[&digest, salt], &mut t);
    (t[..TARGET_BYTES].try_into().unwrap(), expand_lambda(t[TARGET_BYTES..].try_into().unwrap()))
}

#[test]
fn mayo_kat_key_pair() {
    let kats = kats();
    assert_eq!(kats.len(), 2);
    for kat in kats {
        let (_, pk) = key_pair(kat.sk.as_slice().try_into().unwrap());
        assert_eq!(&pk.bytes()[..], kat.pk);
        let pk2 = PublicKey::new(pk.bytes());
        assert_eq!(pk2.p, pk.p);
        assert_eq!(pk2.lambda, pk.lambda);
        assert_eq!(pk2.digest, pk.digest);
    }
}

#[test]
fn mayo_kat_verify() {
    for kat in kats() {
        let pk = PublicKey::new(kat.pk.as_slice().try_into().unwrap());
        let (sig, msg) = kat.sm.split_at(SIG_BYTES);
        let (t, lambda) = message_target(msg, &sig[PREIMAGE_BYTES..]);
        let mut s = [0u8; K * N];
        decode(&sig[..PREIMAGE_BYTES], &mut s);
        assert_eq!(eval(&pk.p, &lambda[..], &s), t);
        s[17] ^= 1;
        assert_ne!(eval(&pk.p, &lambda[..], &s), t);
    }
}

#[test]
fn mayo_derive_preimage() {
    let (sk, pk) = key_pair(&[7; SECRET_KEY_BYTES]);
    for i in 0..16u8 {
        let target: Target = core::array::from_fn(|j| i.wrapping_mul(37) ^ j as u8);
        let s = sk.derive_preimage(&pk, &target).unwrap();
        assert_eq!(pk.eval(&s), target);
        assert_eq!(sk.derive_preimage(&pk, &target).unwrap(), s);
    }
}

#[test]
fn mayo_lambda_is_per_key() {
    let (_, pk1) = key_pair(&[1; SECRET_KEY_BYTES]);
    let (_, pk2) = key_pair(&[2; SECRET_KEY_BYTES]);
    assert_ne!(pk1.lambda, pk2.lambda);
    // The linear term makes the map inhomogeneous: P(0) = 0, but P(c s) != c^2 P(s) in general.
    assert_eq!(pk1.eval(&[0; PREIMAGE_BYTES]), [0; TARGET_BYTES]);
    let s: Preimage = core::array::from_fn(|i| (i * 13 + 5) as u8 & 0x11);
    let s2: Preimage = core::array::from_fn(|i| s[i] << 1);
    let (y, y2) = (pk1.eval(&s), pk1.eval(&s2));
    let mut sq = [0u8; TARGET_BYTES];
    for (j, b) in y.iter().enumerate() {
        sq[j] = gf16_mul(b & 15, 4) | (gf16_mul(b >> 4, 4) << 4);
    }
    assert_ne!(y2, sq);
}

#[test]
fn mayo_gf16() {
    for a in 1..16u8 {
        assert_eq!(gf16_mul(a, gf16_inv(a)), 1);
    }
    assert_eq!(gf16_inv(0), 0);
    let x: MVec = [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210, 0x1111_2222_3333_4444, 0xf0f0_0f0f_a5a5_5a5a];
    for a in 0..16u8 {
        let mut acc = [0u64; L];
        mvec_mul_add(&mut acc, &x, a);
        for e in 0..M {
            assert_eq!(mvec_nibble(&acc, e), gf16_mul(mvec_nibble(&x, e), a));
        }
    }
}

/// Timings: `cargo test --release mayo_bench -- --ignored --nocapture`
#[test]
#[ignore]
fn mayo_bench() {
    use std::hint::black_box;
    use std::time::Instant;
    let iters = 100;
    let t0 = Instant::now();
    let mut kp = None;
    for i in 0..iters {
        kp = Some(black_box(key_pair(black_box(&[i as u8; SECRET_KEY_BYTES]))));
    }
    let keygen_t = t0.elapsed() / iters;
    let (sk, pk) = kp.unwrap();
    let t0 = Instant::now();
    for _ in 0..iters {
        black_box(PublicKey::new(black_box(pk.bytes())));
    }
    let expand_t = t0.elapsed() / iters;
    let iters2 = 1000;
    let mut target = [0u8; TARGET_BYTES];
    let mut s = [0u8; PREIMAGE_BYTES];
    let t0 = Instant::now();
    for i in 0..iters2 {
        target[0] = i as u8;
        target[1] = (i >> 8) as u8;
        s = black_box(sk.derive_preimage(&pk, black_box(&target)).unwrap());
    }
    let derive_t = t0.elapsed() / iters2;
    let t0 = Instant::now();
    for i in 0..iters2 {
        s[0] = i as u8;
        black_box(pk.eval(black_box(&s)));
    }
    let eval_t = t0.elapsed() / iters2;
    println!("keygen (incl. expansion) {keygen_t:?}");
    println!("expand_pk                {expand_t:?}");
    println!("derive_preimage          {derive_t:?}");
    println!("eval                     {eval_t:?}");
}
