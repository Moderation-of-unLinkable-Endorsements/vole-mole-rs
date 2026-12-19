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
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn hash_hex(b: &[u8]) -> String {
    let mut h = [0u8; 32];
    shake256(&[b], &mut h);
    hex(&h)
}

struct Kat {
    seed: [u8; 32],
    cpk: &'static str,
    sk: &'static str,
    epk: &'static str,
    preimages: [&'static str; 2],
    eval_x: &'static str,
}

fn kats() -> [Kat; 2] {
    let mut seed0 = [0u8; 32];
    for (i, b) in seed0.iter_mut().enumerate() {
        *b = i as u8;
    }
    [
        Kat {
            seed: seed0,
            cpk: "653c9d53d5c0f3f96d8fa74bbd9eeb036230d9dbb8831011989e1b0d20c72bb2",
            sk: "8b25118fbbcc4bde0c2a7e71770aa6aa26808f59cf2b674f82a678c8a64dff0c",
            epk: "6018df56bd1453d3457e39f2959915e19334bf6a38e8aa103b8f2557d212d90b",
            preimages: [
                "72fab48f750b2115a858f6eb459050f40f7d00695c79bca361e7832e3e5749fc9fdcecfb8f252565e28c8892b7d127b52ef43f735b8f328ef934cdbe4b134ea1adb41fb8426cd45685bd9df073062206a166e350c7137019741ac7c6eaa4dab78092edce4aed56752c1bbbcce865a437de7c22152b4031",
                "1d7c62652937cbc7e7d7eb46ff47e48e7f4eb8ec8174130fa15a1d30d50c78be594fc0c8e592dfcdd83df385ed266ea3e1a0b9469df34ad92359f62062b8e9a6c6792915654961c6c3c6a279f81b55a2ab96c1c99728262f0bbe5b9ddd70ff3f5431257c3de8bf8a6910cce404ce81c4c8bb531530d794",
            ],
            eval_x: "ae8f8eea4504ef9378f436b421f9f4a526cd19d7d9f6ee2688fc7c89ee8fc44e2f3ec83331e06e18fa7bfc89db",
        },
        Kat {
            seed: [0xab; 32],
            cpk: "6596449ed938c173b616fbc09da600d9093421318495020defa3f0b951e11944",
            sk: "b65756a23df65c289ba80b2c36d742de8736755fe94091ec45b8dee1e5c579f5",
            epk: "2b803724a880a51501b3122076788bdc1afe5d32034bcb19380db00efd586238",
            preimages: [
                "1c622b275447a9e7e12aa5df1dbcbb0d7711a5a04e4f18bb105a9eac5952bb4f02f1f127b9f1868b6288447e00a944af1de9d30c0c359e64d9bde5a042378745f23d2c8cb6abd98c251cbd557a46091ee6e757a5e1b848b5ea461b6c42a57b82abc1b841b1fdf5c59d70a02b751498201d8441df017aa4",
                "0205aa4305cff6ef65a45132e0ce02a21f3a7976b50bbc96d33a377a664dcf46262e7d7e50f04deeb421f52f8592ab22082436a4ee4621ca9a70c556af11938a145f21d9841d766fd26875ee7b64533c2d9f0a2b8851b5f104cb865546412faf1e39595f2ab8750825a6c2fd90958ecd9929ee827a8a00",
            ],
            eval_x: "7c09c0eedbf9fbadd03ac69e634ee2cd0719f0753659a6d439365478a5618b2038fd3079a1046e88affaa08b49",
        },
    ]
}

fn kat_target(t: usize) -> Target {
    core::array::from_fn(|i| (t * 101 + i * 7 + 3) as u8)
}

fn kat_x() -> Preimage {
    core::array::from_fn(|i| (i * 13 + 5) as u8)
}

/// Hash of pqov's sk_t: sk_seed || O || P1 || S.
fn sk_hash(sk: &SecretKey, pk: &PublicKey) -> String {
    let mut h = [0u8; 32];
    shake256(&[&sk.sk_seed, &sk.o[..], &pk.expanded[..P1_BYTES], &sk.s], &mut h);
    hex(&h)
}

fn check_kats<B: Backend>() {
    for kat in kats() {
        let (sk, key_pair_pk) = keygen::<B>(&kat.seed);
        assert_eq!(hash_hex(key_pair_pk.bytes()), kat.cpk);
        assert_eq!(sk_hash(&sk, &key_pair_pk), kat.sk);
        assert_eq!(hash_hex(key_pair_pk.expanded()), kat.epk);
        let pk = PublicKey::new(key_pair_pk.bytes());
        assert_eq!(pk.digest(), key_pair_pk.digest());
        assert_eq!(hash_hex(pk.expanded()), kat.epk);
        assert_eq!(hex(pk.digest()), kat.cpk);
        for (t, expected) in kat.preimages.iter().enumerate() {
            let target = kat_target(t);
            let w = derive_preimage::<B>(&sk, &pk, &target).unwrap();
            assert_eq!(hex(&w), *expected);
            assert_eq!(eval::<B>(pk.expanded(), &w), target);
        }
        assert_eq!(hex(&eval::<B>(pk.expanded(), &kat_x())), kat.eval_x);
    }
}

#[test]
fn uov_kat_native() {
    check_kats::<Native>();
}

#[test]
fn uov_kat_soft() {
    check_kats::<soft::Soft>();
}

#[test]
fn uov_public_api() {
    let mut sk_bytes = [0; SECRET_KEY_BYTES];
    getrandom::fill(&mut sk_bytes).unwrap();
    let (sk, key_pair_pk) = key_pair(&sk_bytes);
    let pk = PublicKey::new(key_pair_pk.bytes());
    assert_eq!(pk.bytes(), key_pair_pk.bytes());
    assert_eq!(pk.expanded(), key_pair_pk.expanded());
    assert_eq!(pk.digest(), key_pair_pk.digest());
    for t in 0..8u8 {
        let target = [t; M];
        let w = sk.derive_preimage(&pk, &target).unwrap();
        assert_eq!(pk.eval(&w), target);
    }
}

#[test]
fn uov_for_each_monomial_matches_eval() {
    let (_, pk) = key_pair(&[7; 32]);
    let x = kat_x();
    let mut y = [0u8; M];
    let mut count = 0;
    for_each_monomial(pk.expanded(), |i, j, c| {
        let xij = gf_mul(x[i], x[j]);
        for k in 0..M {
            y[k] ^= gf_mul(c[k], xij);
        }
        count += 1;
    });
    assert_eq!(count, N * (N + 1) / 2);
    assert_eq!(y, pk.eval(&x));
}

#[test]
fn uov_gf_inv() {
    assert_eq!(gf_inv::<Native>(0), 0);
    for a in 1..=255u8 {
        assert_eq!(gf_mul(a, gf_inv::<Native>(a)), 1);
        assert_eq!(gf_inv::<soft::Soft>(a), gf_inv::<Native>(a));
    }
}

#[test]
fn uov_backend_mul_exhaustive() {
    for c in 0..=255u8 {
        let sc_nat = Native::sc(c);
        let sc_soft = soft::Soft::sc(c);
        let mut acc_nat = Native::acc_zero();
        let mut acc_soft = soft::Soft::acc_zero();
        for hi in 0..16u8 {
            let chunk: [u8; 16] = core::array::from_fn(|lo| (hi << 4) | lo as u8);
            let mut got = [0u8; 16];
            let mut want = [0u8; 16];
            let c2 = c.wrapping_add(hi.wrapping_mul(29));
            let sc_nat2 = Native::sc(c2);
            let sc_soft2 = soft::Soft::sc(c2);
            unsafe {
                let v_nat = Native::load(chunk.as_ptr());
                let v_soft = soft::Soft::load(chunk.as_ptr());
                Native::store(got.as_mut_ptr(), Native::mul(v_nat, sc_nat));
                soft::Soft::store(want.as_mut_ptr(), soft::Soft::mul(v_soft, sc_soft));
                Native::madd(&mut acc_nat, v_nat, sc_nat2);
                soft::Soft::madd(&mut acc_soft, v_soft, sc_soft2);
            }
            assert_eq!(got, want, "vector mul mismatch for c={c:#04x}, hi={hi}");
            for (lo, &g) in got.iter().enumerate() {
                let a = (hi << 4) | lo as u8;
                assert_eq!(g, gf_mul(a, c), "gf_mul mismatch for a={a:#04x}, c={c:#04x}");
                assert_eq!(Native::mul_u8(a, c), g, "mul_u8 mismatch for a={a:#04x}, c={c:#04x}");
            }
        }
        let mut got_acc = [0u8; 16];
        let mut want_acc = [0u8; 16];
        unsafe {
            Native::store(got_acc.as_mut_ptr(), Native::reduce(acc_nat));
            soft::Soft::store(want_acc.as_mut_ptr(), soft::Soft::reduce(acc_soft));
        }
        assert_eq!(got_acc, want_acc, "madd accumulate mismatch for c={c:#04x}");
    }
}

#[test]
fn uov_solve_singular() {
    let l = [0u8; O * M];
    assert!(solve::<Native>(&l, &[1; M]).is_none());
}

/// Timings: `cargo test --release uov_bench -- --ignored --nocapture`
#[test]
#[ignore]
fn uov_bench() {
    use std::hint::black_box;
    use std::time::Instant;
    let iters = 200;
    let mut seed = [0u8; 32];
    let t0 = Instant::now();
    let mut sk = None;
    for i in 0..iters {
        seed[0] = i as u8;
        sk = Some(black_box(key_pair(black_box(&seed))));
    }
    let keygen_t = t0.elapsed() / iters;
    let (sk, pk) = sk.unwrap();
    let t0 = Instant::now();
    for _ in 0..iters {
        black_box(PublicKey::new(black_box(pk.bytes())));
    }
    let expand_t = t0.elapsed() / iters;
    let seed16: [u8; 16] = pk.bytes()[..16].try_into().unwrap();
    let mut buf = vec![0u8; P1_BYTES + P2_BYTES];
    let t0 = Instant::now();
    for _ in 0..iters {
        expand_p1p2(black_box(&seed16), black_box(&mut buf));
    }
    let aes_t = t0.elapsed() / iters;
    let t0 = Instant::now();
    let mut h = [0u8; 32];
    for _ in 0..iters {
        shake256(&[black_box(&pk.bytes()[..])], &mut h);
    }
    let shake_t = t0.elapsed() / iters;
    let iters2 = 5000;
    let mut target = [0u8; M];
    let mut w = [0u8; N];
    let t0 = Instant::now();
    for i in 0..iters2 {
        target[0] = i as u8;
        target[1] = (i >> 8) as u8;
        w = black_box(sk.derive_preimage(&pk, black_box(&target)).unwrap());
    }
    let derive_t = t0.elapsed() / iters2;
    let t0 = Instant::now();
    for i in 0..iters2 {
        w[0] = i as u8;
        black_box(pk.eval(black_box(&w)));
    }
    let eval_t = t0.elapsed() / iters2;
    println!("keygen (incl. digest)    {keygen_t:?}");
    println!("expand_pk (incl. digest) {expand_t:?}");
    println!("  aes p1p2               {aes_t:?}");
    println!("  shake256(cpk)          {shake_t:?}");
    println!("derive_preimage          {derive_t:?}");
    println!("eval                     {eval_t:?}");
}
