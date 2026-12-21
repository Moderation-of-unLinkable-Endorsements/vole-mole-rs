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
use crate::mayo::{F_TAIL, PREIMAGE_BYTES, Preimage, SECRET_KEY_BYTES, key_pair};
use crate::voleith::gf128::embed4;
#[cfg(target_arch = "wasm32")]
use wasm_bindgen_test::wasm_bindgen_test as test;

fn pow(mut a: Block, mut e: u128) -> Block {
    let mut r = embed4(1);
    while e != 0 {
        if e & 1 == 1 {
            r = mul(r, a);
        }
        a = mul(a, a);
        e >>= 1;
    }
    r
}

/// q divides f: f(beta) = 0 in GF(2^128)[beta] / q(beta).
#[test]
fn mayo_factor_divides_f() {
    let pow = &basis().pow;
    let mut f = pow[M - 1].mul_beta();
    for (e, &c) in F_TAIL.iter().enumerate() {
        f.0 ^= mul(embed4(c), pow[e].0);
        f.1 ^= mul(embed4(c), pow[e].1);
    }
    assert_eq!(f, Ext(Block::ZERO, Block::ZERO));
}

/// q = beta^2 + c1 beta + c0 is irreducible over GF(2^128) iff c1 != 0 and Tr(c0 / c1^2) = 1.
#[test]
fn mayo_factor_is_irreducible() {
    assert!(!Q_C1.is_zero());
    let x = mul(Q_C0, pow(mul(Q_C1, Q_C1), u128::MAX - 1));
    let mut tr = Block::ZERO;
    let mut y = x;
    for _ in 0..128 {
        tr ^= y;
        y = mul(y, y);
    }
    assert_eq!(tr, embed4(1));
}

/// f is irreducible over GF(16), so R = GF(16)[z] / f is a field and u(beta) != 0 for u != 0
/// (Rabin's test: z^(16^64) = z mod f, and gcd(z^(16^32) - z, f) = 1).
#[test]
fn mayo_f_is_irreducible() {
    fn gf16_mul(a: u8, b: u8) -> u8 {
        let mut r = 0u8;
        for i in 0..4 {
            if (b >> i) & 1 == 1 {
                r ^= a << i;
            }
        }
        for i in (4..8).rev() {
            if (r >> i) & 1 == 1 {
                r ^= 0x13 << (i - 4);
            }
        }
        r
    }
    fn trim(mut p: Vec<u8>) -> Vec<u8> {
        while p.last() == Some(&0) {
            p.pop();
        }
        p
    }
    fn rem(mut a: Vec<u8>, b: &[u8]) -> Vec<u8> {
        let inv = (1..16).find(|&x| gf16_mul(x, *b.last().unwrap()) == 1).unwrap();
        a = trim(a);
        while a.len() >= b.len() {
            let c = gf16_mul(*a.last().unwrap(), inv);
            let s = a.len() - b.len();
            for (i, &bc) in b.iter().enumerate() {
                a[s + i] ^= gf16_mul(c, bc);
            }
            a = trim(a);
        }
        a
    }
    let mut f = vec![0u8; M + 1];
    f[..4].copy_from_slice(&F_TAIL);
    f[M] = 1;
    // x -> x^16 mod f, by four squarings.
    let frob = |x: &[u8]| {
        let mut x = x.to_vec();
        for _ in 0..4 {
            let mut sq = vec![0u8; 2 * x.len()];
            for (i, &c) in x.iter().enumerate() {
                sq[2 * i] = gf16_mul(c, c);
            }
            x = rem(sq, &f);
        }
        x
    };
    let z = vec![0u8, 1];
    let mut x = z.clone();
    for i in 1..=M {
        x = frob(&x);
        if i == M / 2 {
            let mut d = x.clone();
            d.resize(d.len().max(2), 0);
            d[1] ^= 1;
            let (mut a, mut b) = (f.clone(), trim(d));
            while !b.is_empty() {
                (a, b) = (b.clone(), rem(a, &b));
            }
            assert_eq!(a.len(), 1, "gcd(z^(16^32) - z, f) != 1");
        }
    }
    assert_eq!(trim(x), z);
}

/// Evaluation on plain values: bits and values are their GF(2^128) values.
struct Plain<'a> {
    witness: &'a [u8],
    unsatisfied: usize,
}

impl Qs for Plain<'_> {
    type Bit<const D: usize> = Block;
    type Val<const D: usize> = Block;

    fn witness_bit(&self, i: usize) -> Block {
        embed4((self.witness[i / 8] >> (i % 8)) & 1)
    }
    fn bit_const<const D: usize>(&self, b: bool) -> Block {
        embed4(b as u8)
    }
    fn bit_add<const D: usize>(&self, a: &Block, b: &Block) -> Block {
        *a ^ *b
    }
    fn bit_add_one<const D: usize>(&self, a: &Block) -> Block {
        *a ^ embed4(1)
    }
    fn bit_lift<const D: usize, const E: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn bit_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn bit_to_val<const D: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn bit_val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn val_const<const D: usize>(&self, c: Block) -> Block {
        c
    }
    fn val_add<const D: usize>(&self, a: &Block, b: &Block) -> Block {
        *a ^ *b
    }
    fn val_lift<const D: usize, const E: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn val_scale<const D: usize>(&self, c: Block, a: &Block) -> Block {
        mul(c, *a)
    }
    fn combine8<const D: usize>(&self, _: &[Block; 8]) -> Block {
        unimplemented!()
    }
    fn combine4<const D: usize>(&self, bits: &[Block; 4]) -> Block {
        let mut acc = Block::ZERO;
        for (j, b) in bits.iter().enumerate() {
            acc ^= mul(*b, embed4(1 << j));
        }
        acc
    }
    fn add_constraint<const D: usize>(&mut self, x: &Block) {
        if !x.is_zero() {
            self.unsatisfied += 1;
        }
    }
}

fn combination(i: u64) -> Combination {
    let mut chal2 = [0u8; QS_CHALLENGE_BYTES];
    chal2[..8].copy_from_slice(&i.to_le_bytes());
    Combination::new(&chal2, &[0xff; 4])
}

/// lambda(P*(s) + L(s)) evaluated on committed values matches lambda applied to the plain
/// evaluation, for arbitrary s, and lambda(t) matches on committed and public targets.
#[test]
fn mayo_combined_map_matches_eval() {
    let (_, pk) = key_pair(&[3; SECRET_KEY_BYTES]);
    for i in 0..4u64 {
        let s: Preimage = core::array::from_fn(|j| (j as u64 * 29 + i * 7 + 1) as u8);
        let l = combination(i);
        let q = Plain { witness: &s, unsatisfied: 0 };
        let sv = witness_preimage(&q, 0);
        let y = pk.eval(&s);
        assert_eq!(qs_eval_combined_public_map(&q, &pk, &sv, &l), l.combine_target(&y));

        let q = Plain { witness: &y, unsatisfied: 0 };
        let bits: Vec<_> = (0..8 * TARGET_BYTES).map(|b| q.witness_bit(b)).collect();
        assert_eq!(qs_combine_target::<_, 1>(&q, &bits, &l), l.combine_target(&y));
    }
}

#[test]
fn mayo_combined_map_checks_preimages() {
    let (sk, pk) = key_pair(&[4; SECRET_KEY_BYTES]);
    let t: Target = core::array::from_fn(|j| j as u8 * 3);
    let s = sk.derive_preimage(&pk, &t).unwrap();
    let l = combination(9);
    let check = |s: &Preimage, t: &Target| {
        let q = Plain { witness: s, unsatisfied: 0 };
        let sv = witness_preimage(&q, 0);
        qs_eval_combined_public_map(&q, &pk, &sv, &l) == l.combine_target(t)
    };
    assert!(check(&s, &t));
    for flip in [0, 100, PREIMAGE_BYTES - 1] {
        let mut bad = s;
        bad[flip] ^= 0x10;
        assert!(!check(&bad, &t));
    }
    let mut bad_t = t;
    bad_t[31] ^= 0x80;
    assert!(!check(&s, &bad_t));
}
