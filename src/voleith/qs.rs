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

//! QuickSilver over GF(2^128), generic over prover and verifier so that each relation's constraints
//! are written once.
//!
//! A committed value of degree d is a polynomial p(X) of degree d whose top coefficient is the
//! value. The prover holds the coefficients; the verifier holds p(Delta). Committed bits are kept
//! separately: the prover holds the d lower coefficients and the bit, which makes products of bits
//! cheaper. Output degrees are explicit const parameters, and must equal the sum of the input
//! degrees (or exceed the input degree, for lifts).

use crate::voleith::block::Block;
use crate::voleith::gf128::{EMBED_BASIS, HashKey, Hasher, Wide, mul};
use crate::voleith::params::MAX_QS_DEGREE;

/// Degree-`D` committed bit wire: `M = Block` for the prover, `M = ()` (zero-sized) for the verifier.
#[derive(Clone, Copy)]
pub struct QsBit<M, const D: usize> {
    pub mac: [M; D],
    /// Prover: all ones if the bit is set. Verifier: evaluation at `Delta`.
    pub v: Block,
}

/// Degree-`D` committed field wire: `M = Block` for the prover, `M = ()` (zero-sized) for the verifier.
#[derive(Clone, Copy)]
pub struct QsVal<M, const D: usize> {
    /// Coefficients `0..D` (zero-sized for the verifier).
    pub c: [M; D],
    /// Prover: coefficient `D` (the value). Verifier: evaluation at `Delta`.
    pub top: Block,
}

pub type Bit<Q, const D: usize> = QsBit<<Q as Qs>::Mac, D>;
pub type Val<Q, const D: usize> = QsVal<<Q as Qs>::Mac, D>;

pub trait Qs {
    type Mac: Copy;

    fn witness_bit(&self, i: usize) -> QsBit<Self::Mac, 1>;
    fn bit_const<const D: usize>(&self, b: bool) -> QsBit<Self::Mac, D>;
    fn bit_add<const D: usize>(&self, a: &QsBit<Self::Mac, D>, b: &QsBit<Self::Mac, D>) -> QsBit<Self::Mac, D>;
    fn bit_add_one<const D: usize>(&self, a: &QsBit<Self::Mac, D>) -> QsBit<Self::Mac, D>;
    fn bit_lift<const D: usize, const E: usize>(&self, a: &QsBit<Self::Mac, D>) -> QsBit<Self::Mac, E>;
    fn bit_mul<const A: usize, const B: usize, const C: usize>(
        &self,
        a: &QsBit<Self::Mac, A>,
        b: &QsBit<Self::Mac, B>,
    ) -> QsBit<Self::Mac, C>;
    fn bit_to_val<const D: usize>(&self, a: &QsBit<Self::Mac, D>) -> QsVal<Self::Mac, D>;
    fn bit_val_mul<const A: usize, const B: usize, const C: usize>(
        &self,
        a: &QsBit<Self::Mac, A>,
        b: &QsVal<Self::Mac, B>,
    ) -> QsVal<Self::Mac, C>;

    fn val_const<const D: usize>(&self, c: Block) -> QsVal<Self::Mac, D>;
    fn val_add<const D: usize>(&self, a: &QsVal<Self::Mac, D>, b: &QsVal<Self::Mac, D>) -> QsVal<Self::Mac, D>;
    fn val_lift<const D: usize, const E: usize>(&self, a: &QsVal<Self::Mac, D>) -> QsVal<Self::Mac, E>;
    fn val_mul<const A: usize, const B: usize, const C: usize>(
        &self,
        a: &QsVal<Self::Mac, A>,
        b: &QsVal<Self::Mac, B>,
    ) -> QsVal<Self::Mac, C>;
    /// Multiply by a public constant.
    fn val_scale<const D: usize>(&self, c: Block, a: &QsVal<Self::Mac, D>) -> QsVal<Self::Mac, D>;

    /// Combine 8 bits into an element of the GF(256) subfield, bit j being the coefficient of x^j.
    fn combine8<const D: usize>(&self, bits: &[QsBit<Self::Mac, D>; 8]) -> QsVal<Self::Mac, D>;

    /// Add the constraint x = 0.
    fn add_constraint<const D: usize>(&mut self, x: &QsVal<Self::Mac, D>);

    /// Load witness bits 8i..8i+8 and combine them.
    fn witness_byte(&self, i: usize) -> QsVal<Self::Mac, 1> {
        let bits: [QsBit<Self::Mac, 1>; 8] = core::array::from_fn(|j| self.witness_bit(8 * i + j));
        self.combine8(&bits)
    }

    /// Add the constraint x (x + 1) = 0.
    fn add_bit_constraint(&mut self, x: &QsBit<Self::Mac, 1>) {
        let y = self.bit_add_one(x);
        let p = self.bit_mul::<1, 1, 2>(x, &y);
        let v = self.bit_to_val(&p);
        self.add_constraint(&v);
    }
}

/// Polynomial hashes of `len` coefficient streams under two keys, sharing positions.
struct Hashers {
    k: HashKey,
    k64: HashKey,
    len: usize,
    /// Smallest stream index ever written (depends only on public constraint degrees).
    active_from: usize,
    state: Vec<Block>,
    state64: Vec<Block>,
    buf: Vec<[Block; 8]>,
    used: Vec<u8>,
    n: usize,
}

impl Hashers {
    fn new(len: usize, k: Block, k64: Block) -> Self {
        Hashers {
            k: HashKey::new(k),
            k64: HashKey::new(k64),
            len,
            active_from: len,
            state: vec![Block::ZERO; len],
            state64: vec![Block::ZERO; len],
            buf: vec![[Block::ZERO; 8]; len],
            used: vec![0; len],
            n: 0,
        }
    }

    #[inline(always)]
    fn set(&mut self, s: usize, x: Block) {
        if s < self.active_from {
            self.active_from = s;
        }
        self.buf[s][self.n] = x;
        self.used[s] |= 1 << self.n;
    }

    #[inline(always)]
    fn next(&mut self) {
        self.n += 1;
        if self.n == 8 {
            self.flush(8);
            self.n = 0;
        }
    }

    #[inline(always)]
    fn flush(&mut self, r: usize) {
        let kr = self.k.pow(r);
        let k64r = self.k64.pow(r);
        for s in self.active_from..self.len {
            let used = self.used[s];
            if used == 0 {
                self.state[s] = mul(self.state[s], kr);
                self.state64[s] = mul(self.state64[s], k64r);
                continue;
            }
            let mut a = Wide::mul(self.state[s], kr);
            let mut a64 = Wide::mul(self.state64[s], k64r);
            for j in 0..r {
                if used & (1 << j) != 0 {
                    let x = self.buf[s][j];
                    if j + 1 == r {
                        a.add(x);
                        a64.add(x);
                    } else {
                        a.add_mul(x, self.k.pow(r - 1 - j));
                        a64.add_mul(x, self.k64.pow(r - 1 - j));
                    }
                }
            }
            self.state[s] = a.reduce();
            self.state64[s] = a64.reduce();
            self.used[s] = 0;
        }
    }

    fn finalize(mut self) -> (Vec<Block>, Vec<Block>) {
        if self.n > 0 {
            self.flush(self.n);
        }
        (self.state, self.state64)
    }
}

/// The QuickSilver challenge: hash combination coefficients and the two hash keys.
fn parse_challenge(chal: &[u8]) -> (Block, Block, Block, Block) {
    let hc0 = Block::load(&chal[0..]);
    let hc1 = Block::load(&chal[16..]);
    let k = Block::load(&chal[32..]);
    let k64 = Block::from_u64(u64::from_le_bytes(chal[48..56].try_into().unwrap()), 0);
    (hc0, hc1, k, k64)
}

// Prover.

pub type PBit<const D: usize> = QsBit<Block, D>;
pub type PVal<const D: usize> = QsVal<Block, D>;

pub struct Prover<'a> {
    witness: &'a [u8],
    macs: &'a [Block],
    hc: [Block; 2],
    degree: usize,
    h: Hashers,
}

impl<'a> Prover<'a> {
    /// `degree` is the maximum degree of the constraints, between 2 and [`MAX_QS_DEGREE`].
    pub fn new(witness: &'a [u8], macs: &'a [Block], chal: &[u8], degree: usize) -> Self {
        assert!((2..=MAX_QS_DEGREE).contains(&degree));
        let (hc0, hc1, k, k64) = parse_challenge(chal);
        Prover { witness, macs, hc: [hc0, hc1], degree, h: Hashers::new(degree, k, k64) }
    }

    /// Returns the check value and writes the proof (`degree - 1` blocks).
    pub fn prove(self, u_mask: &[Block], v_mask: &[Block], proof: &mut [u8]) -> [u8; 16] {
        assert_eq!(proof.len(), (self.degree - 1) * 16);
        let mut masks = vec![Block::ZERO; self.degree];
        for i in 0..self.degree - 1 {
            masks[i] ^= v_mask[i];
            masks[i + 1] = u_mask[i];
        }
        let hc = self.hc;
        let (h, h64) = self.h.finalize();
        let mut check = [0u8; 16];
        for i in 0..self.degree {
            let mut acc = Wide::from(masks[i]);
            acc.add_mul(hc[0], h[i]);
            acc.add_mul(hc[1], h64[i]);
            let out = acc.reduce();
            if i == 0 {
                out.store(&mut check);
            } else {
                out.store(&mut proof[16 * (i - 1)..]);
            }
        }
        check
    }
}

/// out[k] = Σ_{i+j=k} a[i] b[j] for k < C.
#[inline(always)]
fn poly_mul_into<const C: usize>(a: &[Block], b: &[Block], acc: &mut [Wide; C]) {
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            if i + j < C {
                acc[i + j].add_mul(x, y);
            }
        }
    }
}

const ONE: Block = Block::from_u128_const(1);

impl Qs for Prover<'_> {
    type Mac = Block;

    #[inline(always)]
    fn witness_bit(&self, i: usize) -> PBit<1> {
        PBit { mac: [self.macs[i]], v: Block::mask(((self.witness[i / 8] >> (i % 8)) & 1) as u64) }
    }

    #[inline(always)]
    fn bit_const<const D: usize>(&self, b: bool) -> PBit<D> {
        PBit { mac: [Block::ZERO; D], v: Block::mask(b as u64) }
    }

    #[inline(always)]
    fn bit_add<const D: usize>(&self, a: &PBit<D>, b: &PBit<D>) -> PBit<D> {
        PBit { mac: core::array::from_fn(|i| a.mac[i] ^ b.mac[i]), v: a.v ^ b.v }
    }

    #[inline(always)]
    fn bit_add_one<const D: usize>(&self, a: &PBit<D>) -> PBit<D> {
        PBit { mac: a.mac, v: a.v ^ Block::ONES }
    }

    #[inline(always)]
    fn bit_lift<const D: usize, const E: usize>(&self, a: &PBit<D>) -> PBit<E> {
        const { assert!(E >= D) };
        let s = E - D;
        PBit { mac: core::array::from_fn(|i| if i >= s { a.mac[i - s] } else { Block::ZERO }), v: a.v }
    }

    #[inline(always)]
    fn bit_mul<const A: usize, const B: usize, const C: usize>(&self, a: &PBit<A>, b: &PBit<B>) -> PBit<C> {
        const { assert!(C == A + B) };
        let mut acc = [Wide::zero(); C];
        poly_mul_into(&a.mac, &b.mac, &mut acc);
        for i in 0..A {
            acc[i + B].add(a.mac[i] & b.v);
        }
        for j in 0..B {
            acc[j + A].add(b.mac[j] & a.v);
        }
        PBit { mac: acc.map(|w| w.reduce()), v: a.v & b.v }
    }

    #[inline(always)]
    fn bit_to_val<const D: usize>(&self, a: &PBit<D>) -> PVal<D> {
        PVal { c: a.mac, top: a.v & ONE }
    }

    #[inline(always)]
    fn bit_val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &PBit<A>, b: &PVal<B>) -> PVal<C> {
        const { assert!(C == A + B) };
        let mut acc = [Wide::zero(); C];
        poly_mul_into(&a.mac, &b.c, &mut acc);
        for i in 0..A {
            // a.mac[i] * b.top lands at i + B < C.
            acc[i + B].add_mul(a.mac[i], b.top);
        }
        for j in 0..B {
            acc[j + A].add(b.c[j] & a.v);
        }
        PVal { c: acc.map(|w| w.reduce()), top: b.top & a.v }
    }

    #[inline(always)]
    fn val_const<const D: usize>(&self, c: Block) -> PVal<D> {
        PVal { c: [Block::ZERO; D], top: c }
    }

    #[inline(always)]
    fn val_add<const D: usize>(&self, a: &PVal<D>, b: &PVal<D>) -> PVal<D> {
        PVal { c: core::array::from_fn(|i| a.c[i] ^ b.c[i]), top: a.top ^ b.top }
    }

    #[inline(always)]
    fn val_lift<const D: usize, const E: usize>(&self, a: &PVal<D>) -> PVal<E> {
        const { assert!(E >= D) };
        let s = E - D;
        PVal { c: core::array::from_fn(|i| if i >= s { a.c[i - s] } else { Block::ZERO }), top: a.top }
    }

    #[inline(always)]
    fn val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &PVal<A>, b: &PVal<B>) -> PVal<C> {
        const { assert!(C == A + B) };
        let mut acc = [Wide::zero(); C];
        poly_mul_into(&a.c, &b.c, &mut acc);
        for i in 0..A {
            acc[i + B].add_mul(a.c[i], b.top);
        }
        for j in 0..B {
            acc[j + A].add_mul(b.c[j], a.top);
        }
        PVal { c: acc.map(|w| w.reduce()), top: mul(a.top, b.top) }
    }

    #[inline(always)]
    fn val_scale<const D: usize>(&self, c: Block, a: &PVal<D>) -> PVal<D> {
        PVal { c: a.c.map(|x| mul(c, x)), top: mul(c, a.top) }
    }

    #[inline(always)]
    fn combine8<const D: usize>(&self, bits: &[PBit<D>; 8]) -> PVal<D> {
        let c = core::array::from_fn(|i| {
            let mut acc = Wide::from(bits[0].mac[i]);
            for j in 1..8 {
                acc.add_mul(bits[j].mac[i], EMBED_BASIS[j]);
            }
            acc.reduce()
        });
        let mut top = bits[0].v & EMBED_BASIS[0];
        for j in 1..8 {
            top ^= bits[j].v & EMBED_BASIS[j];
        }
        PVal { c, top }
    }

    #[inline(always)]
    fn add_constraint<const D: usize>(&mut self, x: &PVal<D>) {
        assert!(D <= self.degree, "constraint degree exceeds the relation's QuickSilver degree");
        debug_assert!(x.top.is_zero(), "unsatisfied constraint");
        let s = self.degree - D;
        for i in 0..D {
            self.h.set(s + i, x.c[i]);
        }
        self.h.next();
    }
}

// Verifier.

pub struct Verifier<'a> {
    keys: &'a [Block],
    /// delta_pow[k] = Delta^k for k in 0..=degree.
    delta_pow: Vec<Block>,
    hc: [Block; 2],
    degree: usize,
    k: HashKey,
    k64: HashKey,
    h: Hasher,
    h64: Hasher,
}

impl<'a> Verifier<'a> {
    /// `keys` are the corrected, lifted VOLE keys of the witness rows. `degree` is the maximum
    /// degree of the constraints, between 2 and [`MAX_QS_DEGREE`].
    pub fn new(keys: &'a [Block], delta: Block, chal: &[u8], degree: usize) -> Self {
        assert!((2..=MAX_QS_DEGREE).contains(&degree));
        let (hc0, hc1, k, k64) = parse_challenge(chal);
        let mut delta_pow = vec![ONE; degree + 1];
        for i in 1..=degree {
            delta_pow[i] = mul(delta_pow[i - 1], delta);
        }
        Verifier {
            keys,
            delta_pow,
            hc: [hc0, hc1],
            degree,
            k: HashKey::new(k),
            k64: HashKey::new(k64),
            h: Hasher::new(),
            h64: Hasher::new(),
        }
    }

    pub fn verify(self, q_mask: &[Block], proof: &[u8]) -> [u8; 16] {
        assert_eq!(proof.len(), (self.degree - 1) * 16);
        let dp = &self.delta_pow;
        let mut mask = Wide::from(q_mask[0]);
        for i in 1..self.degree - 1 {
            mask.add_mul(Block::load(&proof[16 * (i - 1)..]) ^ q_mask[i], dp[i]);
        }
        mask.add_mul(Block::load(&proof[16 * (self.degree - 2)..]), dp[self.degree - 1]);
        let h = self.h.finalize(&self.k);
        let h64 = self.h64.finalize(&self.k64);
        mask.add_mul(self.hc[0], h);
        mask.add_mul(self.hc[1], h64);
        mask.reduce().to_bytes()
    }
}

pub type VBit<const D: usize> = QsBit<(), D>;
pub type VVal<const D: usize> = QsVal<(), D>;

#[inline(always)]
pub(crate) fn vbit<const D: usize>(v: Block) -> VBit<D> {
    QsBit { mac: [(); D], v }
}

#[inline(always)]
pub(crate) fn vval<const D: usize>(top: Block) -> VVal<D> {
    QsVal { c: [(); D], top }
}

impl Qs for Verifier<'_> {
    type Mac = ();

    #[inline(always)]
    fn witness_bit(&self, i: usize) -> VBit<1> {
        vbit(self.keys[i])
    }

    #[inline(always)]
    fn bit_const<const D: usize>(&self, b: bool) -> VBit<D> {
        const { assert!(D <= MAX_QS_DEGREE) };
        vbit(self.delta_pow[D] & Block::mask(b as u64))
    }

    #[inline(always)]
    fn bit_add<const D: usize>(&self, a: &VBit<D>, b: &VBit<D>) -> VBit<D> {
        vbit(a.v ^ b.v)
    }

    #[inline(always)]
    fn bit_add_one<const D: usize>(&self, a: &VBit<D>) -> VBit<D> {
        const { assert!(D <= MAX_QS_DEGREE) };
        vbit(a.v ^ self.delta_pow[D])
    }

    #[inline(always)]
    fn bit_lift<const D: usize, const E: usize>(&self, a: &VBit<D>) -> VBit<E> {
        const { assert!(E >= D && E - D <= MAX_QS_DEGREE) };
        vbit(if E == D { a.v } else { mul(a.v, self.delta_pow[E - D]) })
    }

    #[inline(always)]
    fn bit_mul<const A: usize, const B: usize, const C: usize>(&self, a: &VBit<A>, b: &VBit<B>) -> VBit<C> {
        const { assert!(C == A + B) };
        vbit(mul(a.v, b.v))
    }

    #[inline(always)]
    fn bit_to_val<const D: usize>(&self, a: &VBit<D>) -> VVal<D> {
        vval(a.v)
    }

    #[inline(always)]
    fn bit_val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &VBit<A>, b: &VVal<B>) -> VVal<C> {
        const { assert!(C == A + B) };
        vval(mul(a.v, b.top))
    }

    #[inline(always)]
    fn val_const<const D: usize>(&self, c: Block) -> VVal<D> {
        const { assert!(D <= MAX_QS_DEGREE) };
        vval(if D == 0 { c } else { mul(c, self.delta_pow[D]) })
    }

    #[inline(always)]
    fn val_add<const D: usize>(&self, a: &VVal<D>, b: &VVal<D>) -> VVal<D> {
        vval(a.top ^ b.top)
    }

    #[inline(always)]
    fn val_lift<const D: usize, const E: usize>(&self, a: &VVal<D>) -> VVal<E> {
        const { assert!(E >= D && E - D <= MAX_QS_DEGREE) };
        vval(if E == D { a.top } else { mul(a.top, self.delta_pow[E - D]) })
    }

    #[inline(always)]
    fn val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &VVal<A>, b: &VVal<B>) -> VVal<C> {
        const { assert!(C == A + B) };
        vval(mul(a.top, b.top))
    }

    #[inline(always)]
    fn val_scale<const D: usize>(&self, c: Block, a: &VVal<D>) -> VVal<D> {
        vval(mul(c, a.top))
    }

    #[inline(always)]
    fn combine8<const D: usize>(&self, bits: &[VBit<D>; 8]) -> VVal<D> {
        let mut acc = Wide::from(bits[0].v);
        for j in 1..8 {
            acc.add_mul(bits[j].v, EMBED_BASIS[j]);
        }
        vval(acc.reduce())
    }

    #[inline(always)]
    fn add_constraint<const D: usize>(&mut self, x: &VVal<D>) {
        assert!(D <= self.degree, "constraint degree exceeds the relation's QuickSilver degree");
        let y = if D == self.degree { x.top } else { mul(x.top, self.delta_pow[self.degree - D]) };
        self.h.update(&self.k, y);
        self.h64.update(&self.k64, y);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_mixed_degree_constraints<Q: Qs>(qs: &mut Q, degree: usize) {
        // Emit >8 degree-2 constraints first (exercising inactive lower streams in flush),
        // then higher-degree constraints, then more degree-2 constraints (exercising used == 0
        // on previously active lower streams).
        for i in 0..16 {
            let b = qs.witness_bit(i);
            qs.add_bit_constraint(&b);
        }
        if degree >= 32 {
            let l1: [Bit<Q, 1>; 32] = core::array::from_fn(|i| qs.witness_bit(i));
            let l2: [Bit<Q, 2>; 16] = core::array::from_fn(|i| qs.bit_mul(&l1[2 * i], &l1[2 * i + 1]));
            let l4: [Bit<Q, 4>; 8] = core::array::from_fn(|i| qs.bit_mul(&l2[2 * i], &l2[2 * i + 1]));
            let l8: [Bit<Q, 8>; 4] = core::array::from_fn(|i| qs.bit_mul(&l4[2 * i], &l4[2 * i + 1]));
            let l16: [Bit<Q, 16>; 2] = core::array::from_fn(|i| qs.bit_mul(&l8[2 * i], &l8[2 * i + 1]));
            let l32: Bit<Q, 32> = qs.bit_mul(&l16[0], &l16[1]);
            let err = qs.bit_add(&l32, &qs.bit_const::<32>(true));
            qs.add_constraint::<32>(&qs.bit_to_val(&err));
        }
        for i in 16..32 {
            let b = qs.witness_bit(i);
            qs.add_bit_constraint(&b);
        }
    }

    #[test]
    fn mixed_degrees_prover_matches_verifier() {
        let witness = [0xffu8; 4];
        let delta = Block::from_u64(0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff01);
        let macs: Vec<Block> =
            (0..32).map(|i| Block::from_u64((i as u64 + 1).wrapping_mul(0x9e37_79b9), i as u64)).collect();
        let keys: Vec<Block> = macs.iter().map(|&m| m ^ delta).collect();
        let chal: [u8; 56] = core::array::from_fn(|i| (i as u8).wrapping_mul(53) ^ 0x3c);

        for degree in [2, 9, 16, 32, MAX_QS_DEGREE] {
            let u_mask: Vec<Block> =
                (0..degree - 1).map(|i| Block::from_u64(i as u64 ^ 0xaa55, (i as u64).wrapping_mul(17))).collect();
            let v_mask: Vec<Block> =
                (0..degree - 1).map(|i| Block::from_u64(i as u64 ^ 0x55aa, (i as u64).wrapping_mul(31))).collect();
            let q_mask: Vec<Block> = (0..degree - 1).map(|i| v_mask[i] ^ mul(u_mask[i], delta)).collect();

            let mut prover = Prover::new(&witness, &macs, &chal, degree);
            run_mixed_degree_constraints(&mut prover, degree);
            let mut proof = vec![0u8; (degree - 1) * 16];
            let p_check = prover.prove(&u_mask, &v_mask, &mut proof);

            let mut verifier = Verifier::new(&keys, delta, &chal, degree);
            run_mixed_degree_constraints(&mut verifier, degree);
            let v_check = verifier.verify(&q_mask, &proof);

            assert_eq!(p_check, v_check, "degree={degree}");
        }
    }
}
