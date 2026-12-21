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

//! GF(16) = GF(2)[x] / (x^4 + x + 1), and vectors of M elements nibble-packed into L limbs, element
//! e in bits 4(e mod 16).. of limb e / 16 (MAYO-C's generic `m_vec` arithmetic).
//!
//! Scalars may be secret: multiplication uses integer multiplies of masked limbs, not tables.

use super::*;

pub(super) type MVec = [u64; L];

const LSB: u64 = 0x1111_1111_1111_1111;

pub(super) fn mvec_from_bytes(b: &[u8]) -> MVec {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

pub(super) fn mvec_to_bytes(v: &MVec, out: &mut [u8]) {
    for (i, x) in v.iter().enumerate() {
        out[8 * i..8 * i + 8].copy_from_slice(&x.to_le_bytes());
    }
}

#[inline(always)]
pub(super) fn mvec_add(acc: &mut MVec, x: &MVec) {
    for i in 0..L {
        acc[i] ^= x[i];
    }
}

/// The products of a scalar with x^0..x^3, one per byte.
#[inline(always)]
fn mul_table(a: u8) -> u32 {
    let x = (a as u32 & 15) * 0x0804_0201;
    let hi = x & 0xf0f0_f0f0;
    x ^ (hi >> 4) ^ (hi >> 3)
}

/// acc += a * x
#[inline(always)]
pub(super) fn mvec_mul_add(acc: &mut MVec, x: &MVec, a: u8) {
    let t = mul_table(a);
    let (t0, t1, t2, t3) =
        ((t & 0xff) as u64, ((t >> 8) & 0xf) as u64, ((t >> 16) & 0xf) as u64, ((t >> 24) & 0xf) as u64);
    for i in 0..L {
        acc[i] ^=
            ((x[i] & LSB) * t0) ^ (((x[i] >> 1) & LSB) * t1) ^ (((x[i] >> 2) & LSB) * t2) ^ (((x[i] >> 3) & LSB) * t3);
    }
}

/// Multiply each element by x.
#[inline(always)]
fn mvec_mul_x(v: &MVec) -> MVec {
    const MSB: u64 = 0x8888_8888_8888_8888;
    core::array::from_fn(|i| {
        let t = v[i] & MSB;
        ((v[i] ^ t) << 1) ^ ((t >> 3) * 3)
    })
}

/// An accumulator of sum_t a_t x_t, kept as sum_k x^k (sum_{t: bit k of a_t set} x_t), so that
/// adding a term takes masked XORs and no multiplications.
#[derive(Clone, Copy)]
pub(super) struct MAcc([MVec; 4]);

impl MAcc {
    pub(super) const ZERO: MAcc = MAcc([[0; L]; 4]);

    /// self += a * x
    #[inline(always)]
    pub(super) fn mul_add(&mut self, x: &MVec, a: u8) {
        for k in 0..4 {
            let m = 0u64.wrapping_sub(((a >> k) & 1) as u64);
            for i in 0..L {
                self.0[k][i] ^= x[i] & m;
            }
        }
    }

    pub(super) fn finish(&self) -> MVec {
        let mut acc = self.0[3];
        for k in (0..3).rev() {
            acc = mvec_mul_x(&acc);
            mvec_add(&mut acc, &self.0[k]);
        }
        acc
    }
}

/// Multiply by z in GF(16)[z] / f(z).
#[inline(always)]
pub(super) fn mvec_mul_z(v: &mut MVec) {
    let top = (v[L - 1] >> 60) as u8;
    for k in (1..L).rev() {
        v[k] = (v[k] << 4) | (v[k - 1] >> 60);
    }
    v[0] <<= 4;
    mvec_mul_add(v, &F_TAIL_MVEC, top);
}

const F_TAIL_MVEC: MVec = {
    let mut v = [0u64; L];
    let mut j = 0;
    while j < F_TAIL.len() {
        v[0] |= (F_TAIL[j] as u64) << (4 * j);
        j += 1;
    }
    v
};

pub(super) fn mvec_nibble(v: &MVec, e: usize) -> u8 {
    ((v[e / 16] >> (4 * (e % 16))) & 15) as u8
}

pub(super) fn gf16_mul(a: u8, b: u8) -> u8 {
    let mut p = (a & 1) * b;
    p ^= (a & 2) * b;
    p ^= (a & 4) * b;
    p ^= (a & 8) * b;
    let top = p & 0xf0;
    (p ^ (top >> 4) ^ (top >> 3)) & 15
}

/// a^14 = a^-1 (0 maps to 0).
pub(super) fn gf16_inv(a: u8) -> u8 {
    let a2 = gf16_mul(a, a);
    let a4 = gf16_mul(a2, a2);
    let a8 = gf16_mul(a4, a4);
    gf16_mul(a8, gf16_mul(a2, a4))
}

/// Multiply each of the 16 nibbles of `x` by `a`.
#[inline(always)]
pub(super) fn limb_mul(x: u64, a: u8) -> u64 {
    let mut acc = [0u64; L];
    let mut v = [0u64; L];
    v[0] = x;
    mvec_mul_add(&mut acc, &v, a);
    acc[0]
}

/// Unpack `out.len()` nibbles, low nibble first (MAYO-C's `decode`).
pub(super) fn decode(bytes: &[u8], out: &mut [u8]) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = (bytes[i / 2] >> (4 * (i % 2))) & 15;
    }
}

/// Pack nibbles, low nibble first (MAYO-C's `encode`).
pub(super) fn encode(nibbles: &[u8], out: &mut [u8]) {
    for (i, o) in out.iter_mut().enumerate() {
        *o = nibbles[2 * i] | nibbles.get(2 * i + 1).map_or(0, |n| n << 4);
    }
}
