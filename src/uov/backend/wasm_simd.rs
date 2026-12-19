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

//! Wasm SIMD128 backend: constant-time 4-bit `i8x16_swizzle` GF(256) multiplication.

use super::Backend;
use core::arch::wasm32::*;

pub(crate) struct WasmSimd;

/// Precomputed 4-bit GF(256) multiplication tables for a scalar `c`:
/// `lo[k] = c * k` and `hi[k] = c * (k << 4)` for `k in 0..16`.
#[derive(Clone, Copy)]
pub(crate) struct Sc {
    lo: v128,
    hi: v128,
}

/// Constant-time multiply-by-x in GF(256) (`x^8 + x^4 + x^3 + x + 1`) across all 16 lanes.
#[inline(always)]
fn xtime(v: v128) -> v128 {
    let shifted = u8x16_shl(v, 1);
    let hi_mask = i8x16_shr(v, 7);
    v128_xor(shifted, v128_and(hi_mask, u8x16_splat(0x1b)))
}

/// Build the 16-byte lookup table `[a0*b0 ^ a1*b1 ^ a2*b2 ^ a3*b3]` for 4-bit indices `0..16`.
#[inline(always)]
fn build_nibble_table(c0: v128, c1: v128, c2: v128, c3: v128) -> v128 {
    const M0: v128 = u8x16(0, 0xff, 0, 0xff, 0, 0xff, 0, 0xff, 0, 0xff, 0, 0xff, 0, 0xff, 0, 0xff);
    const M1: v128 = u8x16(0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff);
    const M2: v128 = u8x16(0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff);
    const M3: v128 = u8x16(0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff);
    let t01 = v128_xor(v128_and(c0, M0), v128_and(c1, M1));
    let t23 = v128_xor(v128_and(c2, M2), v128_and(c3, M3));
    v128_xor(t01, t23)
}

impl Backend for WasmSimd {
    type Ch = v128;
    type Sc = Sc;
    type Acc = v128;

    #[inline(always)]
    fn zero() -> v128 {
        u8x16_splat(0)
    }
    #[inline(always)]
    fn splat(b: u8) -> v128 {
        u8x16_splat(b)
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> v128 {
        unsafe { v128_load(p.cast()) }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u8, v: v128) {
        unsafe { v128_store(p.cast(), v) }
    }
    #[inline(always)]
    fn xor(a: v128, b: v128) -> v128 {
        v128_xor(a, b)
    }
    #[inline(always)]
    fn and(a: v128, b: v128) -> v128 {
        v128_and(a, b)
    }
    #[inline(always)]
    fn sc(c: u8) -> Sc {
        let c0 = u8x16_splat(c);
        let c1 = xtime(c0);
        let c2 = xtime(c1);
        let c3 = xtime(c2);
        let lo = build_nibble_table(c0, c1, c2, c3);
        let c4 = xtime(c3);
        let c5 = xtime(c4);
        let c6 = xtime(c5);
        let c7 = xtime(c6);
        let hi = build_nibble_table(c4, c5, c6, c7);
        Sc { lo, hi }
    }
    #[inline(always)]
    fn acc_zero() -> v128 {
        u8x16_splat(0)
    }
    #[inline(always)]
    fn madd(acc: &mut v128, a: v128, c: Sc) {
        let mask = u8x16_splat(0x0f);
        let a_lo = v128_and(a, mask);
        let a_hi = u8x16_shr(a, 4);
        let p = v128_xor(i8x16_swizzle(c.lo, a_lo), i8x16_swizzle(c.hi, a_hi));
        *acc = v128_xor(*acc, p);
    }
    #[inline(always)]
    fn reduce(acc: v128) -> v128 {
        acc
    }
    #[inline(always)]
    fn mul_u8(a: u8, b: u8) -> u8 {
        u8x16_extract_lane::<0>(Self::mul(Self::splat(a), Self::sc(b)))
    }
}
