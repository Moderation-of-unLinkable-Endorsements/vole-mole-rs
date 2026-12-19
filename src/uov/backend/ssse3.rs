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

//! SSSE3 backend: constant-time 4-bit `pshufb` GF(256) multiplication.

use super::Backend;
use core::arch::x86_64::*;

pub(crate) struct Ssse3;

/// Precomputed 4-bit GF(256) multiplication tables for a scalar `c`:
/// `lo[k] = c * k` and `hi[k] = c * (k << 4)` for `k in 0..16`.
#[derive(Clone, Copy)]
pub(crate) struct Sc {
    lo: __m128i,
    hi: __m128i,
}

/// Constant-time multiply-by-x in GF(256) (`x^8 + x^4 + x^3 + x + 1`) across all 16 lanes.
#[inline(always)]
unsafe fn xtime(v: __m128i) -> __m128i {
    unsafe {
        let shifted = _mm_add_epi8(v, v);
        let hi_mask = _mm_cmpgt_epi8(_mm_setzero_si128(), v);
        _mm_xor_si128(shifted, _mm_and_si128(hi_mask, _mm_set1_epi8(0x1b)))
    }
}

/// Build the 16-byte lookup table `[a0*b0 ^ a1*b1 ^ a2*b2 ^ a3*b3]` for 4-bit indices `0..16`.
#[inline(always)]
unsafe fn build_nibble_table(c0: __m128i, c1: __m128i, c2: __m128i, c3: __m128i) -> __m128i {
    unsafe {
        let m0 = _mm_setr_epi8(0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1, 0, -1);
        let m1 = _mm_setr_epi8(0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1);
        let m2 = _mm_setr_epi8(0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, -1, -1, -1, -1);
        let m3 = _mm_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1);
        let t01 = _mm_xor_si128(_mm_and_si128(c0, m0), _mm_and_si128(c1, m1));
        let t23 = _mm_xor_si128(_mm_and_si128(c2, m2), _mm_and_si128(c3, m3));
        _mm_xor_si128(t01, t23)
    }
}

impl Backend for Ssse3 {
    type Ch = __m128i;
    type Sc = Sc;
    type Acc = __m128i;

    #[inline(always)]
    fn zero() -> __m128i {
        unsafe { _mm_setzero_si128() }
    }
    #[inline(always)]
    fn splat(b: u8) -> __m128i {
        unsafe { _mm_set1_epi8(b as i8) }
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> __m128i {
        unsafe { _mm_loadu_si128(p.cast()) }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u8, v: __m128i) {
        unsafe { _mm_storeu_si128(p.cast(), v) }
    }
    #[inline(always)]
    fn xor(a: __m128i, b: __m128i) -> __m128i {
        unsafe { _mm_xor_si128(a, b) }
    }
    #[inline(always)]
    fn and(a: __m128i, b: __m128i) -> __m128i {
        unsafe { _mm_and_si128(a, b) }
    }
    #[inline(always)]
    fn sc(c: u8) -> Sc {
        unsafe {
            let c0 = _mm_set1_epi8(c as i8);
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
    }
    #[inline(always)]
    fn acc_zero() -> __m128i {
        unsafe { _mm_setzero_si128() }
    }
    #[inline(always)]
    fn madd(acc: &mut __m128i, a: __m128i, c: Sc) {
        unsafe {
            let mask = _mm_set1_epi8(0x0f);
            let a_lo = _mm_and_si128(a, mask);
            let a_hi = _mm_and_si128(_mm_srli_epi16::<4>(a), mask);
            let p = _mm_xor_si128(_mm_shuffle_epi8(c.lo, a_lo), _mm_shuffle_epi8(c.hi, a_hi));
            *acc = _mm_xor_si128(*acc, p);
        }
    }
    #[inline(always)]
    fn reduce(acc: __m128i) -> __m128i {
        acc
    }
    #[inline(always)]
    fn mul_u8(a: u8, b: u8) -> u8 {
        unsafe { _mm_cvtsi128_si32(Self::mul(Self::splat(a), Self::sc(b))) as u8 }
    }
}
