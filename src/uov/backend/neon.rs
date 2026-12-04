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

//! NEON backend: carry-less multiplication (PMULL.8) with lazy reduction.

use super::{Backend, R_HI, R_LO};
use core::arch::aarch64::*;

pub(crate) struct Neon;

/// Unreduced 16-bit products of the low and high halves of a chunk.
#[derive(Clone, Copy)]
pub(crate) struct Acc(uint16x8_t, uint16x8_t);

impl Backend for Neon {
    type Ch = uint8x16_t;
    type Sc = uint8x16_t;
    type Acc = Acc;

    #[inline(always)]
    fn zero() -> uint8x16_t {
        unsafe { vdupq_n_u8(0) }
    }
    #[inline(always)]
    fn splat(b: u8) -> uint8x16_t {
        unsafe { vdupq_n_u8(b) }
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> uint8x16_t {
        unsafe { vld1q_u8(p) }
    }
    #[inline(always)]
    unsafe fn store(p: *mut u8, v: uint8x16_t) {
        unsafe { vst1q_u8(p, v) }
    }
    #[inline(always)]
    fn xor(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
        unsafe { veorq_u8(a, b) }
    }
    #[inline(always)]
    fn and(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
        unsafe { vandq_u8(a, b) }
    }
    #[inline(always)]
    fn sc(c: u8) -> uint8x16_t {
        unsafe { vdupq_n_u8(c) }
    }
    #[inline(always)]
    fn acc_zero() -> Acc {
        unsafe { Acc(vdupq_n_u16(0), vdupq_n_u16(0)) }
    }
    #[inline(always)]
    fn madd(acc: &mut Acc, a: uint8x16_t, c: uint8x16_t) {
        unsafe {
            let pa = vreinterpretq_p8_u8(a);
            let pc = vreinterpretq_p8_u8(c);
            let lo = vmull_p8(vget_low_p8(pa), vget_low_p8(pc));
            let hi = vmull_high_p8(pa, pc);
            acc.0 = veorq_u16(acc.0, vreinterpretq_u16_p16(lo));
            acc.1 = veorq_u16(acc.1, vreinterpretq_u16_p16(hi));
        }
    }
    #[cfg(target_feature = "sha3")]
    #[inline(always)]
    fn madd2(acc: &mut Acc, a: uint8x16_t, c: uint8x16_t, b: uint8x16_t, d: uint8x16_t) {
        unsafe {
            let (pa, pc) = (vreinterpretq_p8_u8(a), vreinterpretq_p8_u8(c));
            let (pb, pd) = (vreinterpretq_p8_u8(b), vreinterpretq_p8_u8(d));
            let lo0 = vreinterpretq_u16_p16(vmull_p8(vget_low_p8(pa), vget_low_p8(pc)));
            let lo1 = vreinterpretq_u16_p16(vmull_p8(vget_low_p8(pb), vget_low_p8(pd)));
            let hi0 = vreinterpretq_u16_p16(vmull_high_p8(pa, pc));
            let hi1 = vreinterpretq_u16_p16(vmull_high_p8(pb, pd));
            acc.0 = veor3q_u16(acc.0, lo0, lo1);
            acc.1 = veor3q_u16(acc.1, hi0, hi1);
        }
    }
    #[inline(always)]
    fn reduce(acc: Acc) -> uint8x16_t {
        unsafe {
            let l = vreinterpretq_u8_u16(acc.0);
            let h = vreinterpretq_u8_u16(acc.1);
            let lo = vuzp1q_u8(l, h);
            let hi = vuzp2q_u8(l, h);
            let r_lo = vld1q_u8(R_LO.as_ptr());
            let r_hi = vld1q_u8(R_HI.as_ptr());
            let t0 = vqtbl1q_u8(r_lo, vandq_u8(hi, vdupq_n_u8(0x0f)));
            let t1 = vqtbl1q_u8(r_hi, vshrq_n_u8::<4>(hi));
            veorq_u8(lo, veorq_u8(t0, t1))
        }
    }
    #[inline(always)]
    fn mul_u8(a: u8, b: u8) -> u8 {
        unsafe { vgetq_lane_u8::<0>(Self::mul(vdupq_n_u8(a), vdupq_n_u8(b))) }
    }
}
