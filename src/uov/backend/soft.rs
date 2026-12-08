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

//! Portable backend: bitwise multiplication on pairs of u64 lanes.

use subtle::{Choice, ConditionallySelectable};

use super::Backend;

pub(crate) struct Soft;

const LO7: u64 = 0x7f7f_7f7f_7f7f_7f7f;
const ONES: u64 = 0x0101_0101_0101_0101;

#[inline(always)]
fn xtime(x: u64) -> u64 {
    let hi = (x >> 7) & ONES;
    ((x & LO7) << 1) ^ (hi << 4) ^ (hi << 3) ^ (hi << 1) ^ hi
}

impl Backend for Soft {
    type Ch = [u64; 2];
    type Sc = u8;
    type Acc = [u64; 2];

    #[inline(always)]
    fn zero() -> [u64; 2] {
        [0; 2]
    }
    #[inline(always)]
    fn splat(b: u8) -> [u64; 2] {
        [u64::from_ne_bytes([b; 8]); 2]
    }
    #[inline(always)]
    unsafe fn load(p: *const u8) -> [u64; 2] {
        let b = unsafe { p.cast::<[u8; 16]>().read_unaligned() };
        [u64::from_le_bytes(b[..8].try_into().unwrap()), u64::from_le_bytes(b[8..].try_into().unwrap())]
    }
    #[inline(always)]
    unsafe fn store(p: *mut u8, v: [u64; 2]) {
        let mut b = [0u8; 16];
        b[..8].copy_from_slice(&v[0].to_le_bytes());
        b[8..].copy_from_slice(&v[1].to_le_bytes());
        unsafe { p.cast::<[u8; 16]>().write_unaligned(b) };
    }
    #[inline(always)]
    fn xor(a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        [a[0] ^ b[0], a[1] ^ b[1]]
    }
    #[inline(always)]
    fn and(a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        [a[0] & b[0], a[1] & b[1]]
    }
    #[inline(always)]
    fn sc(c: u8) -> u8 {
        c
    }
    #[inline(always)]
    fn acc_zero() -> [u64; 2] {
        [0; 2]
    }
    #[inline(always)]
    fn madd(acc: &mut [u64; 2], a: [u64; 2], c: u8) {
        let mut x = a;
        for i in 0..8 {
            let bit = Choice::from((c >> i) & 1);
            acc[0] ^= u64::conditional_select(&0, &x[0], bit);
            acc[1] ^= u64::conditional_select(&0, &x[1], bit);
            x = [xtime(x[0]), xtime(x[1])];
        }
    }
    #[inline(always)]
    fn reduce(acc: [u64; 2]) -> [u64; 2] {
        acc
    }
    #[inline(always)]
    fn mul_u8(a: u8, b: u8) -> u8 {
        let mut r = 0u8;
        let mut a = a;
        for i in 0..8 {
            r ^= u8::conditional_select(&0, &a, Choice::from((b >> i) & 1));
            a = (a << 1) ^ u8::conditional_select(&0, &0x1b, Choice::from(a >> 7));
        }
        r
    }
}
