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

//! AES-128 and its QuickSilver arithmetization, following FAEST v3 (`faest-arch-opt`).
//!
//! The key schedule uses the witness layout of FAEST's `owf_proof_key_sched.inc`: the AES key
//! followed by the first word of each of the ten expanded round keys. The remaining round-key
//! words are linear combinations, and the S-box relations for the ten witness words are checked
//! with inverse constraints.
//!
//! Each encrypted block commits four intermediate states (the states after SubBytes and ShiftRows
//! of rounds 2, 4, 6, and 8). Forward and backward round evaluations meet in the middle, as in
//! `owf_proof_enc_v3.inc`. S-boxes are evaluated with the degree-7 conjugate/ζ construction of
//! `owf_proof_tools.hpp`.

use crate::voleith::block::Block;
use crate::voleith::gf128::embed8;
use crate::voleith::qs::Qs;

const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// Coefficients of FAEST's degree-7 AES S-box polynomial in the Frobenius conjugates of x.
const ZETA: [u8; 9] = [0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f, 0x63];

const fn gf_mul_plain(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0u8;
    let mut i = 0;
    while i < 8 {
        if b & 1 != 0 {
            r ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= 0x1b;
        }
        b >>= 1;
        i += 1;
    }
    r
}

const fn gf_pow_plain(mut a: u8, mut e: u16) -> u8 {
    let mut r = 1u8;
    while e > 0 {
        if e & 1 != 0 {
            r = gf_mul_plain(r, a);
        }
        a = gf_mul_plain(a, a);
        e >>= 1;
    }
    r
}

const fn sbox_plain(x: u8) -> u8 {
    let y = gf_pow_plain(x, 254);
    let mut r = y;
    r ^= y.rotate_left(1);
    r ^= y.rotate_left(2);
    r ^= y.rotate_left(3);
    r ^= y.rotate_left(4);
    r ^ 0x63
}

const SBOX: [u8; 256] = {
    let mut t = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        t[i] = sbox_plain(i as u8);
        i += 1;
    }
    t
};

pub(super) fn expand_key(key: &[u8; 16]) -> [[u8; 16]; 10] {
    let mut w = [[0u8; 4]; 44];
    for i in 0..4 {
        w[i].copy_from_slice(&key[4 * i..4 * i + 4]);
    }
    for i in 4..44 {
        let mut temp = w[i - 1];
        if i % 4 == 0 {
            temp = [temp[1], temp[2], temp[3], temp[0]];
            for b in &mut temp {
                *b = SBOX[*b as usize];
            }
            temp[0] ^= RCON[i / 4 - 1];
        }
        for j in 0..4 {
            w[i][j] = w[i - 4][j] ^ temp[j];
        }
    }
    let mut rks = [[0u8; 16]; 10];
    for (r, rk) in rks.iter_mut().enumerate() {
        for j in 0..4 {
            rk[4 * j..4 * j + 4].copy_from_slice(&w[4 * (r + 1) + j]);
        }
    }
    rks
}

fn shift_rows_byte(s: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for c in 0..4 {
        for r in 0..4 {
            out[4 * c + r] = s[4 * ((c + r) % 4) + r];
        }
    }
    out
}

fn xtime(x: u8) -> u8 {
    (x << 1) ^ if x & 0x80 != 0 { 0x1b } else { 0 }
}

fn mix_columns_byte(s: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for c in 0..4 {
        let a = [s[4 * c], s[4 * c + 1], s[4 * c + 2], s[4 * c + 3]];
        out[4 * c] = xtime(a[0]) ^ (xtime(a[1]) ^ a[1]) ^ a[2] ^ a[3];
        out[4 * c + 1] = a[0] ^ xtime(a[1]) ^ (xtime(a[2]) ^ a[2]) ^ a[3];
        out[4 * c + 2] = a[0] ^ a[1] ^ xtime(a[2]) ^ (xtime(a[3]) ^ a[3]);
        out[4 * c + 3] = (xtime(a[0]) ^ a[0]) ^ a[1] ^ a[2] ^ xtime(a[3]);
    }
    out
}

/// Encrypt `block` with the expanded round keys, returning the states after SubBytes+ShiftRows of
/// rounds 2, 4, 6, and 8 (the FAEST v3 witness) and the ciphertext.
pub(super) fn encrypt_with_middle_states(
    key: &[u8; 16],
    block: &[u8; 16],
    rks: &[[u8; 16]; 10],
) -> ([[u8; 16]; 4], [u8; 16]) {
    let mut state = [0u8; 16];
    for i in 0..16 {
        state[i] = block[i] ^ key[i];
    }
    let mut middles = [[0u8; 16]; 4];
    let mut next_middle = 0;
    for (round, rk) in rks.iter().enumerate() {
        for b in &mut state {
            *b = SBOX[*b as usize];
        }
        state = shift_rows_byte(&state);
        if round % 2 == 1 && round < 9 {
            middles[next_middle] = state;
            next_middle += 1;
        }
        if round < 9 {
            state = mix_columns_byte(&state);
        }
        for i in 0..16 {
            state[i] ^= rk[i];
        }
    }
    debug_assert_eq!(next_middle, 4);
    (middles, state)
}

/// Encrypt a single block with the `aes` crate, used to cross-check the reference round functions.
#[cfg(test)]
pub(super) fn encrypt_reference(key: &[u8; 16], block: &[u8; 16]) -> [u8; 16] {
    use aes::Aes128;
    use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
    let cipher = Aes128::new(&Array::from(*key));
    let mut b = Array::from(*block);
    cipher.encrypt_block(&mut b);
    b.0
}

/// The state after SubBytes+ShiftRows of rounds 2, 4, 6, and 8 is committed in the witness.
pub(super) const MIDDLE_STATES_BYTES: usize = 4 * 16;

fn square_8_bits<Q: Qs>(q: &Q, x: &[Q::Bit<1>; 8]) -> [Q::Bit<1>; 8] {
    let mut y = [q.bit_const::<1>(false); 8];
    y[7] = q.bit_add(&x[6], &x[7]);
    y[0] = q.bit_add(&q.bit_add(&x[0], &x[4]), &x[6]);
    y[1] = q.bit_add(&x[4], &y[7]);
    y[2] = q.bit_add(&x[1], &x[5]);
    y[3] = q.bit_add(&q.bit_add(&x[4], &x[5]), &y[7]);
    y[4] = q.bit_add(&q.bit_add(&x[2], &x[4]), &x[7]);
    y[5] = q.bit_add(&x[5], &x[6]);
    y[6] = q.bit_add(&x[3], &x[5]);
    y
}

fn gf256_conjugates<Q: Qs>(q: &Q, x: &[Q::Bit<1>; 8]) -> [Q::Val<1>; 8] {
    let mut y = [q.val_const::<1>(Block::ZERO); 8];
    y[0] = q.combine8::<1>(x);
    let mut t0 = square_8_bits(q, x);
    let mut t1 = [q.bit_const::<1>(false); 8];
    for i in 0..7 {
        if i % 2 == 0 {
            y[i + 1] = q.combine8::<1>(&t0);
            t1 = square_8_bits(q, &t0);
        } else {
            y[i + 1] = q.combine8::<1>(&t1);
            t0 = square_8_bits(q, &t1);
        }
    }
    y
}

fn forward_sbox<Q: Qs>(q: &Q, x: &[Q::Bit<1>; 8]) -> Q::Val<7> {
    let conj = gf256_conjugates(q, x);

    let p1: [Q::Val<2>; 4] = core::array::from_fn(|i| q.val_mul::<1, 1, 2>(&conj[2 * i], &conj[2 * i + 1]));
    let f1: [Q::Val<1>; 4] = core::array::from_fn(|i| {
        let a = q.val_scale(embed8(ZETA[2 * i]), &conj[2 * i + 1]);
        let b = q.val_scale(embed8(ZETA[2 * i + 1]), &conj[2 * i]);
        q.val_add(&a, &b)
    });

    let p2: [Q::Val<4>; 2] = core::array::from_fn(|i| q.val_mul::<2, 2, 4>(&p1[2 * i], &p1[2 * i + 1]));
    let f2: [Q::Val<3>; 2] = core::array::from_fn(|i| {
        let a = q.val_mul::<1, 2, 3>(&f1[2 * i], &p1[2 * i + 1]);
        let b = q.val_mul::<1, 2, 3>(&f1[2 * i + 1], &p1[2 * i]);
        q.val_add(&a, &b)
    });

    let a = q.val_mul::<3, 4, 7>(&f2[0], &p2[1]);
    let b = q.val_mul::<3, 4, 7>(&f2[1], &p2[0]);
    q.val_add(&q.val_add(&a, &b), &q.val_const::<7>(embed8(ZETA[8])))
}

fn inverse_map<Q: Qs>(q: &Q, x: &[Q::Bit<1>; 8]) -> Q::Val<7> {
    let c = gf256_conjugates(q, x);
    let p2 = q.val_mul::<1, 1, 2>(&c[1], &c[2]);
    let p3 = q.val_mul::<2, 1, 3>(&p2, &c[3]);
    let p4 = q.val_mul::<3, 1, 4>(&p3, &c[4]);
    let p5 = q.val_mul::<4, 1, 5>(&p4, &c[5]);
    let p6 = q.val_mul::<5, 1, 6>(&p5, &c[6]);
    q.val_mul::<6, 1, 7>(&p6, &c[7])
}

fn shift_rows_bytes<T: Copy>(s: &[T; 16]) -> [T; 16] {
    core::array::from_fn(|i| {
        let (c, r) = (i / 4, i % 4);
        s[4 * ((c + r) % 4) + r]
    })
}

fn mix_columns_add_round_key<Q: Qs>(q: &Q, state: &mut [Q::Val<7>; 16], rk: &[Q::Val<1>]) {
    let c_two = embed8(2);
    let c_three = embed8(3);
    for col in 0..4 {
        let a: [Q::Val<7>; 4] = core::array::from_fn(|row| state[4 * col + row]);
        for row in 0..4 {
            let t2 = q.val_scale(c_two, &a[row]);
            let t3 = q.val_scale(c_three, &a[(row + 1) % 4]);
            let rk7 = q.val_lift::<1, 7>(&rk[4 * col + row]);
            let x = q.val_add(&t2, &t3);
            let x = q.val_add(&x, &a[(row + 2) % 4]);
            let x = q.val_add(&x, &a[(row + 3) % 4]);
            state[4 * col + row] = q.val_add(&x, &rk7);
        }
    }
}

fn bitwise_xtime<Q: Qs>(q: &Q, a: &[Q::Bit<1>; 8]) -> [Q::Bit<1>; 8] {
    let mut b = [q.bit_const::<1>(false); 8];
    b[0] = a[7];
    b[1] = q.bit_add(&a[0], &a[7]);
    b[2] = a[1];
    b[3] = q.bit_add(&a[2], &a[7]);
    b[4] = q.bit_add(&a[3], &a[7]);
    b[5] = a[4];
    b[6] = a[5];
    b[7] = a[6];
    b
}

fn bitwise_inverse_shift_rows_and_sbox_affine<Q: Qs>(q: &Q, inp: &[[Q::Bit<1>; 8]; 16]) -> [[Q::Bit<1>; 8]; 16] {
    let zero = q.bit_const::<1>(false);
    let mut out = [[zero; 8]; 16];
    for col in 0..4 {
        for row in 0..4 {
            let in_index = 4 * col + row;
            // shift_rows_perm(row, col) = 4 * ((col + row) % 4) + row.
            let out_index = 4 * ((col + row) % 4) + row;
            let x = &inp[in_index];
            for bit in 0..8 {
                let mut b = q.bit_add(&x[(bit + 7) % 8], &x[(bit + 5) % 8]);
                b = q.bit_add(&b, &x[(bit + 2) % 8]);
                if bit == 0 || bit == 2 {
                    b = q.bit_add_one(&b);
                }
                out[out_index][bit] = b;
            }
        }
    }
    out
}

fn bitwise_mix_columns_add_round_key<Q: Qs>(q: &Q, state: &mut [[Q::Bit<1>; 8]; 16], rk: &[[Q::Bit<1>; 8]]) {
    for col in 0..4 {
        let a: [[Q::Bit<1>; 8]; 4] = core::array::from_fn(|row| state[4 * col + row]);
        let b: [[Q::Bit<1>; 8]; 4] = core::array::from_fn(|row| bitwise_xtime(q, &a[row]));
        for bit in 0..8 {
            let mut w0 = q.bit_add(&rk[4 * col][bit], &b[0][bit]);
            w0 = q.bit_add(&w0, &a[3][bit]);
            w0 = q.bit_add(&w0, &a[2][bit]);
            w0 = q.bit_add(&w0, &b[1][bit]);
            w0 = q.bit_add(&w0, &a[1][bit]);
            state[4 * col][bit] = w0;

            let mut w1 = q.bit_add(&rk[4 * col + 1][bit], &b[1][bit]);
            w1 = q.bit_add(&w1, &a[0][bit]);
            w1 = q.bit_add(&w1, &a[3][bit]);
            w1 = q.bit_add(&w1, &b[2][bit]);
            w1 = q.bit_add(&w1, &a[2][bit]);
            state[4 * col + 1][bit] = w1;

            let mut w2 = q.bit_add(&rk[4 * col + 2][bit], &b[2][bit]);
            w2 = q.bit_add(&w2, &a[1][bit]);
            w2 = q.bit_add(&w2, &a[0][bit]);
            w2 = q.bit_add(&w2, &b[3][bit]);
            w2 = q.bit_add(&w2, &a[3][bit]);
            state[4 * col + 2][bit] = w2;

            let mut w3 = q.bit_add(&rk[4 * col + 3][bit], &b[3][bit]);
            w3 = q.bit_add(&w3, &a[2][bit]);
            w3 = q.bit_add(&w3, &a[1][bit]);
            w3 = q.bit_add(&w3, &b[0][bit]);
            w3 = q.bit_add(&w3, &a[0][bit]);
            state[4 * col + 3][bit] = w3;
        }
    }
}

fn witness_byte_bits<Q: Qs>(q: &Q, off: usize) -> [Q::Bit<1>; 8] {
    core::array::from_fn(|j| q.witness_bit(8 * off + j))
}

fn const_byte_bits<Q: Qs>(q: &Q, b: u8) -> [Q::Bit<1>; 8] {
    core::array::from_fn(|j| q.bit_const::<1>((b >> j) & 1 == 1))
}

fn xor_byte_bits<Q: Qs>(q: &Q, a: &[Q::Bit<1>; 8], b: &[Q::Bit<1>; 8]) -> [Q::Bit<1>; 8] {
    core::array::from_fn(|j| q.bit_add(&a[j], &b[j]))
}

/// Constrain the FAEST v3 AES-128 key schedule and return all 11 round keys in bit and GF(256)
/// form.
pub(super) fn add_key_schedule_constraints<Q: Qs>(
    q: &mut Q,
    key_off: usize,
    sched_off: usize,
) -> (Vec<[Q::Bit<1>; 8]>, Vec<Q::Val<1>>) {
    let mut words: Vec<[Q::Bit<1>; 32]> = Vec::with_capacity(44);
    for word_index in 0..4 {
        let mut word = [q.bit_const::<1>(false); 32];
        for b in 0..4 {
            let byte = witness_byte_bits(q, key_off + 4 * word_index + b);
            for bit in 0..8 {
                word[8 * b + bit] = byte[bit];
            }
        }
        words.push(word);
    }
    for word_index in 4..44 {
        let mut word = [q.bit_const::<1>(false); 32];
        if word_index % 4 == 0 {
            let byte_off = sched_off + (word_index / 4 - 1) * 4;
            for b in 0..4 {
                let byte = witness_byte_bits(q, byte_off + b);
                for bit in 0..8 {
                    word[8 * b + bit] = byte[bit];
                }
            }
        } else {
            for bit in 0..32 {
                word[bit] = q.bit_add(&words[word_index - 4][bit], &words[word_index - 1][bit]);
            }
        }
        words.push(word);
    }

    let mut key_bits: Vec<[Q::Bit<1>; 8]> = Vec::with_capacity(11 * 16);
    for round in 0..11 {
        for byte in 0..16 {
            let word_index = round * 4 + byte / 4;
            let b = byte % 4;
            key_bits.push(core::array::from_fn(|bit| words[word_index][8 * b + bit]));
        }
    }
    let key_bytes: Vec<Q::Val<1>> = key_bits.iter().map(|bits| q.combine8::<1>(bits)).collect();

    // Recover the inverse-affine S-box outputs from the ten witness words and check the key
    // schedule inversion relations.
    let mut inv_bits: Vec<[Q::Bit<1>; 8]> = Vec::with_capacity(40);
    for sbox_j in 0..40 {
        let wit = witness_byte_bits(q, sched_off + sbox_j);
        let rk_byte = &key_bits[(sbox_j / 4) * 16 + (sbox_j % 4)];
        let mut sbox_out: [Q::Bit<1>; 8] = core::array::from_fn(|bit| q.bit_add(&wit[bit], &rk_byte[bit]));
        if sbox_j % 4 == 0 {
            let rcon = RCON[sbox_j / 4];
            for (bit, v) in sbox_out.iter_mut().enumerate() {
                if (rcon >> bit) & 1 == 1 {
                    *v = q.bit_add_one(v);
                }
            }
        }
        let zero = q.bit_const::<1>(false);
        let mut inv = [zero; 8];
        for i in 0..8 {
            inv[(i + 1) % 8] = sbox_out[i];
        }
        for i in 0..8 {
            let idx = (i + 3) % 8;
            inv[idx] = q.bit_add(&inv[idx], &sbox_out[i]);
        }
        for i in 0..8 {
            let idx = (i + 6) % 8;
            inv[idx] = q.bit_add(&inv[idx], &sbox_out[i]);
        }
        inv[0] = q.bit_add_one(&inv[0]);
        inv[2] = q.bit_add_one(&inv[2]);
        inv_bits.push(inv);
    }
    let inv_vals: Vec<Q::Val<1>> = inv_bits.iter().map(|bits| q.combine8::<1>(bits)).collect();

    for word_j in 0..10 {
        let i_wd = 12 + 16 * word_j;
        let lhss: [Q::Val<1>; 4] = core::array::from_fn(|row| key_bytes[i_wd + (row + 1) % 4]);
        let rhss: [Q::Val<1>; 4] = core::array::from_fn(|row| inv_vals[4 * word_j + row]);
        for row in 0..4 {
            let x = lhss[row];
            let y = rhss[row];
            // x * y = 1, or x = y = 0 (the AES S-box maps zero to 0x63).
            let x2 = q.val_mul::<1, 1, 2>(&x, &x);
            let x2y = q.val_mul::<2, 1, 3>(&x2, &y);
            let x_lift = q.val_lift::<1, 3>(&x);
            q.add_constraint::<3>(&q.val_add(&x2y, &x_lift));

            let y2 = q.val_mul::<1, 1, 2>(&y, &y);
            let y2x = q.val_mul::<2, 1, 3>(&y2, &x);
            let y_lift = q.val_lift::<1, 3>(&y);
            q.add_constraint::<3>(&q.val_add(&y2x, &y_lift));
        }
    }

    (key_bits, key_bytes)
}

/// Constrain AES-128 encryption of `plaintext` to `ciphertext` using FAEST v3's meet-in-the-middle
/// circuit. `witness_off` is the byte offset of the four committed middle states.
pub(super) fn add_aes_constraints<Q: Qs>(
    q: &mut Q,
    key_bits: &[[Q::Bit<1>; 8]],
    round_key_bytes: &[Q::Val<1>],
    witness_off: usize,
    plaintext: &[u8; 16],
    ciphertext: &[u8; 16],
) {
    let mut state: [[Q::Bit<1>; 8]; 16] = core::array::from_fn(|i| {
        let p = const_byte_bits(q, plaintext[i]);
        xor_byte_bits(q, &p, &key_bits[i])
    });

    for r in 0..5 {
        // Forward round 2r + 1.
        let mut fwd: [Q::Val<7>; 16] = core::array::from_fn(|i| forward_sbox(q, &state[i]));
        fwd = shift_rows_bytes(&fwd);
        mix_columns_add_round_key(q, &mut fwd, &round_key_bytes[(2 * r + 1) * 16..(2 * r + 2) * 16]);

        // Backward side: the committed middle state after SubBytes+ShiftRows of round 2r + 2,
        // or the final-round state recovered from the ciphertext on the last iteration.
        if r == 4 {
            state = core::array::from_fn(|i| {
                let c = const_byte_bits(q, ciphertext[i]);
                xor_byte_bits(q, &c, &key_bits[10 * 16 + i])
            });
        } else {
            state = core::array::from_fn(|i| witness_byte_bits(q, witness_off + r * 16 + i));
        }

        let inv_affine = bitwise_inverse_shift_rows_and_sbox_affine(q, &state);
        let bwd: [Q::Val<7>; 16] = core::array::from_fn(|i| inverse_map(q, &inv_affine[i]));
        for i in 0..16 {
            q.add_constraint::<7>(&q.val_add(&fwd[i], &bwd[i]));
        }

        if r != 4 {
            bitwise_mix_columns_add_round_key(q, &mut state, &key_bits[(2 * r + 2) * 16..(2 * r + 3) * 16]);
        }
    }
}
