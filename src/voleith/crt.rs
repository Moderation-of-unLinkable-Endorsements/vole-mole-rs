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

//! Linear maps used by the CRT VOLE masks, and the bit-matrix transpose.

use crate::voleith::block::Block;
use crate::voleith::params::N_MULT;

/// The constant matrices of the CRT VOLE masks for a parameter set (rows as little-endian words).
pub struct CrtTables {
    /// The moduli of the small VOLEs.
    pub m_i: &'static [u64],
    /// Barrett constants for `m_i`.
    pub div_x64_by_m_i: &'static [u64],
    pub m_tree: [u8; 16],
    /// DELTA_BITS x 128.
    pub w_crt_rows: &'static [[u64; 2]],
    /// DELTA_BITS x 128.
    pub w_tree_rows: &'static [[u64; 2]],
    /// N_MULT x 128.
    pub w_gate_rows: &'static [[u64; 2]],
    /// 128 x N_MULT.
    pub f_rows: &'static [[u64; 5]],
    /// DELTA_BITS x N_MULT.
    pub g_rows: &'static [[u64; 5]],
}

/// The CRT tables of a parameter set, with lookup tables for applying them.
pub struct Crt {
    pub tables: &'static CrtTables,
    pub w_crt: RowLift,
    pub w_tree: RowLift,
    pub w_gate: RowLift,
    /// `g_index[g][j]`: bits 8g..8g+8 of column j of G.
    g_index: Vec<[u8; N_MULT]>,
}

impl Crt {
    pub fn new(tables: &'static CrtTables) -> Crt {
        let mut g_index = vec![[0u8; N_MULT]; tables.g_rows.len().div_ceil(8)];
        for (i, row) in tables.g_rows.iter().enumerate() {
            for j in 0..N_MULT {
                if (row[j / 64] >> (j % 64)) & 1 == 1 {
                    g_index[i / 8][j] |= 1 << (i % 8);
                }
            }
        }
        Crt {
            tables,
            w_crt: RowLift::new(tables.w_crt_rows),
            w_tree: RowLift::new(tables.w_tree_rows),
            w_gate: RowLift::new(tables.w_gate_rows),
            g_index,
        }
    }

    pub fn f_lift(&self, x: Block) -> [u64; 5] {
        row_lift_320(x, self.tables.f_rows)
    }

    pub fn g_lift(&self, x: Block) -> [u64; 5] {
        row_lift_320(x, self.tables.g_rows)
    }

    /// The gate labels: `out[j] = Σ_i G[i][j] · cols[i]` over the first DELTA_BITS columns.
    pub fn g_lift_columns(&self, cols: &[Block]) -> [Block; N_MULT] {
        let delta_bits = self.tables.g_rows.len();
        let mut out = [Block::ZERO; N_MULT];
        for (g, idx) in self.g_index.iter().enumerate() {
            let cols = &cols[8 * g..delta_bits.min(8 * g + 8)];
            let mut t = [Block::ZERO; 256];
            for b in 1..1usize << cols.len() {
                let j = b.trailing_zeros() as usize;
                t[b] = t[b & (b - 1)] ^ cols[j];
            }
            for j in 0..N_MULT {
                out[j] ^= t[idx[j] as usize];
            }
        }
        out
    }
}

/// Row-vector times matrix, with a 256-entry lookup table per input byte.
pub struct RowLift {
    tables: Vec<[Block; 256]>,
}

impl RowLift {
    fn new(rows: &[[u64; 2]]) -> RowLift {
        let tables = rows
            .chunks(8)
            .map(|g| {
                let mut t = [Block::ZERO; 256];
                for b in 1..256usize {
                    let j = b.trailing_zeros() as usize;
                    t[b] = t[b & (b - 1)] ^ g.get(j).map_or(Block::ZERO, |r| Block::from_u64(r[0], r[1]));
                }
                t
            })
            .collect();
        RowLift { tables }
    }

    /// Multiply the row given by its little-endian bytes (at least one byte per table). Bits
    /// beyond the number of rows of the matrix are ignored.
    #[inline(always)]
    pub fn apply(&self, row: &[u8]) -> Block {
        let mut acc = Block::ZERO;
        for (t, &b) in self.tables.iter().zip(row) {
            acc ^= t[b as usize];
        }
        acc
    }

    #[inline(always)]
    pub fn apply_block(&self, row: Block) -> Block {
        self.apply(&row.to_bytes())
    }
}

/// The 320-bit row `x · M` for a matrix with 320-bit rows, `x` given by its first `rows.len()` bits.
fn row_lift_320(x: Block, rows: &[[u64; 5]]) -> [u64; 5] {
    let mut out = [0u64; 5];
    for (j, r) in rows.iter().enumerate() {
        let m = 0u64.wrapping_sub(x.bit(j));
        for w in 0..5 {
            out[w] ^= m & r[w];
        }
    }
    out
}

/// Transpose a 128x128 bit matrix: bit c of a[r] moves to bit r of a[c].
pub fn transpose128(a: &mut [u128; 128]) {
    let mut j = 64;
    let mut m: u128 = u64::MAX as u128;
    while j != 0 {
        let mut k = 0;
        while k < 128 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k] ^= t << j;
            a[k + j] ^= t;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Transpose 128 columns of `cb` blocks each (column-major) into `128 * cb` rows.
pub fn transpose_columns(cols: &[Block], cb: usize) -> Vec<Block> {
    let mut rows = crate::voleith::block::zeroed(128 * cb);
    let mut a = [0u128; 128];
    for b in 0..cb {
        for c in 0..128 {
            a[c] = cols[c * cb + b].to_u128();
        }
        transpose128(&mut a);
        for r in 0..128 {
            rows[128 * b + r] = Block::from_u128(a[r]);
        }
    }
    rows
}

/// `x mod q` by Barrett reduction, as in faest-arch-opt.
#[inline(always)]
pub fn barrett_reduce(x: u64, q: u64, x64_div_q: u64) -> u64 {
    let xb = Block::from_u64(x, 0);
    let t = Block::clmul_ll(xb, Block::from_u64(x64_div_q, 0));
    x ^ Block::clmul_hl(t, Block::from_u64(q, 0)).lo()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::voleith::params::{Em128f, Em128s, ParamSet};

    #[test]
    fn transpose_matches_naive() {
        let mut a = [0u128; 128];
        let mut x = 0x0123456789abcdef_fedcba9876543210u128;
        for v in a.iter_mut() {
            x = x.wrapping_mul(0x2545f4914f6cdd1d_9e3779b97f4a7c15).wrapping_add(7);
            *v = x;
        }
        let orig = a;
        transpose128(&mut a);
        for r in 0..128 {
            for c in 0..128 {
                assert_eq!((a[c] >> r) & 1, (orig[r] >> c) & 1);
            }
        }
    }

    fn lifts_agree<P: ParamSet>() {
        let crt = P::crt();
        // Row lift by table equals bitwise row lift, ignoring bits beyond DELTA_BITS.
        let x = Block::from_u64(0x1234_5678_9abc_def0, 0xffff_ee00_1122_3344);
        let mut want = Block::ZERO;
        for (j, r) in crt.tables.w_crt_rows.iter().enumerate() {
            if x.bit(j) == 1 {
                want ^= Block::from_u64(r[0], r[1]);
            }
        }
        assert_eq!(crt.w_crt.apply_block(x), want);

        // Column lift of G is the transpose of the row lifts.
        let cols: Vec<Block> = (0..P::DELTA_BITS as u64).map(|i| Block::from_u64(i * 0x9e37_79b9, !i << 3)).collect();
        let out = crt.g_lift_columns(&cols);
        for r in [0usize, 5, 64, 127] {
            let mut row = 0u128;
            for (i, c) in cols.iter().enumerate() {
                row |= (c.bit(r) as u128) << i;
            }
            let lifted = crt.g_lift(Block::from_u128(row));
            for j in 0..N_MULT {
                assert_eq!(out[j].bit(r), (lifted[j / 64] >> (j % 64)) & 1);
            }
        }
    }

    #[test]
    fn lifts_agree_128f() {
        lifts_agree::<Em128f>();
    }

    #[test]
    fn lifts_agree_128s() {
        lifts_agree::<Em128s>();
    }
}
