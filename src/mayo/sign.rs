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

//! Preimage derivation (the core of MAYO-C's `mayo_sign_signature_esk`, for a given target).

use super::*;
use crate::dst::mayo::PREIMAGE as PREIMAGE_DST;
use subtle::{ConditionallySelectable, ConstantTimeEq, ConstantTimeGreater};

const A_COLS: usize = K * O + 1;
/// Limbs per nibble-packed row of A.
const RL: usize = A_COLS.div_ceil(16);

/// All-ones if `c`, else zero.
fn mask64(c: subtle::Choice) -> u64 {
    u64::conditional_select(&0, &u64::MAX, c)
}

fn mask8(c: subtle::Choice) -> u8 {
    u8::conditional_select(&0, &0xff, c)
}

fn extract(row: &[u64; RL], col: usize) -> u8 {
    ((row[col / 16] >> (4 * (col % 16))) & 15) as u8
}

/// Put A in row echelon form with ones on the pivots, in constant time (MAYO-C's `EF`).
fn echelon_form(a: &mut [[u8; A_COLS]; M]) {
    let mut packed = [[0u64; RL]; M];
    for (p, row) in packed.iter_mut().zip(a.iter()) {
        for (c, &x) in row.iter().enumerate() {
            p[c / 16] |= (x as u64) << (4 * (c % 16));
        }
    }

    // The pivot row is secret, the pivot column is not.
    let mut pivot_row = 0u64;
    for pivot_col in 0..A_COLS {
        let lower = (pivot_col + M).saturating_sub(A_COLS);
        let upper = (M - 1).min(pivot_col);

        let mut pr = [0u64; RL];
        let mut pivot = 0u8;
        let mut pivot_is_zero = u64::MAX;
        for row in lower..=(M - 1).min(upper + 32) {
            let is_pivot_row = mask64((row as u64).ct_eq(&pivot_row));
            let below_pivot_row = mask64((row as u64).ct_gt(&pivot_row));
            for j in 0..RL {
                pr[j] ^= (is_pivot_row | (below_pivot_row & pivot_is_zero)) & packed[row][j];
            }
            pivot = extract(&pr, pivot_col);
            pivot_is_zero = mask64(pivot.ct_eq(&0));
        }

        let inv = gf16_inv(pivot);
        let pr2: [u64; RL] = core::array::from_fn(|j| limb_mul(pr[j], inv));

        for row in lower..=upper {
            let do_copy = mask64((row as u64).ct_eq(&pivot_row)) & !pivot_is_zero;
            for j in 0..RL {
                packed[row][j] = (!do_copy & packed[row][j]) | (do_copy & pr2[j]);
            }
        }

        for row in lower..M {
            let below = mask8((row as u64).ct_gt(&pivot_row));
            let elt = extract(&packed[row], pivot_col) & below;
            for j in 0..RL {
                packed[row][j] ^= limb_mul(pr2[j], elt);
            }
        }

        pivot_row += !pivot_is_zero & 1;
    }

    for (p, row) in packed.iter().zip(a.iter_mut()) {
        for (c, x) in row.iter_mut().enumerate() {
            *x = extract(p, c);
        }
    }
}

/// Sample a solution x of A x = y, with r as randomness, in constant time (MAYO-C's
/// `sample_solution`). The last column of `a` is overwritten. Returns None if A doesn't have full
/// rank, which isn't secret.
fn sample_solution(a: &mut [[u8; A_COLS]; M], y: &[u8; M], r: &[u8; K * O]) -> Option<[u8; K * O]> {
    // One spare entry, for the right-hand side column that back substitution may visit.
    let mut x = [0u8; K * O + 1];
    x[..K * O].copy_from_slice(r);
    for (row, &yi) in a.iter_mut().zip(y) {
        let mut ar = 0u8;
        for c in 0..K * O {
            ar ^= gf16_mul(row[c], r[c]);
        }
        row[K * O] = yi ^ ar;
    }

    echelon_form(a);

    let full_rank = a[M - 1][..K * O].iter().fold(0u8, |acc, &v| acc | v);
    if full_rank == 0 {
        return None;
    }

    // Back substitution. The column of the first nonzero entry of each row is secret.
    for row in (0..M).rev() {
        let mut finished = 0u8;
        let col_upper = (row + 32 / (M - row)).min(K * O);
        for col in row..=col_upper {
            let correct = !mask8(a[row][col].ct_eq(&0)) & !finished;
            let u = correct & a[row][A_COLS - 1];
            x[col] ^= u;
            for i in 0..row {
                a[i][A_COLS - 1] ^= gf16_mul(u, a[i][col]);
            }
            finished |= correct;
        }
    }
    Some(x[..K * O].try_into().unwrap())
}

pub(super) fn derive_preimage(sk: &SecretKey, pk: &PublicKey, target: &Target) -> Result<Preimage, Error> {
    // V || r <- H(target || sk_seed || DST || ctr)
    let mut prefix = Shake256::new();
    prefix.absorb(target);
    prefix.absorb(&sk.sk_seed);
    prefix.absorb(&PREIMAGE_DST);

    let p1 = &pk.p[..P1_VECS];
    let lambda = &pk.lambda;
    let t = mvec_from_bytes(target);

    // The parts of the linear term that don't depend on the vinegar: column c of Lambda_v O +
    // Lambda_o, the coefficients of x_i[c] in Lambda s_i.
    let mut lam_o = [[0u64; L]; O];
    for c in 0..O {
        lam_o[c] = lambda[V + c];
        for a in 0..V {
            mvec_mul_add(&mut lam_o[c], &lambda[a], sk.o[a * O + c]);
        }
    }

    for n_attempt in 0..MAX_ATTEMPT_VINEGAR {
        let mut h = prefix.clone();
        h.absorb(&[n_attempt as u8]);
        let mut buf = [0u8; K * V_BYTES + R_BYTES];
        h.finalize(&mut buf);
        let mut v = [[0u8; V]; K];
        for i in 0..K {
            decode(&buf[i * V_BYTES..], &mut v[i]);
        }
        let mut r = [0u8; K * O];
        decode(&buf[K * V_BYTES..], &mut r);

        // Pv = P1 v_j, with Lambda_v in column 0, so that VPV[i][0] picks up Lambda_v v_i.
        let mut pv = vec![[[0u64; L]; K]; V];
        let mut used = 0;
        for a in 0..V {
            let mut acc = [MAcc::ZERO; K];
            for b in a..V {
                for j in 0..K {
                    acc[j].mul_add(&p1[used], v[j][b]);
                }
                used += 1;
            }
            pv[a] = acc.map(|x| x.finish());
            mvec_add(&mut pv[a][0], &lambda[a]);
        }

        // VPV[i][j] = v_i^T P1 v_j and M_i = v_i^T L (with the linear term in M_0).
        let mut vpv_acc = [[MAcc::ZERO; K]; K];
        let mut m_acc = [[MAcc::ZERO; O]; K];
        for i in 0..K {
            for a in 0..V {
                let via = v[i][a];
                for j in 0..K {
                    vpv_acc[i][j].mul_add(&pv[a][j], via);
                }
                for c in 0..O {
                    m_acc[i][c].mul_add(&sk.l[a * O + c], via);
                }
            }
        }
        let vpv = vpv_acc.map(|row| row.map(|x| x.finish()));
        let mut m = m_acc.map(|row| row.map(|x| x.finish()));
        for c in 0..O {
            mvec_add(&mut m[0][c], &lam_o[c]);
        }

        // y = t - sum_l z^l (v_row^T P v_col + v_col^T P v_row)
        let mut y_vec = whip(|l| {
            let (row, col) = (WHIP_POS[2 * l] as usize, WHIP_POS[2 * l + 1] as usize);
            let mut w = vpv[row][col];
            if row != col {
                mvec_add(&mut w, &vpv[col][row]);
            }
            w
        });
        mvec_add(&mut y_vec, &t);

        // A: label l adds z^l M_col to the columns of x_row and, off the diagonal, z^l M_row to
        // the columns of x_col.
        let mut cols = [[0u64; L]; K * O];
        for l in 0..LABELS {
            let (row, col) = (WHIP_POS[2 * l] as usize, WHIP_POS[2 * l + 1] as usize);
            let pairs: &[(usize, usize)] = if row == col { &[(row, col)] } else { &[(row, col), (col, row)] };
            for &(at, src) in pairs {
                for c in 0..O {
                    let mut e = m[src][c];
                    for _ in 0..l {
                        mvec_mul_z(&mut e);
                    }
                    mvec_add(&mut cols[at * O + c], &e);
                }
            }
        }
        let mut a = [[0u8; A_COLS]; M];
        for (e, row) in a.iter_mut().enumerate() {
            for (c, col) in cols.iter().enumerate() {
                row[c] = mvec_nibble(col, e);
            }
        }
        let y: [u8; M] = core::array::from_fn(|e| mvec_nibble(&y_vec, e));

        // Rejection sampling: whether the system has full rank is not secret.
        let Some(x) = sample_solution(&mut a, &y, &r) else {
            continue;
        };

        // s_i = (v_i + O x_i, x_i)
        let mut s = [0u8; K * N];
        for i in 0..K {
            let si = &mut s[i * N..(i + 1) * N];
            for a in 0..V {
                let mut acc = v[i][a];
                for c in 0..O {
                    acc ^= gf16_mul(sk.o[a * O + c], x[i * O + c]);
                }
                si[a] = acc;
            }
            si[V..].copy_from_slice(&x[i * O..(i + 1) * O]);
        }
        let mut out = [0u8; PREIMAGE_BYTES];
        encode(&s, &mut out);
        return Ok(out);
    }
    Err(Error)
}
