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

//! Evaluation of a random linear combination of the MAYO public map on committed values.
//!
//! The public map takes values in R = GF(16)[z] / f(z), a field since f is irreducible, and whips
//! the K(K+1)/2 bilinear terms B_l by powers of z: P*(s) + L(s) = sum_l z^l B_l + L(s). Rather than
//! check all M components of P*(s) + L(s) = t, we check one random linear combination of them,
//! lambda(u) = pi(gamma u(beta)), where beta is a root of f in GF(2^256), gamma is a uniformly random
//! element of GF(2^256), and pi is a coordinate projection onto GF(2^128). If u != 0 in R then
//! u(beta) != 0, so gamma u(beta) is uniform and lambda(u) = 0 with probability 2^-128.
//!
//! The choice of lambda makes whipping cheap. GF(2^256) = GF(2^128)[beta] / q(beta), where q is an
//! irreducible quadratic factor of f over GF(2^128) (see `tools/gen_mayo_factor.py`). Write
//! u(beta) = U0(u) + U1(u) beta, where U0 and U1 are GF(2^128)-linear in the coefficients of u and
//! don't depend on the challenge. Then lambda(z^l u) = pi(gamma beta^l u(beta)) =
//! alpha_l U0(u) + delta_l U1(u) for two challenge-dependent scalars per label. So the public key is
//! preprocessed once into U0 and U1 of each of its monomials (see [`KeyTables`]), and the proof
//! needs 2K inner products per row instead of one combination per label and monomial.

use crate::dst::{Dst, Hash};
use crate::mayo::{K, LABELS, M, MONOMIALS, N, PublicKey, TARGET_BYTES, Target, label};
use crate::voleith::block::Block;
use crate::voleith::gf128::{Wide, embed4, mul};
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use std::sync::OnceLock;

// q(beta) = beta^2 + Q_C1 beta + Q_C0 divides f over GF(2^128).
const Q_C0: Block = Block::from_u128_const(0x94e98729ee55f438b4228d41ec33c15b);
const Q_C1: Block = Block::from_u128_const(0x25449eb809bd7540fe449fe253f76404);

/// x0 + x1 beta in GF(2^256) = GF(2^128)[beta] / q(beta).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ext(Block, Block);

impl Ext {
    fn mul_beta(self) -> Ext {
        Ext(mul(self.1, Q_C0), self.0 ^ mul(self.1, Q_C1))
    }
}

/// The powers beta^e = BETA_POW[e].0 + BETA_POW[e].1 beta (e < M), and lookup tables for
/// u(beta) of an m-vector u, one per byte (two elements of GF(16)).
struct Basis {
    pow: [Ext; M],
    tables: Vec<[Ext; 256]>,
}

fn basis() -> &'static Basis {
    static BASIS: OnceLock<Basis> = OnceLock::new();
    BASIS.get_or_init(|| {
        let mut pow = [Ext(Block::ZERO, Block::ZERO); M];
        pow[0] = Ext(embed4(1), Block::ZERO);
        for e in 1..M {
            pow[e] = pow[e - 1].mul_beta();
        }
        let term = |e: usize, n: u8| Ext(mul(embed4(n), pow[e].0), mul(embed4(n), pow[e].1));
        let tables = (0..TARGET_BYTES)
            .map(|j| {
                core::array::from_fn(|b| {
                    let (lo, hi) = (term(2 * j, b as u8 & 15), term(2 * j + 1, b as u8 >> 4));
                    Ext(lo.0 ^ hi.0, lo.1 ^ hi.1)
                })
            })
            .collect();
        Basis { pow, tables }
    })
}

/// u(beta) for a public, nibble-packed m-vector u.
fn eval_at_beta(u: &[u8; TARGET_BYTES]) -> [Block; 2] {
    let t = &basis().tables;
    let mut out = [Block::ZERO; 2];
    for (j, &b) in u.iter().enumerate() {
        out[0] ^= t[j][b as usize].0;
        out[1] ^= t[j][b as usize].1;
    }
    out
}

/// The public key, preprocessed for the circuit: u(beta) for the coefficients u of each monomial
/// x_a x_b (a <= b) of P, row by row, and of each column of Lambda.
pub struct KeyTables {
    p: Box<[[Block; 2]]>,
    lambda: Box<[[Block; 2]]>,
}

impl KeyTables {
    /// `for_each_monomial` must visit the monomials in row-major order.
    pub fn new(
        for_each_monomial: impl FnOnce(&mut dyn FnMut(usize, usize, &[u8; TARGET_BYTES])),
        lambda_col: impl Fn(usize) -> [u8; TARGET_BYTES],
    ) -> KeyTables {
        let mut p = Vec::with_capacity(MONOMIALS);
        let mut next = (0, 0);
        for_each_monomial(&mut |a, b, c| {
            assert_eq!((a, b), next);
            next = if b + 1 < N { (a, b + 1) } else { (a + 1, a + 1) };
            p.push(eval_at_beta(c));
        });
        assert_eq!(p.len(), MONOMIALS);
        let lambda = (0..N).map(|a| eval_at_beta(&lambda_col(a))).collect();
        KeyTables { p: p.into_boxed_slice(), lambda }
    }
}

/// The random linear combination lambda, derived from chal2.
pub struct Combination {
    /// lambda(z^l u) = alpha[l] U0(u) + delta[l] U1(u).
    alpha: [Block; LABELS],
    delta: [Block; LABELS],
    /// lambda(t) = sum_e target[e] t_e.
    target: [Block; M],
}

impl Combination {
    pub fn new(chal2: &[u8; QS_CHALLENGE_BYTES], dst: &Dst) -> Combination {
        let mut h = Hash::new(dst);
        h.update(chal2);
        let bytes: [u8; 32] = h.finalize();
        Combination::from_gamma(Block::load(&bytes[..16]), Block::load(&bytes[16..]))
    }

    fn from_gamma(g0: Block, g1: Block) -> Combination {
        let mut g = Ext(g0, g1);
        let mut alpha = [Block::ZERO; LABELS];
        let mut delta = [Block::ZERO; LABELS];
        for l in 0..LABELS {
            // pi((g0 + g1 beta)(U0 + U1 beta)) = g0 U0 + g1 Q_C0 U1, since beta^2 = Q_C1 beta + Q_C0.
            alpha[l] = g.0;
            delta[l] = mul(g.1, Q_C0);
            g = g.mul_beta();
        }
        let pow = &basis().pow;
        let target = core::array::from_fn(|e| mul(alpha[0], pow[e].0) ^ mul(delta[0], pow[e].1));
        Combination { alpha, delta, target }
    }

    /// The coefficient of element e of the target.
    pub fn coeff(&self, e: usize) -> Block {
        self.target[e]
    }

    /// lambda(t) for a public target.
    pub fn combine_target(&self, t: &Target) -> Block {
        let mut acc = Wide::zero();
        for e in 0..M {
            acc.add_mul(self.target[e], embed4(t[e / 2] >> (4 * (e % 2))));
        }
        acc.reduce()
    }
}

/// The committed preimage that starts at witness byte `wit_off`: element a of s_i is s[i N + a].
pub fn witness_preimage<Q: Qs>(q: &Q, wit_off: usize) -> [Q::Val<1>; K * N] {
    core::array::from_fn(|e| q.witness_nibble(2 * wit_off + e))
}

/// lambda(t) for the target whose bits are the first 8 TARGET_BYTES of `bits`.
pub fn qs_combine_target<Q: Qs, const D: usize>(q: &Q, bits: &[Q::Bit<D>], l: &Combination) -> Q::Val<D> {
    let mut acc = q.val_const::<D>(Block::ZERO);
    for e in 0..M {
        let nibble: [Q::Bit<D>; 4] = core::array::from_fn(|j| bits[4 * e + j]);
        acc = q.val_add(&acc, &q.val_scale(l.coeff(e), &q.combine4(&nibble)));
    }
    acc
}

/// lambda(P*(s) + L(s)).
pub fn qs_eval_combined_public_map<Q: Qs>(q: &Q, pk: &PublicKey, s: &[Q::Val<1>; K * N], l: &Combination) -> Q::Val<2> {
    let tables = pk.tables();
    let coeffs: [[[Block; 2]; K]; K] = core::array::from_fn(|i| {
        core::array::from_fn(|j| {
            let lab = label(i, j);
            [l.alpha[lab], l.delta[lab]]
        })
    });
    let zero = q.val_const::<1>(Block::ZERO);
    let mut y = q.val_const::<2>(Block::ZERO);
    let mut lin = zero;
    let mut off = 0;
    for a in 0..N {
        // R_j = sum_{b >= a} U(P_ab) s_j[b], so that the bilinear term of label (i, j) is
        // sum_a s_i[a] R_j[a] + s_j[a] R_i[a] (once if i = j).
        let row = &tables.p[off..off + N - a];
        off += N - a;
        let mut r = [[zero; 2]; K];
        for (db, u) in row.iter().enumerate() {
            for j in 0..K {
                let sj = &s[j * N + a + db];
                r[j][0] = q.val_add(&r[j][0], &q.val_scale(u[0], sj));
                r[j][1] = q.val_add(&r[j][1], &q.val_scale(u[1], sj));
            }
        }
        let lam = tables.lambda[a];
        for i in 0..K {
            let mut t = zero;
            for j in 0..K {
                t = q.val_add(&t, &q.val_scale(coeffs[i][j][0], &r[j][0]));
                t = q.val_add(&t, &q.val_scale(coeffs[i][j][1], &r[j][1]));
            }
            let si = &s[i * N + a];
            y = q.val_add(&y, &q.val_mul::<1, 1, 2>(si, &t));
            // L(s) = sum_i z^label(i, 0) Lambda s_i
            let c = mul(coeffs[i][0][0], lam[0]) ^ mul(coeffs[i][0][1], lam[1]);
            lin = q.val_add(&lin, &q.val_scale(c, si));
        }
    }
    q.val_add(&y, &q.val_lift::<1, 2>(&lin))
}

#[cfg(test)]
mod tests;
