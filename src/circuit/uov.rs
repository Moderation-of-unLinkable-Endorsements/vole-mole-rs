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

//! Evaluation of a random linear combination of the UOV public map on committed values.

use crate::dst::{Dst, Hash};
use crate::uov::{M, N, PublicKey, fold_monomials};
use crate::voleith::block::Block;
use crate::voleith::gf128::{EMBED_BASIS, mul};
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::{Qs, Val};

/// sum_k l[k] * a[k], with l derived from chal2.
pub struct Combination {
    l: [Block; M],
    tables: Vec<[Block; 256]>,
}

impl Combination {
    pub fn new(chal2: &[u8; QS_CHALLENGE_BYTES], domain: &Dst) -> Combination {
        let mut h = Hash::new(domain);
        h.update(chal2);
        let bytes: [u8; 16 * M] = h.finalize();
        Combination::from_coeffs(core::array::from_fn(|k| Block::load(&bytes[16 * k..])))
    }

    pub fn from_coeffs(l: [Block; M]) -> Combination {
        let tables = l
            .iter()
            .map(|&lk| {
                let mut t = [Block::ZERO; 256];
                for b in 0..8 {
                    let p = mul(lk, EMBED_BASIS[b]);
                    let bit = 1 << b;
                    for a in 0..bit {
                        t[a | bit] = t[a] ^ p;
                    }
                }
                t
            })
            .collect();
        Combination { l, tables }
    }

    pub fn coeff(&self, k: usize) -> Block {
        self.l[k]
    }

    #[inline(always)]
    pub fn combine(&self, a: &[u8; M]) -> Block {
        let mut out = self.tables[0][a[0] as usize];
        for k in 1..M {
            out ^= self.tables[k][a[k] as usize];
        }
        out
    }
}

/// sum_k l[k] * P(s)[k], evaluated as sum_i s_i (sum_{j >= i} c_ij s_j).
pub fn qs_eval_combined_public_map<Q: Qs>(q: &Q, pk: &PublicKey, s: &[Val<Q, 1>; N], l: &Combination) -> Val<Q, 2> {
    let zero = q.val_const::<1>(Block::ZERO);
    let y = q.val_const::<2>(Block::ZERO);
    let (y, row, cur) = fold_monomials(pk.expanded(), (y, zero, 0usize), |(mut y, mut row, mut cur), i, j, coeffs| {
        if i != cur {
            y = q.val_add(&y, &q.val_mul::<1, 1, 2>(&s[cur], &row));
            row = zero;
            cur = i;
        }
        row = q.val_add(&row, &q.val_scale(l.combine(coeffs), &s[j]));
        (y, row, cur)
    });
    q.val_add(&y, &q.val_mul::<1, 1, 2>(&s[cur], &row))
}
