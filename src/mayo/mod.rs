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

//! MAYO_2 of the NIST Round 3 specification (n = 86, m = 64, o = 13, k = 5).
//!
//! A port of the parts of MAYO-C used by this crate: key generation from a seed, public key
//! expansion, preimage derivation, and constant-time evaluation of the public map. Key generation
//! and public key expansion are byte-identical to MAYO-C.
//!
//! The public map is the whipped map of Round 3 plus its linear term, P*(s) + L(s) with
//! L(s) = sum_i E_i0 Lambda s_i. MAYO derives Lambda from the hash of the message and salt, so that
//! it changes with the target. That's not an option here: the targets of the protocols are hidden
//! in zero-knowledge proofs. Instead, Lambda is derived from the public key, so it's fixed for each
//! key (see [`PublicKey::new`]).
//!
//! [`SecretKey::derive_preimage`] signs whatever target it's given, so it's a building block for
//! the protocols in this crate, not a signing API. The protocols wrap these keys in their own key
//! types, so that a key can only be used with one protocol.

#![allow(clippy::needless_range_loop)]

mod gf16;
mod sign;
mod symmetric;

use gf16::*;
use symmetric::*;

/// Number of variables of each of the K vectors of a preimage.
pub const N: usize = 86;
/// Number of equations (target length, in GF(16) elements).
pub const M: usize = 64;
/// Dimension of the oil space.
pub const O: usize = 13;
/// Whipping parameter: number of vectors in a preimage.
pub const K: usize = 5;
/// Number of vinegar variables. The last `O` variables of each vector are the oil variables.
pub const V: usize = N - O;
/// Number of labels of the whipping schedule, i.e. of pairs i <= j < K.
pub const LABELS: usize = K * (K + 1) / 2;
/// Number of monomials x_a x_b (a <= b) of each component of P.
pub const MONOMIALS: usize = N * (N + 1) / 2;

/// f(z) = z^64 + x^3 z^3 + x z^2 + x^3: z^M = F_TAIL[0] + F_TAIL[1] z + ...
pub const F_TAIL: [u8; 4] = [8, 0, 2, 8];

/// The whipping schedule Z5 (MAYO-C's `WHIP_POS_5`): label l is at (row, col) =
/// (WHIP_POS[2 l], WHIP_POS[2 l + 1]) with row >= col, and E_{row,col} multiplies by z^l.
pub const WHIP_POS: [u8; 2 * LABELS] =
    [1, 1, 3, 2, 4, 1, 2, 0, 3, 0, 4, 2, 4, 0, 4, 4, 2, 2, 4, 3, 3, 1, 0, 0, 3, 3, 1, 0, 2, 1];

/// The label of E_{i,j}.
pub const fn label(i: usize, j: usize) -> usize {
    let (row, col) = if i >= j { (i, j) } else { (j, i) };
    let mut l = 0;
    while l < LABELS {
        if WHIP_POS[2 * l] as usize == row && WHIP_POS[2 * l + 1] as usize == col {
            return l;
        }
        l += 1;
    }
    panic!("not in the whipping schedule")
}

const L: usize = M / 16;
const M_BYTES: usize = M / 2;
const PK_SEED_BYTES: usize = 16;
const O_BYTES: usize = (V * O).div_ceil(2);
const V_BYTES: usize = V.div_ceil(2);
const R_BYTES: usize = (K * O).div_ceil(2);
const P1_VECS: usize = V * (V + 1) / 2;
const P2_VECS: usize = V * O;
const P3_VECS: usize = O * (O + 1) / 2;
const LAMBDA_SEED_BYTES: usize = 32;
const MAX_ATTEMPT_VINEGAR: usize = 256;

pub const SECRET_KEY_BYTES: usize = 24;
pub const PUBLIC_KEY_BYTES: usize = PK_SEED_BYTES + P3_VECS * M_BYTES;
pub const PUBLIC_KEY_DIGEST_BYTES: usize = 32;
pub const TARGET_BYTES: usize = M_BYTES;
pub const PREIMAGE_BYTES: usize = K * N / 2;

/// A target: M elements of GF(16), nibble-packed (element 2j in the low nibble of byte j).
pub type Target = [u8; TARGET_BYTES];
/// A preimage: the K vectors s_0, ..., s_{K-1} of N elements of GF(16), nibble-packed (element a
/// of s_i is nibble i N + a).
pub type Preimage = [u8; PREIMAGE_BYTES];

pub const VERSION: u8 = 0;

const _: () = assert!(M.is_multiple_of(16) && (K * N).is_multiple_of(2));
const _: () = assert!(PUBLIC_KEY_BYTES == 2928);
const _: () = assert!(P1_VECS + P2_VECS + P3_VECS == MONOMIALS);

/// Key generation or preimage derivation failed.
#[derive(Debug)]
pub struct Error;

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("MAYO operation failed")
    }
}

impl std::error::Error for Error {}

/// An expanded secret key.
pub struct SecretKey {
    sk_seed: [u8; SECRET_KEY_BYTES],
    /// The secret oil space, row-major: o[r * O + c] is row r < V, column c < O.
    o: Box<[u8; V * O]>,
    /// L = (P1 + P1^T) O + P2, row-major (V x O).
    l: Box<[MVec]>,
}

/// Expand the key pair from the compact secret key (MAYO-C's `mayo_keypair_compact`).
pub fn key_pair(sk_seed: &[u8; SECRET_KEY_BYTES]) -> (SecretKey, PublicKey) {
    // seed_pk || O <- SHAKE256(seed_sk)
    let mut buf = [0u8; PK_SEED_BYTES + O_BYTES];
    shake256(&[sk_seed], &mut buf);
    let pk_seed: [u8; PK_SEED_BYTES] = buf[..PK_SEED_BYTES].try_into().unwrap();
    let mut o = Box::new([0u8; V * O]);
    decode(&buf[PK_SEED_BYTES..], &mut o[..]);

    let mut p = expand_p1p2_vecs(&pk_seed);
    let (p1, p2) = p.split_at(P1_VECS);

    // P1 O + P2 and L = (P1 + P1^T) O + P2.
    let mut p1o = p2.to_vec();
    let mut l = p2.to_vec();
    let mut used = 0;
    for r in 0..V {
        for c in r..V {
            let e = &p1[used];
            for j in 0..O {
                mvec_mul_add(&mut p1o[r * O + j], e, o[c * O + j]);
                if c != r {
                    mvec_mul_add(&mut l[r * O + j], e, o[c * O + j]);
                    mvec_mul_add(&mut l[c * O + j], e, o[r * O + j]);
                }
            }
            used += 1;
        }
    }

    // P3 = Upper(O^T (P1 O + P2)).
    let mut p3 = vec![[0u64; L]; O * O];
    for c in 0..V {
        for r in 0..O {
            for j in 0..O {
                mvec_mul_add(&mut p3[r * O + j], &p1o[c * O + j], o[c * O + r]);
            }
        }
    }
    let mut bytes = Box::new([0u8; PUBLIC_KEY_BYTES]);
    bytes[..PK_SEED_BYTES].copy_from_slice(&pk_seed);
    let mut used = 0;
    for r in 0..O {
        for c in r..O {
            let mut e = p3[r * O + c];
            if r != c {
                mvec_add(&mut e, &p3[c * O + r]);
            }
            p[P1_VECS + P2_VECS + used] = e;
            mvec_to_bytes(&e, &mut bytes[PK_SEED_BYTES + used * M_BYTES..][..M_BYTES]);
            used += 1;
        }
    }

    let pk = PublicKey::from_parts(bytes, p.into_boxed_slice());
    (SecretKey { sk_seed: *sk_seed, o, l: l.into_boxed_slice() }, pk)
}

/// P1 || P2 from the public seed, followed by room for P3.
fn expand_p1p2_vecs(pk_seed: &[u8; PK_SEED_BYTES]) -> Vec<MVec> {
    let mut bytes = vec![0u8; (P1_VECS + P2_VECS) * M_BYTES];
    expand_p1p2(pk_seed, &mut bytes);
    let mut p: Vec<MVec> = bytes.chunks_exact(M_BYTES).map(mvec_from_bytes).collect();
    p.resize(MONOMIALS, [0; L]);
    p
}

impl SecretKey {
    /// Derive a preimage of the given target under the key pair's public key `pk`, i.e.,
    /// P*(preimage) + L(preimage) = target.
    ///
    /// WARNING: This can be used to construct a MAYO signature for any message. The secret key must
    /// not be reused for applications that require full MAYO signatures.
    pub fn derive_preimage(&self, pk: &PublicKey, target: &Target) -> Result<Preimage, Error> {
        sign::derive_preimage(self, pk, target)
    }
}

/// An expanded public key.
pub struct PublicKey {
    bytes: Box<[u8; PUBLIC_KEY_BYTES]>,
    /// P1, P2 and P3 (MONOMIALS m-vectors), each stored row by row, P1 and P3 upper triangular.
    p: Box<[MVec]>,
    lambda: Box<[MVec; N]>,
    digest: [u8; PUBLIC_KEY_DIGEST_BYTES],
    tables: crate::circuit::mayo::KeyTables,
}

impl PublicKey {
    /// Expand the compressed public key (MAYO-C's `mayo_expand_pk`), derive Lambda from it, and
    /// precompute the key's tables for the proof circuits.
    pub fn new(bytes: &[u8; PUBLIC_KEY_BYTES]) -> Self {
        let pk_seed: [u8; PK_SEED_BYTES] = bytes[..PK_SEED_BYTES].try_into().unwrap();
        let mut p = expand_p1p2_vecs(&pk_seed);
        for (e, b) in p[P1_VECS + P2_VECS..].iter_mut().zip(bytes[PK_SEED_BYTES..].chunks_exact(M_BYTES)) {
            *e = mvec_from_bytes(b);
        }
        Self::from_parts(Box::new(*bytes), p.into_boxed_slice())
    }

    fn from_parts(bytes: Box<[u8; PUBLIC_KEY_BYTES]>, p: Box<[MVec]>) -> Self {
        let mut digest = [0u8; PUBLIC_KEY_DIGEST_BYTES];
        shake256(&[&bytes[..]], &mut digest);
        let mut seed = [0u8; LAMBDA_SEED_BYTES];
        shake256(&[&bytes[..], &crate::dst::mayo::LAMBDA], &mut seed);
        let lambda = expand_lambda(&seed);
        let tables = crate::circuit::mayo::KeyTables::new(
            |f| {
                for_each_monomial(&p, |a, b, c| f(a, b, &mvec_bytes(c)));
            },
            |a| mvec_bytes(&lambda[a]),
        );
        Self { bytes, p, lambda, digest, tables }
    }

    /// The compressed public key.
    pub fn bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
        &self.bytes
    }

    /// Evaluate P*(preimage) + L(preimage) in constant time.
    pub fn eval(&self, preimage: &Preimage) -> Target {
        let mut s = [0u8; K * N];
        decode(preimage, &mut s);
        eval(&self.p, &self.lambda[..], &s)
    }

    /// A digest of the compressed public key (SHAKE256), which identifies the key.
    pub fn digest(&self) -> &[u8; PUBLIC_KEY_DIGEST_BYTES] {
        &self.digest
    }

    pub(crate) fn tables(&self) -> &crate::circuit::mayo::KeyTables {
        &self.tables
    }
}

fn mvec_bytes(v: &MVec) -> [u8; M_BYTES] {
    let mut b = [0u8; M_BYTES];
    mvec_to_bytes(v, &mut b);
    b
}

/// Call `f(a, b, coeffs)` for each monomial x_a x_b (a <= b < N) of P, in row-major order.
fn for_each_monomial(p: &[MVec], mut f: impl FnMut(usize, usize, &MVec)) {
    let (p1, rest) = p.split_at(P1_VECS);
    let (p2, p3) = rest.split_at(P2_VECS);
    let (mut i1, mut i3) = (0, 0);
    for a in 0..V {
        for b in a..V {
            f(a, b, &p1[i1]);
            i1 += 1;
        }
        for c in 0..O {
            f(a, V + c, &p2[a * O + c]);
        }
    }
    for a in V..N {
        for b in a..N {
            f(a, b, &p3[i3]);
            i3 += 1;
        }
    }
}

/// sum_l z^l w_l in GF(16)[z] / f(z), for the m-vectors w_l of each label, by Horner's rule.
fn whip(w: impl Fn(usize) -> MVec) -> MVec {
    let mut acc = [0u64; L];
    for l in (0..LABELS).rev() {
        mvec_mul_z(&mut acc);
        mvec_add(&mut acc, &w(l));
    }
    acc
}

/// P*(s) + L(s) for the decoded preimage `s` (one nibble per byte), in constant time.
fn eval(p: &[MVec], lambda: &[MVec], s: &[u8; K * N]) -> Target {
    // PS[a][j] = sum_{b >= a} P[a][b] s_j[b], plus Lambda in column 0.
    let mut acc = vec![[MAcc::ZERO; K]; N];
    for_each_monomial(p, |a, b, c| {
        for j in 0..K {
            acc[a][j].mul_add(c, s[j * N + b]);
        }
    });
    let mut ps: Vec<[MVec; K]> = acc.iter().map(|row| row.map(|x| x.finish())).collect();
    for a in 0..N {
        mvec_add(&mut ps[a][0], &lambda[a]);
    }
    // SPS[i][j] = sum_a s_i[a] PS[a][j]
    let mut acc = [[MAcc::ZERO; K]; K];
    for i in 0..K {
        for a in 0..N {
            for j in 0..K {
                acc[i][j].mul_add(&ps[a][j], s[i * N + a]);
            }
        }
    }
    let sps = acc.map(|row| row.map(|x| x.finish()));
    let y = whip(|l| {
        let (row, col) = (WHIP_POS[2 * l] as usize, WHIP_POS[2 * l + 1] as usize);
        let mut w = sps[row][col];
        if row != col {
            mvec_add(&mut w, &sps[col][row]);
        }
        w
    });
    mvec_bytes(&y)
}

#[cfg(test)]
mod tests;
