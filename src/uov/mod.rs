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

//! UOV OV(256,119,45) with compressed public keys.

#![allow(clippy::needless_range_loop)]

use crate::dst::uov::PREIMAGE as PREIMAGE_DST;
use shake::Shake256;
use shake::digest::{ExtendableOutput, Update};
use uov_signatures::hazmat;

/// Number of variables (preimage length).
pub const N: usize = 119;
/// Number of equations (target length).
pub const M: usize = 45;
/// Number of vinegar variables. The last `M` variables are the oil variables.
pub const V: usize = N - M;

pub const SECRET_KEY_BYTES: usize = 32;
const PK_SEED_BYTES: usize = 16;
const P1_BYTES: usize = M * V * (V + 1) / 2;
const P2_BYTES: usize = M * V * M;
const P3_BYTES: usize = M * M * (M + 1) / 2;
pub const PUBLIC_KEY_BYTES: usize = PK_SEED_BYTES + P3_BYTES;
/// Size of the expanded public map: `M` coefficients for each monomial x_i * x_j with i <= j.
pub const EXPANDED_PUBLIC_KEY_BYTES: usize = M * N * (N + 1) / 2;
pub const PUBLIC_KEY_DIGEST_BYTES: usize = 32;

pub type Target = [u8; M];
pub type Preimage = [u8; N];

pub const VERSION: u8 = 0;

const _: () = assert!(PUBLIC_KEY_BYTES == 46591);
const _: () = assert!(EXPANDED_PUBLIC_KEY_BYTES == P1_BYTES + P2_BYTES + P3_BYTES);

/// Key generation or preimage derivation failed.
#[derive(Debug)]
pub struct Error;

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("UOV operation failed")
    }
}

impl std::error::Error for Error {}

/// An expanded secret key.
pub struct SecretKey {
    inner: uov_signatures::SecretKey,
}

/// Expand the key pair from the compact secret key.
pub fn key_pair(bytes: &[u8; SECRET_KEY_BYTES]) -> (SecretKey, PublicKey) {
    let (inner_pk, inner_sk) = uov_signatures::UOV_IP.keypair_from_seed(bytes);
    let mut compressed = Box::new([0u8; PUBLIC_KEY_BYTES]);
    compressed[..PK_SEED_BYTES].copy_from_slice(&digest::<PK_SEED_BYTES>(bytes));
    compressed[PK_SEED_BYTES..].copy_from_slice(&inner_pk.as_bytes()[P1_BYTES + P2_BYTES..]);
    let digest = digest(&compressed[..]);
    (SecretKey { inner: inner_sk }, PublicKey { bytes: compressed, inner: inner_pk, digest })
}

impl SecretKey {
    /// Derive the preimage of the given target under the key pair's public key, i.e.,
    /// P(preimage) = target, where P is the public map.
    ///
    /// WARNING: This can be used to construct a UOV signature for any message. The secret key must
    /// not be reused for applications that require full UOV signatures.
    pub fn derive_preimage(&self, target: &Target) -> Result<Preimage, Error> {
        let w = hazmat::derive_preimage(&self.inner, target, &PREIMAGE_DST).map_err(|_| Error)?;
        w.try_into().map_err(|_| Error)
    }
}

/// An expanded public key.
pub struct PublicKey {
    bytes: Box<[u8; PUBLIC_KEY_BYTES]>,
    inner: uov_signatures::PublicKey,
    digest: [u8; PUBLIC_KEY_DIGEST_BYTES],
}

impl PublicKey {
    /// Expand the compressed public key.
    pub fn new(bytes: &[u8; PUBLIC_KEY_BYTES]) -> Self {
        let inner = uov_signatures::PublicKey::from_bytes(&uov_signatures::UOV_IP, bytes)
            .expect("compressed UOV public key has the wrong length");
        Self { bytes: Box::new(*bytes), inner, digest: digest(bytes) }
    }

    /// The compressed public key.
    pub fn bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
        &self.bytes
    }

    /// Evaluate the public map P at `preimage` in constant time.
    pub fn eval(&self, preimage: &Preimage) -> Target {
        self.inner
            .eval(preimage)
            .expect("preimage has the wrong length")
            .try_into()
            .expect("target has the wrong length")
    }

    /// The expanded public map in pqov's layout (see [`for_each_monomial`]).
    pub fn expanded(&self) -> &[u8] {
        self.inner.as_bytes()
    }

    /// A digest of the compressed public key (SHAKE256), which identifies the key.
    pub fn digest(&self) -> &[u8; PUBLIC_KEY_DIGEST_BYTES] {
        &self.digest
    }
}

/// Call `f(i, j, coeffs)` for each monomial x_i * x_j (i <= j) of the public map P, where `coeffs`
/// holds the coefficients of the monomial in each of the M components of P.
///
/// Monomials are visited in increasing order of i. The expanded public map is laid out as three
/// blocks, stored one after the other and each row by row: P1 (vinegar x vinegar, upper
/// triangular), P2 (vinegar x oil), and P3 (oil x oil, upper triangular).
pub fn for_each_monomial(pk: &[u8], mut f: impl FnMut(usize, usize, &[u8; M])) {
    assert_eq!(pk.len(), EXPANDED_PUBLIC_KEY_BYTES);
    let coeffs = |off: usize| -> &[u8; M] { pk[off..off + M].try_into().unwrap() };
    let mut p1 = 0;
    let mut p2 = P1_BYTES;
    let mut p3 = P1_BYTES + P2_BYTES;
    for i in 0..V {
        for j in i..V {
            f(i, j, coeffs(p1));
            p1 += M;
        }
        for j in V..N {
            f(i, j, coeffs(p2));
            p2 += M;
        }
    }
    for i in V..N {
        for j in i..N {
            f(i, j, coeffs(p3));
            p3 += M;
        }
    }
}

fn digest<const LEN: usize>(bytes: &[u8]) -> [u8; LEN] {
    let mut out = [0u8; LEN];
    Shake256::default().chain(bytes).finalize_xof_into(&mut out);
    out
}

#[cfg(test)]
mod tests;
