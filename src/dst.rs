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

//! Domain separation tags.
//!
//! Each tag is `scheme || version || purpose`, where `scheme` is the 2-byte little-endian identifier
//! of the scheme, `version` is the scheme's `VERSION`, and `purpose` is a byte identifying the
//! use of the tag within the scheme.

use crate::voleith::hash::Shake128;

pub const DST_BYTES: usize = 4;
pub type Dst = [u8; DST_BYTES];

/// The final byte of every SHAKE128 query made by the schemes. It's distinct from the final bytes
/// of the queries made by the VOLEitH proof system, which are all below 0x80.
const HASH_SUFFIX: u8 = 0x80;

/// A SHAKE128 query framed as `DST || fields || HASH_SUFFIX`.
#[derive(Clone)]
pub(crate) struct Hash(Shake128);

impl Hash {
    pub fn new(dst: &Dst) -> Self {
        let mut h = Shake128::new();
        h.update(dst);
        Self(h)
    }

    /// Absorb a field whose length is fixed given the DST.
    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.0.update(data);
        self
    }

    /// Absorb a variable-length field, prefixed by its length.
    ///
    /// Panics if `data` is longer than `u32::MAX` bytes.
    pub fn update_var(&mut self, data: &[u8]) -> &mut Self {
        let len = u32::try_from(data.len()).expect("field longer than u32::MAX bytes");
        self.0.update(&len.to_le_bytes()).update(data);
        self
    }

    /// Finish the query and return the sponge to squeeze its output from.
    pub fn xof(mut self) -> Shake128 {
        self.0.update_byte(HASH_SUFFIX);
        self.0
    }

    pub fn finalize<const N: usize>(self) -> [u8; N] {
        self.xof().finalize()
    }
}

const fn dst(scheme: u16, version: u8, purpose: u8) -> Dst {
    let s = scheme.to_le_bytes();
    [s[0], s[1], version, purpose]
}

macro_rules! define_dsts {
    ($($scheme:ident = ($id:expr, $version:expr) { $($name:ident = $purpose:expr,)* })*) => {
        $(
            pub mod $scheme {
                use super::{Dst, dst};
                $(pub const $name: Dst = dst($id, $version, $purpose);)*
            }
        )*
        const ALL: &[Dst] = &[$($($scheme::$name,)*)*];
    };
}

define_dsts! {
    ihat = (1, crate::ihat::VERSION) {
        COM = 1,
        DERIVE = 2,
        TAG = 3,
        ISSUE_SEED = 4,
        REDEEM_PROOF = 5,
        REDEEM_SEED = 6,
        REDEEM_COMBINE = 7,
    }
    act = (2, crate::act::VERSION) {
        COM = 1,
        TAG = 2,
        // 3 was ISSUE_PROOF (issuance is proof-free).
        ISSUE_SEED = 4,
        SPEND_PROOF = 5,
        SPEND_SEED = 6,
        SPEND_COMBINE = 7,
    }
    blind_sign = (3, crate::blind_sign::VERSION) {
        PROOF = 1,
        SEED = 2,
        COMBINE = 3,
        REFRESHER = 4,
        TARGET = 5,
    }
    uov = (4, crate::uov::VERSION) {
        PREIMAGE = 1,
    }
    vrf = (5, crate::vrf::VERSION) {
        PROOF = 1,
        EVAL = 2,
    }
}

const fn eq(a: &Dst, b: &Dst) -> bool {
    let mut i = 0;
    while i < DST_BYTES {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

const _: () = {
    let mut i = 0;
    while i < ALL.len() {
        let mut j = i + 1;
        while j < ALL.len() {
            assert!(!eq(&ALL[i], &ALL[j]), "domain separation tags must be distinct");
            j += 1;
        }
        i += 1;
    }
};
