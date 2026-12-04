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
//! VOLE-ACT: An Anonymous Credit Token (ACT) from VOLE-in-the-Head and UOV.

mod issue;
mod spend;

pub use issue::{ISSUE_PROOF_BYTES, ISSUE_REQUEST_BYTES, issue_request, issue_request_with_seed, issue_response};
pub use spend::{SPEND_PROOF_BYTES, SPEND_REQUEST_BYTES, SPEND_RESPONSE_BYTES, spend_response};

use crate::circuit::keccak800::{
    self, COMMITTED_STATES_BYTES, InputMap, OUTPUT_DEGREE, State, input_map, qs_byte, qs_input, qs_keccak,
};
use crate::circuit::uov::{Combination, qs_eval_combined_public_map};
use crate::circuit::{add_bit_constraints, add_output_constraints};
use crate::uov::{self, M, N, Preimage, PublicKey, SecretKey};
use crate::voleith::block::Block;
use crate::voleith::hash::Shake128;
use crate::voleith::params::QS_CHALLENGE_BYTES;
use crate::voleith::qs::Qs;
use crate::voleith::{self, Dst, Relation, make_dst};

pub const VERSION: u8 = 0;
pub type Credits = u64;
pub const CREDIT_BYTES: usize = 8;
const CREDIT_BITS: usize = 64;
pub const NF_BYTES: usize = 24;
pub const CTX_BYTES: usize = 16;
pub const COMMITMENT_BYTES: usize = 32;
pub const SEED_BYTES: usize = 32;
const R_BYTES: usize = 16;

pub type Nullifier = [u8; NF_BYTES];
pub type Context = [u8; CTX_BYTES];
pub type Seed = [u8; SEED_BYTES];
pub type Commitment = [u8; COMMITMENT_BYTES];
pub type IssueResponse = Preimage;
type Opening = [u8; R_BYTES];

const COM_DST: Dst = make_dst(b"rata", VERSION, b'c', b'0');
const ISSUE_PROOF_DST: Dst = make_dst(b"rata", VERSION, b'i', b'0');
const ISSUE_SEED_DST: Dst = make_dst(b"rata", VERSION, b's', b'0');
const SPEND_COMBINE_DST: Dst = make_dst(b"rata", VERSION, b'l', b'0');
const SPEND_PROOF_DST: Dst = make_dst(b"rata", VERSION, b'p', b'0');
const SPEND_SEED_DST: Dst = make_dst(b"rata", VERSION, b's', b'1');
const TAG_DST: Dst = make_dst(b"rata", VERSION, b't', b'0');

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    ZeroInitialCredit,
    WrongIssuer,
    InsufficientBalance,
    ChangeOverflow,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::ZeroInitialCredit => "VOLE-ACT: initial credit must be positive",
            Error::WrongIssuer => "VOLE-ACT: token wasn't issued by this Issuer for this issuance context",
            Error::InsufficientBalance => "VOLE-ACT: insufficient balance",
            Error::ChangeOverflow => "VOLE-ACT: change exceeds the largest credit value",
        })
    }
}

impl std::error::Error for Error {}

// ---------------------------------------------------------------------------------------------
// Commitment and tag

const COM_OFF_R: usize = 7;
const COM_OFF_CTX: usize = COM_OFF_R + 25;
const COM_OFF_T: usize = COM_OFF_CTX + CTX_BYTES;
const COM_OFF_NF: usize = COM_OFF_T + CREDIT_BYTES;
const TAG_OFF_C: usize = 7 + 25;
const TAG_OFF_X: usize = TAG_OFF_C + COMMITMENT_BYTES;

fn com_state(nf: &Nullifier, ctx_iss: &Context, t: Credits, r: &Opening) -> State {
    let mut s = [0u8; 100];
    s[..7].copy_from_slice(&COM_DST);
    s[COM_OFF_R..][..R_BYTES].copy_from_slice(r);
    s[COM_OFF_CTX..][..CTX_BYTES].copy_from_slice(ctx_iss);
    s[COM_OFF_T..][..CREDIT_BYTES].copy_from_slice(&t.to_le_bytes());
    s[COM_OFF_NF..][..NF_BYTES].copy_from_slice(nf);
    s
}

fn tag_state(c: &Commitment, x: Credits) -> State {
    let mut s = [0u8; 100];
    s[..7].copy_from_slice(&TAG_DST);
    s[TAG_OFF_C..][..COMMITMENT_BYTES].copy_from_slice(c);
    s[TAG_OFF_X..][..CREDIT_BYTES].copy_from_slice(&x.to_le_bytes());
    s
}

pub fn commit(nf: &Nullifier, ctx_iss: &Context, t: Credits, r: &Opening) -> Commitment {
    keccak800::keccak_p800(com_state(nf, ctx_iss, t, r))[..COMMITMENT_BYTES].try_into().unwrap()
}

pub fn tag(c: &Commitment, x: Credits) -> uov::Target {
    keccak800::keccak_p800(tag_state(c, x))[..M].try_into().unwrap()
}
// ---------------------------------------------------------------------------------------------
// Tokens

fn random_seed() -> Seed {
    let mut s = [0u8; SEED_BYTES];
    getrandom::fill(&mut s).expect("OS random number generator failed");
    s
}

/// (nf, r, rho) from a seed.
fn expand_seed(dst: &[u8], seed: &Seed) -> (Nullifier, Opening, [u8; 16]) {
    let mut h = Shake128::new();
    h.update(dst).update(seed);
    let (mut nf, mut r, mut rho) = ([0u8; NF_BYTES], [0u8; R_BYTES], [0u8; 16]);
    h.squeeze(&mut nf);
    h.squeeze(&mut r);
    h.squeeze(&mut rho);
    (nf, r, rho)
}

#[derive(Clone)]
pub struct Token {
    nf: Nullifier,
    t: Credits,
    r: Opening,
    x: Credits,
    s: Preimage,
}

#[derive(Clone)]
pub struct PendingToken {
    nf: Nullifier,
    r: Opening,
    t_init: Credits,
    c: Commitment,
}

#[derive(Clone)]
pub struct PendingSpend {
    nf: Nullifier,
    t: Credits,
    r: Opening,
    c: Commitment,
}

pub struct SpendResponseResult {
    pub response: Vec<u8>,
    pub nf: Nullifier,
    pub d: Credits,
}
impl Token {
    pub fn credit(&self) -> Credits {
        self.t
    }

    pub fn refund(&self) -> Credits {
        self.x
    }
}

/// Internals exposed for known-answer tests.
#[doc(hidden)]
pub mod testing {
    use super::issue::encode_issue_witness;
    use super::spend::{SpendState, encode_spend_witness};
    use super::*;

    pub fn pending(t: &PendingToken) -> (Nullifier, [u8; 16], Commitment) {
        (t.nf, t.r, t.c)
    }
    pub fn issue_witness(t: &PendingToken, ctx_iss: &Context) -> Vec<u8> {
        encode_issue_witness(&t.nf, ctx_iss, t.t_init, &t.r)
    }
    pub fn token_nf(t: &Token) -> Nullifier {
        t.nf
    }
    pub fn pending_spend(p: &PendingSpend) -> (Nullifier, Credits, [u8; 16]) {
        (p.nf, p.t, p.r)
    }
    pub fn spend_witness(tok: &Token, p: &PendingSpend, d: Credits, ctx_iss: &Context) -> Vec<u8> {
        let st =
            SpendState { nf: tok.nf, t: tok.t, r: tok.r, x: tok.x, s: tok.s, nf_next: p.nf, t_next: p.t, r_next: p.r };
        encode_spend_witness(&st, d, ctx_iss)
    }
}
