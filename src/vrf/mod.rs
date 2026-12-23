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

//! A prototype post-quantum verifiable random function (VRF) from AES-128 and VOLE-in-the-Head.
//!
//! This is inspired by the [FAEST]-based VRF sketch in the Key Transparency mailing list thread
//! "Post-Quantum Updates" (December 2026). The secret key is a uniform AES-128 key `K`; the public
//! key commits to it as `Y0 = AES(K, c)` for a fixed public block `c`. To evaluate at an input
//! `X`, hash `X` with domain separation to a block `x = H_eval(X)` and set `Y = AES(K, x)`. The
//! proof proves knowledge of `K` such that both `Y0 = AES(K, c)` and `Y = AES(K, x)`.
//!
//! Unlike the sketch in the thread, the evaluation does not XOR any public-key value into the AES
//! input. That sketch evaluated `Y = AES(K, X ^ Y0)`, which lets anyone predict `Y(X0 ^ Y0) = Y0`.
//! The hash-to-block step also domain-separates evaluation inputs from the key commitment block,
//! so no known input-output pair (`c, Y0`) is directly reachable as a VRF input.
//!
//! # Batching
//!
//! [`evaluate_batch`] evaluates many inputs in one proof. The AES key schedule is expanded and
//! proved once, then shared by one AES evaluation per input (`output[i] = AES(K, x[i])`), so the
//! key-schedule witness and its constraints are amortized across the batch. Proof size still grows
//! linearly in the number of inputs due to each input's committed intermediate AES states.
//!
//! # Prototype status
//!
//! The AES circuit follows the FAEST v3 arithmetization (`faest-arch-opt`): the key schedule
//! commits the key and the first word of each expanded round key, and each encryption block
//! commits four meet-in-the-middle states. A single evaluation's proof is about 5.9 kB with the
//! `Em128f` parameters, and a 16-input batch is about 22 kB.
//!
//! [FAEST]: https://faest.info

mod aes_circuit;
#[cfg(test)]
mod tests;

use crate::circuit::add_bit_constraints;
use crate::dst::vrf::{EVAL as EVAL_DST, PROOF as PROOF_DST};
use crate::dst::{Dst, Hash};
use crate::voleith::params::Layout;
use crate::voleith::qs::Qs;
use crate::voleith::{self, PROVE_SEED_BYTES, Relation};
use rand_core::CryptoRng;

use aes_circuit::{
    MIDDLE_STATES_BYTES, add_aes_constraints, add_key_schedule_constraints, encrypt_with_middle_states, expand_key,
};

pub const VERSION: u8 = 0;
pub const KEY_BYTES: usize = 16;
pub const PUBLIC_KEY_BYTES: usize = 16;
pub const OUTPUT_BYTES: usize = 16;

/// Fixed public input for the key-commitment AES invocation.
const KEY_COMMIT_BLOCK: [u8; KEY_BYTES] = *b"vole-mole-vrf-0\0";
const _: () = assert!(KEY_COMMIT_BLOCK.len() == KEY_BYTES);

// Witness layout: K || key-schedule words || middle states (key commitment) || middle states (input 0) || ...
const WIT_OFF_KEY: usize = 0;
const WIT_OFF_KEY_SCHED: usize = WIT_OFF_KEY + KEY_BYTES;
const KEY_SCHED_WITNESS_BYTES: usize = 10 * 4;
const WIT_OFF_BLOCKS: usize = WIT_OFF_KEY_SCHED + KEY_SCHED_WITNESS_BYTES;

const QS_DEGREE: usize = 7;

const fn witness_bytes_for(num_inputs: usize) -> usize {
    WIT_OFF_BLOCKS + MIDDLE_STATES_BYTES * (1 + num_inputs)
}

fn block_witness_offset(eval_index: usize) -> usize {
    WIT_OFF_BLOCKS + MIDDLE_STATES_BYTES * eval_index
}

const PROOF_LAYOUT: Layout = voleith::layout::<VrfRelation<'static>>(witness_bytes_for(1));
pub const PROOF_BYTES: usize = PROOF_LAYOUT.proof_bytes;

pub type Output = [u8; OUTPUT_BYTES];
pub type Proof = [u8; PROOF_BYTES];

/// The length of a proof for a batch of `num_inputs` VRF inputs.
pub fn proof_bytes(num_inputs: usize) -> usize {
    voleith::layout::<VrfRelation<'static>>(witness_bytes_for(num_inputs)).proof_bytes
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    InvalidProof,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::InvalidProof => "VRF: invalid proof",
        })
    }
}

impl std::error::Error for Error {}

/// The VRF secret key: a uniformly random AES-128 key.
#[derive(Clone)]
pub struct SecretKey([u8; KEY_BYTES]);

impl core::fmt::Debug for SecretKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SecretKey").finish_non_exhaustive()
    }
}

impl SecretKey {
    pub fn new(bytes: &[u8; KEY_BYTES]) -> Self {
        Self(*bytes)
    }

    pub fn generate(rng: &mut (impl CryptoRng + ?Sized)) -> Self {
        let mut bytes = [0u8; KEY_BYTES];
        rng.fill_bytes(&mut bytes);
        Self(bytes)
    }

    pub fn to_bytes(&self) -> &[u8; KEY_BYTES] {
        &self.0
    }

    pub fn public_key(&self) -> PublicKey {
        PublicKey(encrypt_block(&self.0, &KEY_COMMIT_BLOCK))
    }
}

/// The VRF public key: `AES(K, KEY_COMMIT_BLOCK)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PublicKey([u8; PUBLIC_KEY_BYTES]);

impl PublicKey {
    pub fn new(bytes: &[u8; PUBLIC_KEY_BYTES]) -> Self {
        Self(*bytes)
    }

    pub fn as_bytes(&self) -> &[u8; PUBLIC_KEY_BYTES] {
        &self.0
    }
}

/// The AES evaluation input `x = H_eval(input)`.
fn eval_block(input: &[u8]) -> [u8; KEY_BYTES] {
    let mut h = Hash::new(&EVAL_DST);
    h.update_var(input);
    h.finalize()
}

/// AES-128 encryption of one block.
fn encrypt_block(key: &[u8; KEY_BYTES], block: &[u8; KEY_BYTES]) -> Output {
    use aes::Aes128;
    use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
    let cipher = Aes128::new(&Array::from(*key));
    let mut b = Array::from(*block);
    cipher.encrypt_block(&mut b);
    b.0
}

struct VrfRelation<'a> {
    pk: [u8; PUBLIC_KEY_BYTES],
    blocks: &'a [[u8; KEY_BYTES]],
    inputs: &'a [&'a [u8]],
    outputs: &'a [Output],
}

impl Relation for VrfRelation<'_> {
    type Params = voleith::Em128f;
    const DST: Dst = PROOF_DST;
    const QS_DEGREE: usize = QS_DEGREE;
    // The first 16 witness bytes are the uniform secret AES key.
    const REUSE_CRT_WITNESS: bool = true;

    fn witness_bytes(&self) -> usize {
        witness_bytes_for(self.blocks.len())
    }

    fn hash_instance(&self, h: &mut crate::voleith::hash::Shake128) {
        let num_inputs = u32::try_from(self.blocks.len()).expect("VRF batch longer than u32::MAX inputs");
        h.update(&self.pk).update(&num_inputs.to_le_bytes());
        for (block, output) in self.blocks.iter().zip(self.outputs) {
            h.update(block).update(output);
        }
        for input in self.inputs {
            let len = u32::try_from(input.len()).expect("VRF input longer than u32::MAX bytes");
            h.update(&len.to_le_bytes()).update(input);
        }
    }

    fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; voleith::params::QS_CHALLENGE_BYTES]) {
        add_bit_constraints(q, 8 * self.witness_bytes());
        let (key_bits, round_key_bytes) = add_key_schedule_constraints(q, WIT_OFF_KEY, WIT_OFF_KEY_SCHED);
        add_aes_constraints(q, &key_bits, &round_key_bytes, block_witness_offset(0), &KEY_COMMIT_BLOCK, &self.pk);
        for (i, (block, output)) in self.blocks.iter().zip(self.outputs).enumerate() {
            // The key commitment uses block witness offset 0; input `i` uses offset `i + 1`.
            add_aes_constraints(q, &key_bits, &round_key_bytes, block_witness_offset(i + 1), block, output);
        }
    }
}

fn encode_witness(
    sk: &SecretKey,
    pk: &[u8; PUBLIC_KEY_BYTES],
    blocks: &[[u8; KEY_BYTES]],
    outputs: &[Output],
) -> Vec<u8> {
    let mut w = vec![0u8; witness_bytes_for(blocks.len())];
    w[WIT_OFF_KEY..WIT_OFF_KEY + KEY_BYTES].copy_from_slice(&sk.0);
    let rks = expand_key(&sk.0);
    // The key-schedule witness holds the first word of each expanded round key.
    for (r, rk) in rks.iter().enumerate() {
        w[WIT_OFF_KEY_SCHED + 4 * r..WIT_OFF_KEY_SCHED + 4 * (r + 1)].copy_from_slice(&rk[..4]);
    }

    let (pk_states, pk_ct) = encrypt_with_middle_states(&sk.0, &KEY_COMMIT_BLOCK, &rks);
    assert_eq!(&pk_ct[..], pk, "internal error: public key mismatch");
    let off = block_witness_offset(0);
    for (r, state) in pk_states.iter().enumerate() {
        w[off + r * KEY_BYTES..off + (r + 1) * KEY_BYTES].copy_from_slice(state);
    }

    for (i, (block, output)) in blocks.iter().zip(outputs).enumerate() {
        let (states, ct) = encrypt_with_middle_states(&sk.0, block, &rks);
        assert_eq!(&ct[..], &output[..], "internal error: output mismatch");
        let off = block_witness_offset(i + 1);
        for (r, state) in states.iter().enumerate() {
            w[off + r * KEY_BYTES..off + (r + 1) * KEY_BYTES].copy_from_slice(state);
        }
    }
    w
}

/// Evaluate the VRF at `input` with a freshly randomized proof.
pub fn evaluate(sk: &SecretKey, input: &[u8], rng: &mut (impl CryptoRng + ?Sized)) -> (Output, Proof) {
    let mut rho = [0u8; PROVE_SEED_BYTES];
    rng.fill_bytes(&mut rho);
    let (outputs, proof) = evaluate_batch_with_seed(sk, &[input], &rho);
    (outputs[0], proof.try_into().expect("internal error: proof length"))
}

/// Evaluate the VRF at a batch of inputs with one randomized proof.
///
/// The AES key schedule is shared across all inputs. Returns the outputs in the same order as
/// `inputs`, and a proof of length [`proof_bytes`]`(inputs.len())`.
pub fn evaluate_batch(sk: &SecretKey, inputs: &[&[u8]], rng: &mut (impl CryptoRng + ?Sized)) -> (Vec<Output>, Vec<u8>) {
    let mut rho = [0u8; PROVE_SEED_BYTES];
    rng.fill_bytes(&mut rho);
    evaluate_batch_with_seed(sk, inputs, &rho)
}

pub(super) fn evaluate_batch_with_seed(
    sk: &SecretKey,
    inputs: &[&[u8]],
    rho: &[u8; PROVE_SEED_BYTES],
) -> (Vec<Output>, Vec<u8>) {
    let pk = sk.public_key();
    let blocks: Vec<[u8; KEY_BYTES]> = inputs.iter().map(|input| eval_block(input)).collect();
    let outputs: Vec<Output> = blocks.iter().map(|block| encrypt_block(&sk.0, block)).collect();
    let w = encode_witness(sk, pk.as_bytes(), &blocks, &outputs);
    let rel = VrfRelation { pk: *pk.as_bytes(), blocks: &blocks, inputs, outputs: &outputs };
    let proof = voleith::prove(&rel, &w, rho);
    (outputs, proof)
}

/// Evaluate the VRF at `input` with a fixed prover seed. Only for tests.
#[cfg(test)]
pub(super) fn evaluate_with_seed(sk: &SecretKey, input: &[u8], rho: &[u8; PROVE_SEED_BYTES]) -> (Output, Proof) {
    let (outputs, proof) = evaluate_batch_with_seed(sk, &[input], rho);
    (outputs[0], proof.try_into().expect("internal error: proof length"))
}

/// Verify a VRF proof for `input` under `pk`, checking that it proves `output`.
pub fn verify(pk: &PublicKey, input: &[u8], output: &Output, proof: &Proof) -> Result<(), Error> {
    verify_batch(pk, &[input], core::slice::from_ref(output), proof)
}

/// Verify a batched VRF proof under `pk`, checking that it proves each `outputs[i]` for
/// `inputs[i]`.
pub fn verify_batch(pk: &PublicKey, inputs: &[&[u8]], outputs: &[Output], proof: &[u8]) -> Result<(), Error> {
    if inputs.len() != outputs.len() || proof.len() != proof_bytes(inputs.len()) {
        return Err(Error::InvalidProof);
    }
    if inputs.iter().any(|input| u32::try_from(input.len()).is_err()) {
        return Err(Error::InvalidProof);
    }
    let blocks: Vec<[u8; KEY_BYTES]> = inputs.iter().map(|input| eval_block(input)).collect();
    let rel = VrfRelation { pk: *pk.as_bytes(), blocks: &blocks, inputs, outputs };
    if !voleith::verify(&rel, proof) {
        return Err(Error::InvalidProof);
    }
    Ok(())
}
