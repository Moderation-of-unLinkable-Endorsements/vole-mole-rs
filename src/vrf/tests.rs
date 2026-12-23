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

use super::aes_circuit::{encrypt_reference, encrypt_with_middle_states, expand_key};
use super::*;
use crate::kat::filled;

const FIPS_KEY: [u8; 16] =
    [0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c];
const FIPS_PT: [u8; 16] =
    [0x32, 0x43, 0xf6, 0xa8, 0x88, 0x5a, 0x30, 0x8d, 0x31, 0x31, 0x98, 0xa2, 0xe0, 0x37, 0x07, 0x34];
const FIPS_CT: [u8; 16] =
    [0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb, 0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b, 0x32];

#[test]
fn proof_sizes() {
    assert_eq!(PROOF_BYTES, 5938);
    assert_eq!(proof_bytes(16), 22258);
}

#[test]
fn aes_matches_fips_197() {
    let rks = expand_key(&FIPS_KEY);
    let (states, ct) = encrypt_with_middle_states(&FIPS_KEY, &FIPS_PT, &rks);
    assert_eq!(ct, FIPS_CT);
    assert_eq!(states.len(), 4);
    assert_eq!(encrypt_block(&FIPS_KEY, &FIPS_PT), FIPS_CT);
    assert_eq!(encrypt_reference(&FIPS_KEY, &FIPS_PT), FIPS_CT);

    let key = filled::<16>(0x71);
    let block = filled::<16>(0x23);
    let rks = expand_key(&key);
    let (_, ct) = encrypt_with_middle_states(&key, &block, &rks);
    assert_eq!(ct, encrypt_reference(&key, &block));
}

#[test]
fn evaluate_and_verify() {
    let sk = SecretKey::new(&filled(0x42));
    let pk = sk.public_key();
    let input = b"a key transparency label";
    let (out, proof) = evaluate_with_seed(&sk, input, &[7; PROVE_SEED_BYTES]);
    assert_eq!(proof.len(), PROOF_BYTES);
    assert_eq!(verify(&pk, input, &out, &proof), Ok(()));

    // Wrong input, output, or key.
    assert_eq!(verify(&pk, b"another label", &out, &proof), Err(Error::InvalidProof));
    let mut bad_out = out;
    bad_out[0] ^= 1;
    assert_eq!(verify(&pk, input, &bad_out, &proof), Err(Error::InvalidProof));
    let other = SecretKey::new(&filled(0x43)).public_key();
    assert_eq!(verify(&other, input, &out, &proof), Err(Error::InvalidProof));
}

#[test]
fn output_is_deterministic_and_proof_is_randomized() {
    let sk = SecretKey::new(&filled(0x11));
    let pk = sk.public_key();
    let input = b"input";
    let (out1, proof1) = evaluate_with_seed(&sk, input, &[1; 16]);
    let (out2, proof2) = evaluate_with_seed(&sk, input, &[2; 16]);
    assert_eq!(out1, out2);
    assert_ne!(proof1, proof2);
    assert_eq!(verify(&pk, input, &out1, &proof1), Ok(()));
    assert_eq!(verify(&pk, input, &out2, &proof2), Ok(()));
    assert_eq!(out1, encrypt_block(sk.to_bytes(), &eval_block(input)));
}

#[test]
fn different_inputs_have_different_outputs() {
    let sk = SecretKey::new(&filled(0x22));
    let (a, _) = evaluate_with_seed(&sk, b"a", &[1; 16]);
    let (b, _) = evaluate_with_seed(&sk, b"b", &[1; 16]);
    assert_ne!(a, b);
}

/// Regression test for the pseudorandomness attack from the mailing list thread: the old
/// evaluation `AES(K, X ^ Y0)` was predictable at `X = X0 ^ Y0`. Here evaluation hashes `X` with
/// domain separation and never XORs a public-key value into the AES input.
#[test]
fn known_input_attack_does_not_apply() {
    let sk = SecretKey::new(&filled(0x33));
    let pk = sk.public_key();
    let attack_input: Vec<u8> = KEY_COMMIT_BLOCK.iter().zip(pk.as_bytes()).map(|(a, b)| a ^ b).collect();
    let (out, proof) = evaluate_with_seed(&sk, &attack_input, &[5; 16]);
    assert_ne!(out, *pk.as_bytes());
    assert_eq!(verify(&pk, &attack_input, &out, &proof), Ok(()));
}

#[test]
fn rejects_tampered_proof() {
    let sk = SecretKey::new(&filled(0x55));
    let pk = sk.public_key();
    let (out, proof) = evaluate_with_seed(&sk, b"input", &[9; 16]);
    for off in [0, PROOF_BYTES / 2, PROOF_BYTES - 1] {
        let mut bad = proof;
        bad[off] ^= 1;
        assert_eq!(verify(&pk, b"input", &out, &bad), Err(Error::InvalidProof), "offset {off}");
    }
}

#[test]
fn random_key_and_rng() {
    let mut rng = getrandom::rand_core::UnwrapErr(getrandom::SysRng);
    let sk = SecretKey::generate(&mut rng);
    let pk = sk.public_key();
    let (out, proof) = evaluate(&sk, b"input", &mut rng);
    assert_eq!(verify(&pk, b"input", &out, &proof), Ok(()));
}

#[test]
fn zero_key_is_supported() {
    let sk = SecretKey::new(&[0; KEY_BYTES]);
    let pk = sk.public_key();
    let (out, proof) = evaluate_with_seed(&sk, b"input", &[1; PROVE_SEED_BYTES]);
    assert_eq!(verify(&pk, b"input", &out, &proof), Ok(()));
}

#[test]
fn batch_matches_individual_evaluations() {
    let sk = SecretKey::new(&filled(0x77));
    let pk = sk.public_key();
    let inputs: [&[u8]; 4] = [b"label 0", b"label 1", b"label 2", b"label 3"];
    let (outputs, proof) = evaluate_batch_with_seed(&sk, &inputs, &[3; PROVE_SEED_BYTES]);
    assert_eq!(outputs.len(), inputs.len());
    assert_eq!(proof.len(), proof_bytes(inputs.len()));
    for (input, output) in inputs.iter().zip(&outputs) {
        let (single, _) = evaluate_with_seed(&sk, input, &[4; PROVE_SEED_BYTES]);
        assert_eq!(*output, single);
    }
    assert_eq!(verify_batch(&pk, &inputs, &outputs, &proof), Ok(()));

    // The batch is order-sensitive and binds every output and input.
    let reordered: [&[u8]; 4] = [inputs[1], inputs[0], inputs[2], inputs[3]];
    assert_eq!(verify_batch(&pk, &reordered, &outputs, &proof), Err(Error::InvalidProof));
    let mut wrong_outputs = outputs.clone();
    wrong_outputs[2][0] ^= 1;
    assert_eq!(verify_batch(&pk, &inputs, &wrong_outputs, &proof), Err(Error::InvalidProof));
    let mut wrong_inputs = inputs;
    wrong_inputs[3] = b"different label";
    assert_eq!(verify_batch(&pk, &wrong_inputs, &outputs, &proof), Err(Error::InvalidProof));
}

#[test]
fn batch_rejects_tampered_proof() {
    let sk = SecretKey::new(&filled(0x88));
    let pk = sk.public_key();
    let inputs: [&[u8]; 2] = [b"a", b"b"];
    let (outputs, proof) = evaluate_batch_with_seed(&sk, &inputs, &[8; PROVE_SEED_BYTES]);
    for off in [0, proof.len() / 2, proof.len() - 1] {
        let mut bad = proof.clone();
        bad[off] ^= 1;
        assert_eq!(verify_batch(&pk, &inputs, &outputs, &bad), Err(Error::InvalidProof), "offset {off}");
    }
    assert_eq!(verify_batch(&pk, &inputs, &outputs, &proof[..proof.len() - 1]), Err(Error::InvalidProof));
}

#[test]
fn single_evaluation_is_batch_of_one() {
    let sk = SecretKey::new(&filled(0x99));
    let pk = sk.public_key();
    let input: &[u8] = b"input";
    let (outputs, batch_proof) = evaluate_batch_with_seed(&sk, &[input], &[6; PROVE_SEED_BYTES]);
    let (output, single_proof) = evaluate_with_seed(&sk, input, &[6; PROVE_SEED_BYTES]);
    assert_eq!(outputs, vec![output]);
    assert_eq!(single_proof.len(), PROOF_BYTES);
    assert_eq!(&batch_proof[..], &single_proof[..]);
    assert_eq!(verify(&pk, input, &output, &single_proof), Ok(()));
}
