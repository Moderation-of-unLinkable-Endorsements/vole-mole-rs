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

//! Known-answer and multishow unit tests.

use std::collections::HashSet;

use serde_json::{Value, json};

use super::*;
use crate::circuit::keccak800::{NUM_COMMITTED_STATES, SEGMENT_START};
use crate::kat::*;
use crate::voleith::gf128::{EMBED_BASIS, Wide, mul};
use crate::voleith::params::QS_DEGREE;

struct KatRedemption {
    seed: Seed,
    ctx_red: Context,
    challenge_digest: ChallengeDigest,
    show_index: ShowIndex,
    max_shows: ShowCount,
}

fn kat_redemptions(
    i: usize,
    base_seed: Seed,
    base_ctx_red: Context,
    challenge_digest: ChallengeDigest,
) -> Vec<KatRedemption> {
    let mut ctx_alt = base_ctx_red;
    ctx_alt[0] ^= 0x80;
    let seed_xor = |d: u8| {
        let mut s = base_seed;
        s[0] ^= d;
        s
    };
    match i {
        // Single-show across two redemption contexts.
        0 => vec![
            KatRedemption { seed: base_seed, ctx_red: base_ctx_red, challenge_digest, show_index: 0, max_shows: 1 },
            KatRedemption { seed: seed_xor(1), ctx_red: ctx_alt, challenge_digest, show_index: 0, max_shows: 1 },
        ],
        // Multishow (max_shows = 3) with show indices 0, 1, 2 in the same redemption context.
        1 => vec![
            KatRedemption { seed: base_seed, ctx_red: base_ctx_red, challenge_digest, show_index: 0, max_shows: 3 },
            KatRedemption { seed: seed_xor(1), ctx_red: base_ctx_red, challenge_digest, show_index: 1, max_shows: 3 },
            KatRedemption { seed: seed_xor(2), ctx_red: base_ctx_red, challenge_digest, show_index: 2, max_shows: 3 },
        ],
        // Maximum show limit boundary (max_shows = u16::MAX), exercising eq_hi = 0 and eq_hi = 1.
        _ => vec![
            KatRedemption {
                seed: base_seed,
                ctx_red: base_ctx_red,
                challenge_digest,
                show_index: 0,
                max_shows: ShowCount::MAX,
            },
            KatRedemption {
                seed: seed_xor(1),
                ctx_red: base_ctx_red,
                challenge_digest,
                show_index: ShowCount::MAX - 1,
                max_shows: ShowCount::MAX,
            },
        ],
    }
}

fn generate_kat() -> Value {
    let mut cases = vec![];
    for i in 0..3 {
        let (mut seed, mut redeem_seed): (Seed, Seed) = ([0; SEED_BYTES], [0; SEED_BYTES]);
        let (mut ctx_iss, mut ctx_red): (Context, Context) = ([0; CTX_BYTES], [0; CTX_BYTES]);
        let mut challenge_digest: ChallengeDigest = [0; CHALLENGE_DIGEST_BYTES];
        if i == 1 {
            seed = filled(0x50);
            redeem_seed = filled(0x90);
            ctx_iss = filled(0x10);
            ctx_red = filled(0x20);
            challenge_digest = filled(0x70);
        } else if i == 2 {
            seed = [0xff; SEED_BYTES];
            redeem_seed = [0xff; SEED_BYTES];
            ctx_iss = [0xff; CTX_BYTES];
            ctx_red = [0xff; CTX_BYTES];
            challenge_digest = [0xff; CHALLENGE_DIGEST_BYTES];
        }
        let anchor_count = [1, 3, MAX_ANCHORS][i];
        let issuer = [0, 1, MAX_ANCHORS - 1][i];
        let key_bytes: Vec<[u8; SECRET_KEY_BYTES]> =
            (0..anchor_count).map(|u| filled(if u == issuer { 0x60 } else { 0x61 + u as u8 })).collect();
        let sks: Vec<SecretKey> = key_bytes.iter().map(SecretKey::new).collect();
        let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();

        let (pending, request) = issue::issue_request_with_seed(&ctx_iss, &seed);
        let response = issue_response(&sks[issuer], &request, &ctx_iss).expect("issue proof verifies");
        let (nf_key, r) = (pending.nf_key, pending.r);
        let token = pending.finalize_issue(sks[issuer].public_key(), &response).expect("issuance finalizes");
        assert!(token.nf_key == nf_key && token.r == r && token.s == response);

        let mut seen_nfs = HashSet::new();
        let mut redemptions = vec![];
        for (j, rd) in kat_redemptions(i, redeem_seed, ctx_red, challenge_digest).iter().enumerate() {
            let nf = derive(&nf_key, &rd.ctx_red, rd.show_index);
            assert!(seen_nfs.insert(nf), "redemption {j} of case {i} has distinct nullifier");
            let config = RedeemConfig::new(&anchors, ctx_iss, rd.ctx_red, rd.max_shows).unwrap();
            let redeem_request =
                token.redeem_request_with_seed(&config, &rd.challenge_digest, rd.show_index, &rd.seed).unwrap();
            assert_eq!(parse_unverified_redeem_request(&redeem_request).unwrap(), nf);
            let redeemed_nf = finalize_redeem(&config, &redeem_request, &rd.challenge_digest);
            assert_eq!(redeemed_nf, Ok(nf), "redemption {j} of case {i} verifies");
            redemptions.push(json!({
                "redeem_seed": hex(&rd.seed),
                "ctx_red": hex(&rd.ctx_red),
                "challenge_digest": hex(&rd.challenge_digest),
                "show_index": rd.show_index,
                "max_shows": rd.max_shows,
                "nf": hex(&nf),
                "redeem_witness": hex(&redeem::encode_redeem_witness(
                    &nf_key, &ctx_iss, &rd.ctx_red, &r, &response, issuer, rd.show_index, rd.max_shows,
                )),
                "redeem_request": hex(&redeem_request),
            }));
        }

        cases.push(json!({
            "issue_seed": hex(&seed),
            "ctx_iss": hex(&ctx_iss),
            "anchor_sks": key_bytes.iter().map(|sk| hex(sk)).collect::<Vec<_>>(),
            "issuer": issuer,
            "nf_key": hex(&nf_key),
            "r": hex(&r),
            "commitment": hex(&commit(&nf_key, &ctx_iss, &r)),
            "issue_witness": hex(&issue::encode_issue_witness(&nf_key, &ctx_iss, &r)),
            "issue_request": hex(&request),
            "issue_response": hex(&response),
            "redemptions": redemptions,
        }));
    }

    json!({
        "description": "VOLE-IHAT issuance and redemption known-answer tests, generated by src/ihat/tests.rs. \
            Byte strings are hex encoded, and show_index and max_shows are numbers. anchor_sks are the \
            compact secret keys of the Anchor Set, in order, and issuer is the (zero-based) index of the \
            Anchor that issues the token. The token is redeemed once for each entry of redemptions.",
        "version": VERSION,
        "voleith_params": params_name::<VoleithParams>(),
        "qs_degree": QS_DEGREE,
        "committed_states": &SEGMENT_START[1..=NUM_COMMITTED_STATES],
        "issue_witness_bytes": issue::ISSUE_WITNESS_BYTES,
        "issue_proof_bytes": ISSUE_PROOF_BYTES,
        "redeem_witness_bytes": redeem::REDEEM_WITNESS_BYTES,
        "redeem_proof_bytes": REDEEM_PROOF_BYTES,
        "cases": cases,
    })
}

#[test]
fn ihat_kat_is_generated() {
    check_or_regenerate("ihat_kat.json", &generate_kat(), &|key, _| match key {
        "issue_request" => Some((M, issue::IssueRelation::LAYOUT)),
        "redeem_request" => Some((NF_BYTES, redeem::RedeemRelation::LAYOUT)),
        _ => None,
    });
}

#[test]
fn anchor_set_rejects_infinite_iterator() {
    let sk = SecretKey::new(&[0; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    assert_eq!(AnchorSet::new(core::iter::repeat(pk)).err(), Some(Error::InvalidAnchorSet));
}

#[test]
fn anchor_set_validation() {
    // Empty anchor set is rejected.
    assert_eq!(AnchorSet::new(core::iter::empty()).err(), Some(Error::InvalidAnchorSet));

    let pks: Vec<PublicKey> = (0..=MAX_ANCHORS)
        .map(|i| {
            let mut bytes = [0u8; PUBLIC_KEY_BYTES];
            bytes[0] = i as u8;
            PublicKey::new(&bytes)
        })
        .collect();

    // Duplicate keys are rejected.
    assert_eq!(AnchorSet::new([&pks[0], &pks[0]]).err(), Some(Error::InvalidAnchorSet));
    assert_eq!(AnchorSet::new([&pks[0], &pks[1], &pks[0]]).err(), Some(Error::InvalidAnchorSet));

    // 1 and MAX_ANCHORS distinct keys are accepted.
    let single = AnchorSet::new([&pks[0]]).unwrap();
    assert_eq!(single.len(), 1);
    assert!(!single.is_empty());

    let full = AnchorSet::new(&pks[..MAX_ANCHORS]).unwrap();
    assert_eq!(full.len(), MAX_ANCHORS);
    assert!(!full.is_empty());

    // More than MAX_ANCHORS keys is rejected.
    assert_eq!(AnchorSet::new(&pks).err(), Some(Error::InvalidAnchorSet));
}

#[test]
fn issue_negative_cases() {
    let sk = SecretKey::new(&[10u8; SECRET_KEY_BYTES]);
    let other_sk = SecretKey::new(&[11u8; SECRET_KEY_BYTES]);
    let ctx_iss: Context = *b"ihat-ctx-iss-001";
    let wrong_ctx_iss: Context = *b"ihat-ctx-iss-002";

    let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &[12u8; SEED_BYTES]);
    assert_eq!(req.len(), ISSUE_REQUEST_BYTES);

    // Malformed request lengths.
    assert_eq!(issue_response(&sk, &[], &ctx_iss), Err(Error::InvalidRequest));
    assert_eq!(issue_response(&sk, &req[..ISSUE_REQUEST_BYTES - 1], &ctx_iss), Err(Error::InvalidRequest));
    let mut too_long = req.clone();
    too_long.push(0);
    assert_eq!(issue_response(&sk, &too_long, &ctx_iss), Err(Error::InvalidRequest));

    // Wrong issuance context.
    assert_eq!(issue_response(&sk, &req, &wrong_ctx_iss), Err(Error::InvalidRequest));

    // Commitment and proof byte tampering.
    for pos in [0, M - 1, M, M + ISSUE_PROOF_BYTES / 2, ISSUE_REQUEST_BYTES - 1] {
        let mut tampered = req.clone();
        tampered[pos] ^= 1;
        assert_eq!(issue_response(&sk, &tampered, &ctx_iss), Err(Error::InvalidRequest), "tampered issue byte {pos}");
    }

    // Wrong anchor public key, bad length, or tampered response during finalize_issue (preserving pending).
    let resp = issue_response(&sk, &req, &ctx_iss).expect("valid issue request");
    let (pending, err) = pending.finalize_issue(other_sk.public_key(), &resp).unwrap_err();
    assert_eq!(err, Error::InvalidResponse);
    let (mut pending, err) = pending.finalize_issue(sk.public_key(), &resp[..ISSUE_RESPONSE_BYTES - 1]).unwrap_err();
    assert_eq!(err, Error::InvalidResponse);
    for pos in [0, ISSUE_RESPONSE_BYTES - 1] {
        let mut bad_resp = resp;
        bad_resp[pos] ^= 1;
        let (p, err) = pending.finalize_issue(sk.public_key(), &bad_resp).unwrap_err();
        assert_eq!(err, Error::InvalidResponse);
        pending = p;
    }
    assert!(pending.finalize_issue(sk.public_key(), &resp).is_ok());
}

#[test]
fn redeem_negative_cases() {
    let sk0 = SecretKey::new(&[20u8; SECRET_KEY_BYTES]);
    let sk1 = SecretKey::new(&[21u8; SECRET_KEY_BYTES]);
    let sk2 = SecretKey::new(&[22u8; SECRET_KEY_BYTES]);

    let ctx_iss: Context = *b"ihat-ctx-iss-100";
    let wrong_ctx_iss: Context = *b"ihat-ctx-iss-101";
    let ctx_red: Context = *b"ihat-ctx-red-100";
    let wrong_ctx_red: Context = *b"ihat-ctx-red-101";
    let cd: ChallengeDigest = [0x42; CHALLENGE_DIGEST_BYTES];
    let wrong_cd: ChallengeDigest = [0x43; CHALLENGE_DIGEST_BYTES];

    let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &[23u8; SEED_BYTES]);
    let resp = issue_response(&sk1, &req, &ctx_iss).expect("valid issue");
    let token = pending.finalize_issue(sk1.public_key(), &resp).expect("valid finalize");

    let anchors = AnchorSet::new([sk0.public_key(), sk1.public_key()]).unwrap();
    let other_anchors = AnchorSet::new([sk0.public_key(), sk2.public_key()]).unwrap();
    let reordered_anchors = AnchorSet::new([sk1.public_key(), sk0.public_key()]).unwrap();

    let cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, 1).unwrap();
    let cfg_other_anchors = RedeemConfig::new(&other_anchors, ctx_iss, ctx_red, 1).unwrap();
    let cfg_reordered = RedeemConfig::new(&reordered_anchors, ctx_iss, ctx_red, 1).unwrap();
    let cfg_wrong_iss = RedeemConfig::new(&anchors, wrong_ctx_iss, ctx_red, 1).unwrap();
    let cfg_wrong_red = RedeemConfig::new(&anchors, ctx_iss, wrong_ctx_red, 1).unwrap();

    // Token not issued by any anchor in the set, or issued under a different context.
    assert_eq!(
        token.redeem_request_with_seed(&cfg_other_anchors, &cd, 0, &[24u8; SEED_BYTES]),
        Err(Error::InvalidToken)
    );
    assert_eq!(token.redeem_request_with_seed(&cfg_wrong_iss, &cd, 0, &[24u8; SEED_BYTES]), Err(Error::InvalidToken));

    let rreq = token.redeem_request_with_seed(&cfg, &cd, 0, &[25u8; SEED_BYTES]).unwrap();
    assert_eq!(rreq.len(), REDEEM_REQUEST_BYTES);
    let expected_nf = derive(&token.nf_key, &ctx_red, 0);
    assert_eq!(parse_unverified_redeem_request(&rreq), Ok(expected_nf));
    assert_eq!(parse_unverified_redeem_request(&rreq[..REDEEM_REQUEST_BYTES - 1]), Err(Error::InvalidRequest));
    assert_eq!(parse_unverified_redeem_request(&vec![0u8; REDEEM_REQUEST_BYTES + 1]), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg, &rreq, &cd), Ok(expected_nf));

    // Malformed redeem request lengths.
    assert_eq!(finalize_redeem(&cfg, &[], &cd), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg, &rreq[..REDEEM_REQUEST_BYTES - 1], &cd), Err(Error::InvalidRequest));
    let mut too_long = rreq.clone();
    too_long.push(0);
    assert_eq!(finalize_redeem(&cfg, &too_long, &cd), Err(Error::InvalidRequest));

    // Wrong contexts, challenge digest, or anchor set (including reordered keys).
    assert_eq!(finalize_redeem(&cfg_wrong_iss, &rreq, &cd), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg_wrong_red, &rreq, &cd), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg, &rreq, &wrong_cd), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg_other_anchors, &rreq, &cd), Err(Error::InvalidRequest));
    assert_eq!(finalize_redeem(&cfg_reordered, &rreq, &cd), Err(Error::InvalidRequest));

    // Nullifier and proof byte tampering.
    for pos in [0, NF_BYTES - 1, NF_BYTES, NF_BYTES + REDEEM_PROOF_BYTES / 2, REDEEM_REQUEST_BYTES - 1] {
        let mut tampered = rreq.clone();
        tampered[pos] ^= 1;
        if pos >= NF_BYTES {
            assert_eq!(parse_unverified_redeem_request(&tampered), Ok(expected_nf));
        }
        assert_eq!(finalize_redeem(&cfg, &tampered, &cd), Err(Error::InvalidRequest), "tampered redeem byte {pos}");
    }
}

fn test_fixture() -> (Vec<SecretKey>, Context, Context, ChallengeDigest, Token) {
    let ctx_iss: Context = filled(0x11);
    let ctx_red: Context = filled(0x22);
    let cd: ChallengeDigest = filled(0x33);
    let sks: Vec<SecretKey> = (0..3).map(|u| SecretKey::new(&filled(0x60 + u))).collect();
    let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &filled(0x44));
    let resp = issue_response(&sks[1], &req, &ctx_iss).unwrap();
    let token = pending.finalize_issue(sks[1].public_key(), &resp).unwrap();
    (sks, ctx_iss, ctx_red, cd, token)
}

#[test]
fn multishow_distinct_nullifiers() {
    let (sks, ctx_iss, ctx_red, cd, token) = test_fixture();
    let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();
    let max_shows: ShowCount = 3;
    let cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, max_shows).unwrap();

    let mut nfs = HashSet::new();
    for show_index in 0..max_shows {
        let req = token.redeem_request_with_seed(&cfg, &cd, show_index, &filled(show_index as u8)).unwrap();
        let nf = finalize_redeem(&cfg, &req, &cd).expect("valid");
        assert!(nfs.insert(nf), "show_index {show_index} should yield a distinct nullifier");

        // Re-redeeming with the same show index and a different seed produces the exact same nullifier.
        let req_again =
            token.redeem_request_with_seed(&cfg, &cd, show_index, &filled(0x80 + show_index as u8)).unwrap();
        let nf_again = finalize_redeem(&cfg, &req_again, &cd).expect("valid");
        assert_eq!(nf_again, nf);
    }
    assert_eq!(nfs.len(), 3);
}

#[test]
fn multishow_wrong_max_shows_fails() {
    let (sks, ctx_iss, ctx_red, cd, token) = test_fixture();
    let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();
    let cfg3 = RedeemConfig::new(&anchors, ctx_iss, ctx_red, 3).unwrap();

    let req = token.redeem_request_with_seed(&cfg3, &cd, 0, &filled(0x55)).unwrap();
    assert!(finalize_redeem(&cfg3, &req, &cd).is_ok());
    for wrong_max in [1, 2, 4, 256, ShowCount::MAX] {
        let wrong_cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, wrong_max).unwrap();
        assert_eq!(
            finalize_redeem(&wrong_cfg, &req, &cd),
            Err(Error::InvalidRequest),
            "verifier with max_shows={wrong_max} must reject proof for max_shows=3"
        );
    }
}

#[test]
fn multishow_invalid_counts_rejected() {
    let (sks, ctx_iss, ctx_red, cd, token) = test_fixture();
    let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();
    let seed = filled(0x66);

    // max_shows == 0 rejected at RedeemConfig construction.
    assert_eq!(RedeemConfig::new(&anchors, ctx_iss, ctx_red, 0).err(), Some(Error::ZeroMaxShows));

    // show_index >= max_shows rejected on prover.
    for (show_index, max_shows) in [(1, 1), (3, 3), (5, 3), (256, 256), (ShowCount::MAX, ShowCount::MAX)] {
        let cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, max_shows).unwrap();
        assert_eq!(
            token.redeem_request_with_seed(&cfg, &cd, show_index, &seed),
            Err(Error::ShowIndexOutOfRange),
            "show_index={show_index}, max_shows={max_shows} must be rejected"
        );
    }
}

#[test]
fn multishow_boundaries() {
    let (sks, ctx_iss, ctx_red, cd, token) = test_fixture();
    let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();

    let cases = [
        (0, 1),
        (0, 256),
        (255, 256),
        (255, 257),
        (256, 257),
        (0, ShowCount::MAX),
        (0xFEFF, ShowCount::MAX),
        (0xFF00, ShowCount::MAX),
        (ShowCount::MAX - 1, ShowCount::MAX),
    ];
    for (idx, &(show_index, max_shows)) in cases.iter().enumerate() {
        let cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, max_shows).unwrap();
        let req = token.redeem_request_with_seed(&cfg, &cd, show_index, &filled(idx as u8)).unwrap();
        let nf = finalize_redeem(&cfg, &req, &cd)
            .unwrap_or_else(|_| panic!("boundary show_index={show_index}, max_shows={max_shows} must verify"));
        assert_eq!(nf, derive(&token.nf_key, &ctx_red, show_index));
    }
}

/// Plain GF(2^128) evaluator for `Qs` constraints, used to verify circuit soundness directly.
struct EvalQs {
    bits: Vec<Block>,
    unsatisfied: usize,
}

impl EvalQs {
    const ONE: Block = Block::from_u128_const(1);

    fn from_bytes(witness: &[u8]) -> Self {
        let bits = (0..8 * witness.len())
            .map(|i| if (witness[i / 8] >> (i % 8)) & 1 == 1 { Self::ONE } else { Block::ZERO })
            .collect();
        EvalQs { bits, unsatisfied: 0 }
    }
}

impl Qs for EvalQs {
    type Bit<const D: usize> = Block;
    type Val<const D: usize> = Block;

    fn witness_bit(&self, i: usize) -> Block {
        self.bits[i]
    }
    fn bit_const<const D: usize>(&self, b: bool) -> Block {
        if b { Self::ONE } else { Block::ZERO }
    }
    fn bit_add<const D: usize>(&self, a: &Block, b: &Block) -> Block {
        *a ^ *b
    }
    fn bit_add_one<const D: usize>(&self, a: &Block) -> Block {
        *a ^ Self::ONE
    }
    fn bit_lift<const D: usize, const E: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn bit_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn bit_to_val<const D: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn bit_val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn val_const<const D: usize>(&self, c: Block) -> Block {
        c
    }
    fn val_add<const D: usize>(&self, a: &Block, b: &Block) -> Block {
        *a ^ *b
    }
    fn val_lift<const D: usize, const E: usize>(&self, a: &Block) -> Block {
        *a
    }
    fn val_mul<const A: usize, const B: usize, const C: usize>(&self, a: &Block, b: &Block) -> Block {
        mul(*a, *b)
    }
    fn val_scale<const D: usize>(&self, c: Block, a: &Block) -> Block {
        mul(c, *a)
    }
    fn combine8<const D: usize>(&self, bits: &[Block; 8]) -> Block {
        let mut acc = Wide::from(bits[0]);
        for j in 1..8 {
            acc.add_mul(bits[j], EMBED_BASIS[j]);
        }
        acc.reduce()
    }
    fn add_constraint<const D: usize>(&mut self, x: &Block) {
        assert!(D <= QS_DEGREE);
        if !x.is_zero() {
            self.unsatisfied += 1;
        }
    }
}

#[test]
fn range_constraint_soundness() {
    let test_max_shows = [0u16, 1, 2, 3, 255, 256, 257, 0x7fff, 0x8000, 0xfeff, 0xff00, 0xfffe, 0xffff];
    for max_shows in test_max_shows {
        let mut indices = vec![0u16, 1, 254, 255, 256, 257, 0x7fff, 0x8000, 0xfeff, 0xff00, 0xfffe, 0xffff];
        for delta in [-2i32, -1, 0, 1, 2] {
            let v = max_shows as i32 + delta;
            if (0..=u16::MAX as i32).contains(&v) {
                indices.push(v as u16);
            }
        }
        indices.sort_unstable();
        indices.dedup();

        for show_index in indices {
            let honest_eq = u8::from((show_index >> 8) == (max_shows >> 8));
            for eq_byte in 0u8..=255 {
                let mut w = [0u8; 3];
                w[..2].copy_from_slice(&show_index.to_le_bytes());
                w[2] = eq_byte;
                let mut q = EvalQs::from_bytes(&w);
                add_bit_constraints(&mut q, 16);
                redeem::add_range_constraints(&mut q, 0, 2, max_shows);
                let expected_ok = show_index < max_shows && eq_byte == honest_eq;
                assert_eq!(
                    q.unsatisfied == 0,
                    expected_ok,
                    "show_index={show_index}, max_shows={max_shows}, eq_byte={eq_byte:#04x}"
                );
            }
        }
    }

    // Non-binary field elements in show_index, eq, or padding witness bits are rejected by constraints.
    for bad_bit in [0, 16, 17] {
        let mut q = EvalQs::from_bytes(&[0, 0, 1]);
        q.bits[bad_bit] = Block::from_u128_const(2);
        add_bit_constraints(&mut q, 16);
        redeem::add_range_constraints(&mut q, 0, 2, 1);
        assert!(q.unsatisfied > 0, "bad_bit={bad_bit}");
    }
}

#[test]
fn redeem_relation_forged_show_index_unsatisfied() {
    let (sks, ctx_iss, ctx_red, cd, token) = test_fixture();
    let anchors = AnchorSet::new(sks.iter().map(|sk| sk.public_key())).unwrap();
    let chal2 = [0x42u8; QS_CHALLENGE_BYTES];

    // Honest witness satisfies all constraints of RedeemRelation.
    let honest_nf = derive(&token.nf_key, &ctx_red, 2);
    let honest_w = redeem::encode_redeem_witness(&token.nf_key, &ctx_iss, &ctx_red, &token.r, &token.s, 1, 2, 3);
    let honest_rel = redeem::RedeemRelation(RedeemInstance {
        anchors: &anchors.keys,
        nf: honest_nf,
        ctx_iss,
        ctx_red,
        challenge_digest: cd,
        max_shows: 3,
    });
    let mut q = EvalQs::from_bytes(&honest_w);
    honest_rel.constraints(&mut q, &chal2);
    assert_eq!(q.unsatisfied, 0);

    // Forged witnesses with show_index >= max_shows (including max_shows = 0 and u16::MAX wraparound)
    // fail RedeemRelation::constraints for every possible eq_byte value.
    for (show_index, max_shows) in [(0, 0), (1, 1), (3, 3), (4, 3), (ShowCount::MAX, ShowCount::MAX)] {
        let forged_nf = derive(&token.nf_key, &ctx_red, show_index);
        let mut forged_w = redeem::encode_redeem_witness(
            &token.nf_key,
            &ctx_iss,
            &ctx_red,
            &token.r,
            &token.s,
            1,
            show_index,
            max_shows,
        );
        let rel = redeem::RedeemRelation(RedeemInstance {
            anchors: &anchors.keys,
            nf: forged_nf,
            ctx_iss,
            ctx_red,
            challenge_digest: cd,
            max_shows,
        });
        for eq_byte in [0u8, 1u8] {
            forged_w[redeem::REDEEM_WIT_OFF_EQ] = eq_byte;
            let mut q = EvalQs::from_bytes(&forged_w);
            rel.constraints(&mut q, &chal2);
            assert!(
                q.unsatisfied > 0,
                "forged witness with show_index={show_index}, max_shows={max_shows}, eq={eq_byte} must fail constraints"
            );
        }
    }
}

#[test]
fn serialization_roundtrip_and_validation() {
    let ctx_iss: Context = [0x11; CTX_BYTES];
    let wrong_ctx: Context = [0x99; CTX_BYTES];
    let ctx_red: Context = [0x22; CTX_BYTES];
    let cd: ChallengeDigest = [0x33; CHALLENGE_DIGEST_BYTES];
    let sk = SecretKey::new(&[0x44; SECRET_KEY_BYTES]);
    let pk = sk.public_key();
    let anchors = AnchorSet::new([pk]).unwrap();

    // PendingToken roundtrip, redacted Debug, length checks, and tamper detection.
    assert_eq!(PENDING_TOKEN_BYTES, 32);
    let (pending, req) = issue::issue_request_with_seed(&ctx_iss, &[0x55; SEED_BYTES]);
    assert_eq!(format!("{pending:?}"), "PendingToken { .. }");
    let pending_bytes = pending.to_bytes();
    assert_eq!(
        PendingToken::from_bytes(&pending_bytes[..PENDING_TOKEN_BYTES - 1], &ctx_iss).unwrap_err(),
        Error::InvalidEncoding
    );
    assert_eq!(
        PendingToken::from_bytes(&[0u8; PENDING_TOKEN_BYTES + 1], &ctx_iss).unwrap_err(),
        Error::InvalidEncoding
    );
    let pending2 = PendingToken::from_bytes(&pending_bytes, &ctx_iss).unwrap();
    assert_eq!(pending2.to_bytes(), pending_bytes);

    let resp = issue_response(&sk, &req, &ctx_iss).unwrap();
    // Deserializing with the wrong ctx_iss or flipping any field recomputes a different commitment.
    let bad_ctx_pending = PendingToken::from_bytes(&pending_bytes, &wrong_ctx).unwrap();
    assert_eq!(bad_ctx_pending.finalize_issue(pk, &resp).unwrap_err().1, Error::InvalidResponse);
    for off in [0, NF_KEY_BYTES] {
        let mut tampered = pending_bytes;
        tampered[off] ^= 1;
        let bad_pending = PendingToken::from_bytes(&tampered, &ctx_iss).unwrap();
        let (_, err) = bad_pending.finalize_issue(pk, &resp).unwrap_err();
        assert_eq!(err, Error::InvalidResponse);
    }
    let token = pending2.finalize_issue(pk, &resp).unwrap();
    assert_eq!(format!("{token:?}"), "Token { .. }");

    // Token roundtrip and length checks.
    let token_bytes = token.to_bytes();
    assert_eq!(Token::from_bytes(&token_bytes[..TOKEN_BYTES - 1]).unwrap_err(), Error::InvalidEncoding);
    assert_eq!(Token::from_bytes(&[0u8; TOKEN_BYTES + 1]).unwrap_err(), Error::InvalidEncoding);
    let token2 = Token::from_bytes(&token_bytes).unwrap();
    assert_eq!(token2.to_bytes(), token_bytes);

    let cfg = RedeemConfig::new(&anchors, ctx_iss, ctx_red, 1).unwrap();
    let rreq = token2.redeem_request_with_seed(&cfg, &cd, 0, &[0x66; SEED_BYTES]).unwrap();
    let nf = finalize_redeem(&cfg, &rreq, &cd).unwrap();
    assert_eq!(nf, derive(&token.nf_key, &ctx_red, 0));
}
