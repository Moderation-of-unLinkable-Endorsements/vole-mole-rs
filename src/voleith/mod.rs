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

//! The VOLE-in-the-Head proof system of FAEST v3 (with CRT VOLE masks), generic over the relation
//! being proven.
//!
//! The following features are added on top:
//!
//! 1. Delayed instance binding: Proof generation has two steps: VOLE generation, followed by a
//!    commit-and-prove step. In FAEST, the instance is bound at VOLE generation. In other
//!    applications, like PomFRIT, the instance may not be known until the second step.
//!
//! 2. Partial witness binding: The prover provides a prefix of the witness to VOLE generation and
//!    the rest to the commit-and-prove step. The prefix is hashed into the prover's seed, and its
//!    correction is written to the proof, committing the prover to it.
//!
//! 3. Challenge binders: The application may provide additional data to bind at each step of proof
//!    generation.
//!
//! 4. Challenge-dependent constraints: The relation's constraints are given the challenge chal2,
//!    which is derived after the prover is committed to the entire witness. The relation may use it
//!    to derive public randomness, e.g., to replace a set of constraints by a random linear
//!    combination of them.

pub mod aes;
pub mod bavc;
pub mod block;
pub mod crt;
mod crt_tables;
pub mod gf128;
pub mod hash;
pub mod kos;
pub mod params;
pub mod qs;
pub mod vole;

use core::marker::PhantomData;

use block::Block;
use hash::{Shake128, Shake128X4};
use params::{
    COMMIT_CHECK_BYTES, Layout, QS_CHALLENGE_BYTES, QS_PROOF_BYTES, VOLE_CHECK_CHALLENGE_BYTES, VOLE_CHECK_PROOF_BYTES,
};
pub use params::{Em128f, ParamSet};
use qs::Qs;

pub type Dst = [u8; 7];

pub const PROVE_SEED_BYTES: usize = 16;
/// The prover's randomness (rho).
pub type ProveSeed = [u8; PROVE_SEED_BYTES];

pub const fn make_dst(protocol: &[u8; 4], version: u8, purpose: u8, index: u8) -> Dst {
    [protocol[0], protocol[1], protocol[2], protocol[3], version, purpose, index]
}

/// A relation, together with the instance being proven.
pub trait Relation {
    /// The VOLEitH parameter set.
    type Params: ParamSet;
    const WITNESS_BYTES: usize;
    /// Length of the prefix of the witness given to VOLE generation (see [`vole_gen`]). The rest is
    /// given to [`prove_commit`]. Defaults to the whole witness, as in FAEST, in which case
    /// [`prove_commit`] gets an empty suffix.
    const WITNESS_PREFIX_BYTES: usize = Self::WITNESS_BYTES;
    const DST: Dst;
    const LAYOUT: Layout = Layout::new::<Self::Params>(Self::WITNESS_BYTES);

    fn hash_instance(&self, h: &mut Shake128);
    fn constraints<Q: Qs>(&self, qs: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]);
}

pub const fn proof_bytes<R: Relation>() -> usize {
    R::LAYOUT.proof_bytes
}

fn hash_mu<R: Relation>(inst: Option<&R>) -> [u8; 32] {
    let mut h = Shake128::new();
    if let Some(inst) = inst {
        inst.hash_instance(&mut h);
    }
    h.update(&R::DST).update_byte(if inst.is_some() { 8 } else { 8 + 4 });
    h.finalize()
}

fn hash_iv(iv_pre: &[u8], mu: &[u8; 32]) -> Block {
    let mut h = Shake128::new();
    h.update(iv_pre).update(mu).update_byte(4);
    Block::from_bytes(&h.finalize())
}

fn hash_chal1(
    p: &Layout,
    mu: &[u8; 32],
    check: &[u8; COMMIT_CHECK_BYTES],
    proof: &[u8],
    chal1_binder: &[u8],
) -> [u8; VOLE_CHECK_CHALLENGE_BYTES] {
    let mut h = Shake128::new();
    h.update(mu)
        .update(check)
        .update(&proof[p.off_corrections..p.off_vole_check])
        .update(&proof[p.off_iv_pre..p.off_iv_pre + 16])
        .update(chal1_binder)
        .update_byte(9);
    h.finalize()
}

fn finish_chal2<R: Relation>(
    mut h: Shake128,
    inst: &R,
    delayed_instance: bool,
    chal2_binder: &[u8],
    correction: &[u8],
) -> [u8; QS_CHALLENGE_BYTES] {
    if delayed_instance {
        h.update(&hash_mu(Some(inst)));
    }
    h.update(chal2_binder).update(correction).update_byte(10);
    h.finalize()
}

/// Whether the bits of Delta beyond `DELTA_BITS` are zero.
fn grinding_ok<P: ParamSet>(delta: &[u8; 16]) -> bool {
    u128::from_le_bytes(*delta) >> P::DELTA_BITS == 0
}

/// The prover's state between [`vole_gen`] and [`prove_commit`].
pub struct PendingProof<R> {
    proof: Vec<u8>,
    pv: vole::ProverVole,
    /// The chal2 hash, up to the VOLE check.
    h2: Shake128,
    delayed_instance: bool,
    /// The witness prefix, then the suffix after [`prove_commit`].
    witness: Vec<u8>,
    _relation: PhantomData<R>,
}

/// Prove knowledge of a witness for the instance.
/// When using partial witness binding, `rho` must be fresh for every proof; see [`vole_gen`].
pub fn prove<R: Relation>(inst: &R, witness: &[u8], rho: &ProveSeed) -> Vec<u8> {
    let (prefix, suffix) = witness.split_at(R::WITNESS_PREFIX_BYTES);
    let pending = vole_gen(Some(inst), prefix, rho, &[]);
    prove_commit(inst, suffix, pending, &[])
}

/// The VOLE generation step of proof generation. If the instance is given, then it's bound to the
/// proof at this step, as in FAEST. Otherwise, it's bound in [`prove_commit`] ("delayed instance
/// binding"). `witness_prefix` is the first [`Relation::WITNESS_PREFIX_BYTES`] of the witness. It's
/// hashed into the prover's seed, and the prover is committed to it by the end of this step. The
/// verifier must agree on `chal1_binder`.
///
/// When using partial witness binding, `rho` must be fresh for every call. Unlike in full-witness
/// FAEST, the witness suffix is not hashed into the seed. Reusing `rho` with the same prefix and
/// instance binding can reuse the VOLE mask, so the corrections reveal the XOR of the two suffixes.
pub fn vole_gen<R: Relation>(
    inst: Option<&R>,
    witness_prefix: &[u8],
    rho: &ProveSeed,
    chal1_binder: &[u8],
) -> PendingProof<R> {
    const { assert!(0 < R::WITNESS_PREFIX_BYTES && R::WITNESS_PREFIX_BYTES <= R::WITNESS_BYTES) };
    let p = R::LAYOUT;
    assert_eq!(witness_prefix.len(), R::WITNESS_PREFIX_BYTES);
    let mut proof = vec![0u8; p.proof_bytes];

    let mu = hash_mu(inst);
    let seed_iv_pre: [u8; 32] = {
        let mut h = Shake128::new();
        h.update(witness_prefix).update(&mu).update(rho).update_byte(3);
        h.finalize()
    };
    let seed = Block::load(&seed_iv_pre[..16]);
    let iv_pre = &seed_iv_pre[16..];
    proof[p.off_iv_pre..p.off_iv_pre + 16].copy_from_slice(iv_pre);
    let iv = hash_iv(iv_pre, &mu);

    let (pv, check) = vole::commit::<R::Params>(&p, seed, iv, &mut proof);
    let chal1 = hash_chal1(&p, &mu, &check, &proof, chal1_binder);

    let mut h2 = Shake128::new();
    h2.update(&chal1);
    let u = pv.u_bytes();
    kos::sender(
        &chal1,
        &u[..p.corr_bytes],
        &pv.v[..p.corr_rows],
        &pv.u_mask,
        &pv.v_mask,
        &mut proof[p.off_vole_check..p.off_vole_check + VOLE_CHECK_PROOF_BYTES],
        &mut h2,
    );
    let corr = &mut proof[p.off_correction..p.off_correction + witness_prefix.len()];
    for (c, (a, b)) in corr.iter_mut().zip(u.iter().zip(witness_prefix)) {
        *c = a ^ b;
    }

    let mut witness = Vec::with_capacity(p.witness_bytes);
    witness.extend_from_slice(witness_prefix);
    PendingProof { proof, pv, h2, delayed_instance: inst.is_none(), witness, _relation: PhantomData }
}

/// The commit-and-prove step of proof generation. Returns the proof. `witness_suffix` is the rest
/// of the witness after the prefix given to [`vole_gen`]. The verifier must agree on
/// `chal2_binder`.
pub fn prove_commit<R: Relation>(
    inst: &R,
    witness_suffix: &[u8],
    pending: PendingProof<R>,
    chal2_binder: &[u8],
) -> Vec<u8> {
    let p = R::LAYOUT;
    let PendingProof { mut proof, pv, h2, delayed_instance, mut witness, .. } = pending;
    assert_eq!(witness.len() + witness_suffix.len(), p.witness_bytes);
    witness.extend_from_slice(witness_suffix);

    let u = pv.u_bytes();
    let corr = &mut proof[p.off_correction..p.off_correction + p.witness_bytes];
    for i in R::WITNESS_PREFIX_BYTES..p.witness_bytes {
        corr[i] = u[i] ^ witness[i];
    }
    let chal2 = finish_chal2(h2, inst, delayed_instance, chal2_binder, corr);

    let mut qs = qs::Prover::new(&witness, &pv.v, &chal2);
    inst.constraints(&mut qs, &chal2);
    let qs_check = qs.prove(&pv.u_mask, &pv.v_mask, &mut proof[p.off_qs_proof..p.off_open]);

    // Grinding.
    let mut gh = Shake128X4::new();
    gh.update_1(&chal2);
    gh.update_1(&qs_check);
    gh.update_1(&proof[p.off_qs_proof..p.off_open]);
    let mut ctr = 0u32;
    loop {
        let mut g = gh.clone();
        let c: [[u8; 5]; 4] = core::array::from_fn(|i| {
            let mut b = [0u8; 5];
            b[..4].copy_from_slice(&(ctr + i as u32).to_le_bytes());
            b[4] = 11;
            b
        });
        g.update([&c[0], &c[1], &c[2], &c[3]]);
        let mut d = [[0u8; 16]; 4];
        let [d0, d1, d2, d3] = &mut d;
        g.squeeze([d0, d1, d2, d3]);
        for (i, delta) in d.iter().enumerate() {
            if !grinding_ok::<R::Params>(delta) {
                continue;
            }
            if bavc::open::<R::Params>(&pv.com, delta, &mut proof[p.off_open..p.off_delta]) {
                proof[p.off_delta..p.off_delta + 16].copy_from_slice(delta);
                proof[p.off_ctr..p.off_ctr + 4].copy_from_slice(&(ctr + i as u32).to_le_bytes());
                return proof;
            }
        }
        ctr = ctr.checked_add(4).expect("VOLEitH: grinding failed");
    }
}

/// The verifier's state between [`vole_reconstruct`] and [`verify_commit`], borrowing the proof
/// that was used to reconstruct the VOLE keys.
pub struct PendingVerification<'a, R> {
    proof: &'a [u8],
    vv: vole::VerifierVole,
    chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES],
    delayed_instance: bool,
    _relation: PhantomData<R>,
}

/// Verify a proof for the instance.
pub fn verify<R: Relation>(inst: &R, proof: &[u8]) -> bool {
    vole_reconstruct(proof, Some(inst), &[]).is_some_and(|pending| verify_commit(inst, pending, &[]))
}

/// Reconstruct the verifier's VOLE keys from the proof, the counterpart of [`vole_gen`]. The
/// instance must be given if and only if the prover gave it to [`vole_gen`]. Returns `None` if the
/// proof is invalid.
pub fn vole_reconstruct<'a, R: Relation>(
    proof: &'a [u8],
    inst: Option<&R>,
    chal1_binder: &[u8],
) -> Option<PendingVerification<'a, R>> {
    let p = R::LAYOUT;
    if proof.len() != p.proof_bytes {
        return None;
    }
    let delta_bytes: &[u8; 16] = proof[p.off_delta..p.off_delta + 16].try_into().unwrap();
    if !grinding_ok::<R::Params>(delta_bytes) {
        return None;
    }

    let mu = hash_mu(inst);
    let iv = hash_iv(&proof[p.off_iv_pre..p.off_iv_pre + 16], &mu);
    let (vv, check) = vole::reconstruct::<R::Params>(&p, iv, proof)?;
    let chal1 = hash_chal1(&p, &mu, &check, proof, chal1_binder);
    Some(PendingVerification { proof, vv, chal1, delayed_instance: inst.is_none(), _relation: PhantomData })
}

/// Finish verifying the proof for the instance, the counterpart of [`prove_commit`].
pub fn verify_commit<R: Relation>(inst: &R, pending: PendingVerification<'_, R>, chal2_binder: &[u8]) -> bool {
    let p = R::LAYOUT;
    let PendingVerification { proof, mut vv, chal1, delayed_instance, .. } = pending;

    let mut h2 = Shake128::new();
    h2.update(&chal1);
    kos::receiver(
        &chal1,
        vv.delta,
        &vv.q[..p.corr_rows],
        &vv.q_mask,
        &proof[p.off_vole_check..p.off_vole_check + VOLE_CHECK_PROOF_BYTES],
        &mut h2,
    );
    let corr = &proof[p.off_correction..p.off_correction + p.witness_bytes];
    let chal2 = finish_chal2(h2, inst, delayed_instance, chal2_binder, corr);

    for (i, q) in vv.q[..p.corr_rows].iter_mut().enumerate() {
        *q ^= vv.delta & Block::mask(((corr[i / 8] >> (i % 8)) & 1) as u64);
    }

    let qs_proof = &proof[p.off_qs_proof..p.off_qs_proof + QS_PROOF_BYTES];
    let mut qs = qs::Verifier::new(&vv.q, vv.delta, &chal2);
    inst.constraints(&mut qs, &chal2);
    let qs_check = qs.verify(&vv.q_mask, qs_proof);

    let delta_bytes = &proof[p.off_delta..p.off_delta + 16];
    let mut h3 = Shake128::new();
    h3.update(&chal2).update(&qs_check).update(qs_proof).update(&proof[p.off_ctr..p.off_ctr + 4]).update_byte(11);
    let delta_check: [u8; 16] = h3.finalize();
    delta_check == delta_bytes
}

#[cfg(test)]
mod tests {
    use super::gf128::embed8;
    use super::params::Em128s;
    use super::*;

    /// Knowledge of w with w[0] * w[1] = inst[0] in GF(2^8) and all bits being bits.
    struct Toy<P>(u8, PhantomData<P>);
    impl<P: ParamSet> Relation for Toy<P> {
        type Params = P;
        const WITNESS_BYTES: usize = 32;
        const DST: Dst = *b"toy\0\0\0\0";
        fn hash_instance(&self, h: &mut Shake128) {
            h.update_byte(self.0);
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 * Self::WITNESS_BYTES {
                let b = qs.witness_bit(i);
                qs.add_bit_constraint(&b);
            }
            let a = qs.witness_byte(0);
            let b = qs.witness_byte(1);
            let ab = qs.val_mul::<1, 1, 2>(&a, &b);
            let c = qs.val_const::<2>(embed8(self.0));
            let x = qs.val_add(&ab, &c);
            let x9 = qs.val_lift::<2, 9>(&x);
            qs.add_constraint(&x9);
            let bit = qs.witness_bit(17);
            let y = qs.bit_val_mul::<1, 2, 3>(&bit, &x);
            qs.add_constraint(&y);
        }
    }

    fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
        let mut r = 0;
        while b != 0 {
            if b & 1 != 0 {
                r ^= a;
            }
            a = (a << 1) ^ if a & 0x80 != 0 { 0x1b } else { 0 };
            b >>= 1;
        }
        r
    }

    fn roundtrip<P: ParamSet>() {
        let w: Vec<u8> = (0..32u8).map(|i| i.wrapping_mul(37) ^ 0x5a).collect();
        let inst = Toy::<P>(gf256_mul(w[0], w[1]), PhantomData);
        let proof = prove(&inst, &w, &[7; 16]);
        assert!(verify(&inst, &proof));
        assert!(!verify(&Toy::<P>(inst.0 ^ 1, PhantomData), &proof));
        let l = Toy::<P>::LAYOUT;
        for off in
            [0, l.off_cmult + 1, l.off_vole_check + 3, l.off_qs_proof + 5, l.off_correction, l.off_open + 7, l.off_ctr]
        {
            let mut bad = proof.clone();
            bad[off] ^= 1;
            assert!(!verify(&inst, &bad), "tamper at {off}");
        }
        // Delta with a nonzero grinding bit.
        let mut bad = proof.clone();
        bad[l.off_delta + 15] ^= 0x80;
        assert!(!verify(&inst, &bad));
        assert!(!verify(&inst, &proof[..proof.len() - 1]));
    }

    #[test]
    fn roundtrip_128f() {
        roundtrip::<Em128f>();
    }

    #[test]
    fn roundtrip_128s() {
        roundtrip::<Em128s>();
    }

    #[test]
    fn proof_sizes() {
        assert_eq!(Layout::new::<Em128f>(847).proof_bytes, 17319);
        assert_eq!(Layout::new::<Em128s>(847).proof_bytes, 12013);
    }

    /// Toy relation for voleith test vectors: knowledge of w with w[2k] * w[2k + 1] = x[k] in
    /// GF(2^8) for each k, and all bits being bits. The products are checked as a random linear
    /// combination with coefficients derived from chal2.
    struct KatToy<P, const PREFIX: usize>([u8; 16], PhantomData<P>);
    impl<P: ParamSet, const PREFIX: usize> Relation for KatToy<P, PREFIX> {
        type Params = P;
        const WITNESS_BYTES: usize = 32;
        const WITNESS_PREFIX_BYTES: usize = PREFIX;
        const DST: Dst = *b"voletoy";
        fn hash_instance(&self, h: &mut Shake128) {
            h.update(&self.0);
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 * Self::WITNESS_BYTES {
                let b = qs.witness_bit(i);
                qs.add_bit_constraint(&b);
            }
            let mut h = Shake128::new();
            h.update(chal2).update(b"comb");
            let l: [u8; 16 * 16] = h.finalize();
            let mut sum = qs.val_const::<2>(Block::ZERO);
            let mut e0 = None;
            for k in 0..16 {
                let a = qs.witness_byte(2 * k);
                let b = qs.witness_byte(2 * k + 1);
                let ab = qs.val_mul::<1, 1, 2>(&a, &b);
                let e = qs.val_add(&ab, &qs.val_const::<2>(embed8(self.0[k])));
                e0.get_or_insert(e);
                sum = qs.val_add(&sum, &qs.val_scale(Block::load(&l[16 * k..]), &e));
            }
            qs.add_constraint(&sum);
            let bit = qs.witness_bit(17);
            let y = qs.bit_val_mul::<1, 2, 3>(&bit, &e0.unwrap());
            qs.add_constraint(&y);
        }
    }

    fn check_kat<P: ParamSet, const PREFIX: usize>(case: usize, r: &crate::kat::Record) {
        use crate::kat::*;
        let inst = KatToy::<P, PREFIX>(arr(get(r, "instance")), PhantomData);
        let w = unhex(get(r, "witness"));
        let rho = arr(get(r, "rho"));
        let delayed = get(r, "delayed_instance") == "1";
        let b1 = unhex(get(r, "chal1_binder"));
        let b2 = unhex(get(r, "chal2_binder"));
        let bound = |delayed: bool| if delayed { None } else { Some(&inst) };

        let pending = vole_gen(bound(delayed), &w[..PREFIX], &rho, &b1);
        let proof = prove_commit(&inst, &w[PREFIX..], pending, &b2);
        check_request(&format!("case {case}: proof"), &proof, &unhex(get(r, "proof")), 0, KatToy::<P, PREFIX>::LAYOUT);

        let verify2 = |delayed: bool, b1: &[u8], b2: &[u8]| {
            vole_reconstruct(&proof, bound(delayed), b1).is_some_and(|v| verify_commit(&inst, v, b2))
        };
        assert!(verify2(delayed, &b1, &b2), "case {case}: verify");
        assert!(!verify2(!delayed, &b1, &b2), "case {case}: verify with the instance bound in the wrong step");
        assert!(!verify2(delayed, b"x", &b2), "case {case}: verify with the wrong chal1 binder");
        assert!(!verify2(delayed, &b1, b"x"), "case {case}: verify with the wrong chal2 binder");
        if b1 != b2 {
            assert!(!verify2(delayed, &b2, &b1), "case {case}: verify with swapped binders");
        }
        if !delayed && PREFIX == 32 && b1.is_empty() && b2.is_empty() {
            assert_eq!(prove(&inst, &w, &rho), proof, "case {case}: prove");
            assert!(verify(&inst, &proof), "case {case}: verify");
        }
    }

    #[test]
    fn voleith_kat() {
        let recs = crate::kat::records(include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/testdata/voleith_kat.txt")));
        assert_eq!(recs.len(), 10);
        for (case, r) in recs.iter().enumerate() {
            match (crate::kat::get(r, "params"), crate::kat::get(r, "witness_prefix_bytes")) {
                ("128f", "32") => check_kat::<Em128f, 32>(case, r),
                ("128f", "16") => check_kat::<Em128f, 16>(case, r),
                ("128s", "32") => check_kat::<Em128s, 32>(case, r),
                ("128s", "16") => check_kat::<Em128s, 16>(case, r),
                other => panic!("case {case}: unexpected {other:?}"),
            }
        }
    }

    struct KatCase {
        delayed_instance: bool,
        partial_witness: bool,
        chal1_binder: &'static [u8],
        chal2_binder: &'static [u8],
    }

    const KAT_CASES: [KatCase; 5] = {
        const fn case(delayed_instance: bool, partial_witness: bool, binders: bool) -> KatCase {
            let (chal1_binder, chal2_binder): (&[u8], &[u8]) =
                if binders { (b"chal1 binder", b"a longer chal2 binder") } else { (b"", b"") };
            KatCase { delayed_instance, partial_witness, chal1_binder, chal2_binder }
        }
        [
            case(false, false, false),
            case(true, false, false),
            case(false, true, false),
            case(false, false, true),
            case(true, true, true),
        ]
    };

    fn kat_proof<P: ParamSet, const PREFIX: usize>(c: &KatCase, x: [u8; 16], w: &[u8; 32], rho: &ProveSeed) -> Vec<u8> {
        let inst = KatToy::<P, PREFIX>(x, PhantomData);
        let bound = |delayed: bool| if delayed { None } else { Some(&inst) };
        let pending = vole_gen(bound(c.delayed_instance), &w[..PREFIX], rho, c.chal1_binder);
        let proof = prove_commit(&inst, &w[PREFIX..], pending, c.chal2_binder);
        let pending = vole_reconstruct(&proof, bound(c.delayed_instance), c.chal1_binder);
        assert!(pending.is_some_and(|v| verify_commit(&inst, v, c.chal2_binder)), "generated proof verifies");
        proof
    }

    fn generate_kat() -> String {
        use crate::kat::{filled, hex};
        let mut out = String::from(
            "# VOLEitH KATs, generated from cloudflareresearch/vole-mole by tools/gen_voleith_kat.py.\n\
             # The relation is the toy relation of src/voleith/mod.rs (DST \"voletoy\"), proven with VOLE generation\n\
             # (with the instance unless delayed_instance is 1, the first witness_prefix_bytes of the witness, and\n\
             # chal1_binder), then commit-and-prove (with the instance, the rest of the witness, and chal2_binder).\n\
             # Fields are hex bytes, except params, delayed_instance and witness_prefix_bytes. Empty binders have no value.\n",
        );
        for (name, is_128f) in [("128f", true), ("128s", false)] {
            for (i, c) in KAT_CASES.iter().enumerate() {
                let w: [u8; 32] = filled(0x20 * i as u8 + 0x11);
                let rho: ProveSeed = filled(0x10 * i as u8);
                let x: [u8; 16] = core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1]));
                let proof = match (is_128f, c.partial_witness) {
                    (true, false) => kat_proof::<Em128f, 32>(c, x, &w, &rho),
                    (true, true) => kat_proof::<Em128f, 16>(c, x, &w, &rho),
                    (false, false) => kat_proof::<Em128s, 32>(c, x, &w, &rho),
                    (false, true) => kat_proof::<Em128s, 16>(c, x, &w, &rho),
                };
                let field =
                    |key: &str, v: &[u8]| if v.is_empty() { format!("{key}\n") } else { format!("{key} {}\n", hex(v)) };
                out += &format!(
                    "\nparams {name}\ndelayed_instance {}\nwitness_prefix_bytes {}\n",
                    c.delayed_instance as u8,
                    if c.partial_witness { 16 } else { 32 }
                );
                out += &field("rho", &rho);
                out += &field("witness", &w);
                out += &field("instance", &x);
                out += &field("chal1_binder", c.chal1_binder);
                out += &field("chal2_binder", c.chal2_binder);
                out += &field("proof", &proof);
            }
        }
        out
    }

    #[test]
    fn voleith_kat_is_generated() {
        crate::kat::check_or_regenerate("voleith_kat.txt", &generate_kat());
    }

    /// The part of the proof written by VOLE generation.
    fn vole_gen_output<R: Relation>(pending: &PendingProof<R>) -> Vec<u8> {
        let p = R::LAYOUT;
        let proof = &pending.proof;
        [&proof[..p.off_correction + R::WITNESS_PREFIX_BYTES], &proof[p.off_iv_pre..p.off_iv_pre + 16]].concat()
    }

    #[test]
    fn vole_gen_binding() {
        type R = KatToy<Em128f, 16>;
        let w: Vec<u8> = (0..32u8).collect();
        let x = |b| KatToy::<Em128f, 16>([b; 16], PhantomData);
        let gen_out = |inst: Option<&R>, w: &[u8], b1: &[u8]| vole_gen_output(&vole_gen(inst, &w[..16], &[1; 16], b1));
        let base = gen_out(None, &w, b"");
        // With delayed instance binding, VOLE generation is independent of the instance, ...
        assert_eq!(base, vole_gen_output(&vole_gen::<R>(None, &w[..16], &[1; 16], b"")));
        // ... but not otherwise.
        assert_ne!(gen_out(Some(&x(0)), &w, b""), gen_out(Some(&x(1)), &w, b""));
        assert_ne!(base, gen_out(Some(&x(0)), &w, b""));
        // It depends on the witness prefix and chal1_binder, but not on the rest of the witness.
        let mut w2 = w.clone();
        w2[0] ^= 1;
        assert_ne!(base, gen_out(None, &w2, b""));
        assert_ne!(base, gen_out(None, &w, b"binder"));
        let mut w3 = w.clone();
        w3[16] ^= 1;
        assert_eq!(base, gen_out(None, &w3, b""));
        // Commit-and-prove leaves the output of VOLE generation as it is.
        let inst = KatToy::<Em128f, 16>(core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1])), PhantomData);
        let pending = vole_gen(None, &w[..16], &[1; 16], b"");
        let proof = prove_commit(&inst, &w[16..], pending, b"binder");
        assert!(vole_reconstruct(&proof, None, b"").is_some_and(|v| verify_commit(&inst, v, b"binder")));
        let p = R::LAYOUT;
        assert_eq!(base, [&proof[..p.off_correction + 16], &proof[p.off_iv_pre..p.off_iv_pre + 16]].concat());
    }
}
