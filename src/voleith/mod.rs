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
//!    applications, like PoMFRIT, the instance may not be known until the second step.
//!
//! 2. Partial witness binding: The prover provides a prefix of the witness to VOLE generation and
//!    the rest to the commit-and-prove step. The prefix is hashed into the prover's seed, and its
//!    correction is written to the proof. The correction is only hashed into chal2, so to commit
//!    the prover to the prefix before the commit-and-prove step, the application must bind the
//!    digest of VOLE generation ([`PendingProof::vole_gen_digest`]) to its instance.
//!
//! 3. Challenge binders: The application may provide additional data to bind at each step of proof
//!    generation.
//!
//! 4. Challenge-dependent constraints: The relation's constraints are given the challenge chal2,
//!    which is derived after the prover is committed to the entire witness. The relation may use it
//!    to derive public randomness, e.g., to replace a set of constraints by a random linear
//!    combination of them.
//!
//! 5. Separate CRT label rows: By default, CRT VOLE masks take their 128 gate label rows from
//!    separate corrected VOLE rows after the witness rather than reusing the first 128 witness
//!    bits. This adds `(TAU - 1) * 16` bytes per proof and breaks compatibility with FAEST
//!    signatures unless a relation enables witness reuse.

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

use crate::dst::Dst;
use block::Block;
use hash::{Shake128, Shake128X4};
use params::{
    COMMIT_CHECK_BYTES, Layout, MAX_QS_DEGREE, QS_CHALLENGE_BYTES, VOLE_CHECK_CHALLENGE_BYTES, VOLE_CHECK_PROOF_BYTES,
};
pub use params::{Em128f, Faest128f, ParamSet};
use qs::Qs;

pub const PROVE_SEED_BYTES: usize = 16;
/// The prover's randomness (rho).
pub type ProveSeed = [u8; PROVE_SEED_BYTES];

pub(crate) const BINDER_BYTES: usize = 32;
pub(crate) type Binder = [u8; BINDER_BYTES];

pub(crate) const VOLE_GEN_DIGEST_BYTES: usize = 32;
pub(crate) type VoleGenDigest = [u8; VOLE_GEN_DIGEST_BYTES];

// FAEST transcript tags (no binder, instance bound at VOLE generation).
const MU_TAG: u8 = 8;
const CHAL1_TAG: u8 = 9;
const CHAL2_TAG: u8 = 10;

// The final bytes of the random oracle queries that aren't in FAEST.
const MU_DELAYED_TAG: u8 = 12;
const VOLE_GEN_DIGEST_TAG: u8 = 13;
const CHAL2_DELAYED_TAG: u8 = 14;

// Encode binder presence in the tag so it can't be confused with a longer correction.
const CHAL1_BINDER_TAG: u8 = 15;
const CHAL2_BINDER_TAG: u8 = 16;
const CHAL2_DELAYED_BINDER_TAG: u8 = 17;

/// A relation, together with the instance being proven.
pub trait Relation {
    /// The VOLEitH parameter set.
    type Params: ParamSet;
    /// Tag appended after [`Self::hash_instance`]. Use `None` when the instance
    /// encoding handles domain separation itself, e.g. for FAEST compatibility.
    /// Delayed binding requires `Some` because the instance is not yet available.
    const DST: Option<Dst>;
    /// The maximum degree of the constraints, between 2 and [`params::MAX_QS_DEGREE`]. It
    /// determines the number of VOLE masks and the length of the QuickSilver proof.
    const QS_DEGREE: usize;

    /// Whether to reuse the first 128 witness bits as the CRT VOLE gate label rows instead of
    /// allocating 128 separate corrected rows after the witness.
    ///
    /// **Security requirement:** setting this to `true` ties the CRT gate label offset to
    /// `witness[0..16]` via the public witness correction `d = u ^ w`, letting a verifier test a
    /// guess for `witness[0..16]` (and, with a correct guess, recover the CRT VOLE masks).
    /// For generic relations, only set
    /// this to `true` when `witness[0..16]` has 128 bits of uniform secret min-entropy unknown to
    /// the verifier (and the witness is at least 16 bytes). Leaving this `false` (the default) is
    /// safe for generic relations (such as PoMFRIT, where the witness does not begin with a 128-bit
    /// uniform secret) and adds bytes to the proof.
    ///
    /// The native FAEST v3-128f wire format specifically requires reuse with its
    /// restricted AES key distribution. This does not give a generic relation
    /// a uniform 128-bit prefix.
    const REUSE_CRT_WITNESS: bool = false;

    /// Length of the witness.
    fn witness_bytes(&self) -> usize;

    /// Length of the prefix of the witness given to VOLE generation (see [`vole_gen`]). The rest is
    /// given to [`prove_commit`]. Defaults to the whole witness, as in FAEST, in which case
    /// [`prove_commit`] gets an empty suffix.
    fn witness_prefix_bytes(&self) -> usize {
        self.witness_bytes()
    }

    /// Absorb an unambiguous encoding of the instance. Frame variable-length fields so their
    /// boundaries are recoverable. For `Binding::Instance`, the encoding must also determine
    /// `witness_bytes()`, either implicitly or by including the length.
    fn hash_instance(&self, h: &mut Shake128);
    fn constraints<Q: Qs>(&self, qs: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]);
}

/// The proof layout of the relation for a witness length.
pub const fn layout<R: Relation + ?Sized>(witness_bytes: usize) -> Layout {
    Layout::new::<R::Params>(witness_bytes, R::REUSE_CRT_WITNESS, R::QS_DEGREE)
}

/// The length of a proof of the relation for a witness length.
pub const fn proof_bytes<R: Relation + ?Sized>(witness_bytes: usize) -> usize {
    layout::<R>(witness_bytes).proof_bytes
}

/// When the instance is bound to the proof: at VOLE generation, as in FAEST, or in the
/// commit-and-prove step ("delayed instance binding"). See [`vole_gen`].
pub enum Binding<'a, R> {
    /// Bind the instance at VOLE generation.
    Instance(&'a R),

    /// Bind the instance in the commit-and-prove step. The instance may not be known yet, so VOLE
    /// generation is given the lengths of the whole witness and of the witness prefix instead.
    Delayed { witness_bytes: usize, witness_prefix_bytes: usize },
}

impl<R> Clone for Binding<'_, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R> Copy for Binding<'_, R> {}

impl<'a, R: Relation> Binding<'a, R> {
    fn instance(self) -> Option<&'a R> {
        match self {
            Binding::Instance(inst) => Some(inst),
            Binding::Delayed { .. } => None,
        }
    }

    fn witness_bytes(self) -> usize {
        match self {
            Binding::Instance(inst) => inst.witness_bytes(),
            Binding::Delayed { witness_bytes, .. } => witness_bytes,
        }
    }

    fn witness_prefix_bytes(self) -> usize {
        match self {
            Binding::Instance(inst) => inst.witness_prefix_bytes(),
            Binding::Delayed { witness_prefix_bytes, .. } => witness_prefix_bytes,
        }
    }

    fn mu(self) -> [u8; 32] {
        match self {
            Binding::Instance(inst) => hash_mu(inst),
            Binding::Delayed { witness_bytes, witness_prefix_bytes } => {
                let mut h = Shake128::new();
                h.update(&(witness_bytes as u32).to_le_bytes())
                    .update(&(witness_prefix_bytes as u32).to_le_bytes())
                    .update(&R::DST.expect("delayed binding requires a domain separation tag"))
                    .update_byte(MU_DELAYED_TAG);
                h.finalize()
            }
        }
    }
}

fn hash_mu<R: Relation>(inst: &R) -> [u8; 32] {
    let mut h = Shake128::new();
    inst.hash_instance(&mut h);
    if let Some(dst) = R::DST {
        h.update(&dst);
    }
    h.update_byte(MU_TAG);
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
    chal1_binder: Option<&Binder>,
) -> [u8; VOLE_CHECK_CHALLENGE_BYTES] {
    let mut h = Shake128::new();
    h.update(mu)
        .update(check)
        .update(&proof[p.off_corrections..p.off_vole_check])
        .update(&proof[p.off_iv_pre..p.off_iv_pre + 16]);
    if let Some(binder) = chal1_binder {
        h.update(binder).update_byte(CHAL1_BINDER_TAG);
    } else {
        h.update_byte(CHAL1_TAG);
    }
    h.finalize()
}

/// The digest of the output of VOLE generation: chal1 (which binds the VOLE commitment and
/// `iv_pre`), the VOLE check proof, and the correction of the witness prefix.
fn hash_vole_gen(
    p: &Layout,
    chal1: &[u8; VOLE_CHECK_CHALLENGE_BYTES],
    proof: &[u8],
    prefix_bytes: usize,
) -> VoleGenDigest {
    let mut h = Shake128::new();
    h.update(chal1)
        .update(&proof[p.off_vole_check..p.off_correction])
        .update(&proof[p.off_correction..p.off_correction + prefix_bytes])
        .update_byte(VOLE_GEN_DIGEST_TAG);
    h.finalize()
}

fn finish_chal2<R: Relation>(
    mut h: Shake128,
    inst: &R,
    delayed_instance: bool,
    chal2_binder: Option<&Binder>,
    correction: &[u8],
) -> [u8; QS_CHALLENGE_BYTES] {
    if delayed_instance {
        h.update(&hash_mu(inst));
    }
    let tag = if let Some(binder) = chal2_binder {
        h.update(binder);
        if delayed_instance { CHAL2_DELAYED_BINDER_TAG } else { CHAL2_BINDER_TAG }
    } else if delayed_instance {
        CHAL2_DELAYED_TAG
    } else {
        CHAL2_TAG
    };
    h.update(correction).update_byte(tag);
    h.finalize()
}

/// Whether the bits of Delta beyond `DELTA_BITS` are zero.
fn grinding_ok<P: ParamSet>(delta: &[u8; 16]) -> bool {
    u128::from_le_bytes(*delta) >> P::DELTA_BITS == 0
}

/// The prover's state between [`vole_gen`] and [`prove_commit`].
pub struct PendingProof<R> {
    layout: Layout,
    proof: Vec<u8>,
    pv: vole::ProverVole,
    chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES],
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
    let (prefix, suffix) = witness.split_at(inst.witness_prefix_bytes());
    let pending = vole_gen(Binding::Instance(inst), prefix, rho, None);
    prove_commit(inst, suffix, pending, None)
}

/// The VOLE generation step of proof generation. With [`Binding::Instance`], the instance is bound
/// to the proof at this step, as in FAEST. With [`Binding::Delayed`], it's bound in
/// [`prove_commit`]. `witness_prefix` is the first [`Relation::witness_prefix_bytes`] of the
/// witness. It's hashed into the prover's seed, and its correction is written to the proof, but
/// it's only bound by [`PendingProof::vole_gen_digest`] (and by chal2 in [`prove_commit`]). The
/// verifier must agree on `chal1_binder`.
///
/// When using partial witness binding, `rho` must be fresh for every call. Unlike in full-witness
/// FAEST, the witness suffix is not hashed into the seed. Reusing `rho` with the same prefix and
/// instance binding can reuse the VOLE mask, so the corrections reveal the XOR of the two suffixes.
pub fn vole_gen<R: Relation>(
    binding: Binding<'_, R>,
    witness_prefix: &[u8],
    rho: &ProveSeed,
    chal1_binder: Option<&Binder>,
) -> PendingProof<R> {
    let witness_bytes = binding.witness_bytes();
    assert!(!witness_prefix.is_empty() && witness_prefix.len() <= witness_bytes);
    assert!(u32::try_from(witness_bytes).is_ok());
    assert_eq!(witness_prefix.len(), binding.witness_prefix_bytes());
    let p = layout::<R>(witness_bytes);
    let mut proof = vec![0u8; p.proof_bytes];

    let mu = binding.mu();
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
    let delayed_instance = binding.instance().is_none();
    PendingProof { layout: p, proof, pv, chal1, h2, delayed_instance, witness, _relation: PhantomData }
}

impl<R> PendingProof<R> {
    /// The digest of the output of VOLE generation, which binds the VOLE commitment, `iv_pre`,
    /// chal1 (and thus mu and the chal1 binder), the VOLE check proof, and the correction of the
    /// witness prefix. An application that derives its instance from the output of VOLE generation
    /// must derive it from this digest.
    pub fn vole_gen_digest(&self) -> VoleGenDigest {
        hash_vole_gen(&self.layout, &self.chal1, &self.proof, self.witness.len())
    }
}

/// The commit-and-prove step of proof generation. Returns the proof. `witness_suffix` is the rest
/// of the witness after the prefix given to [`vole_gen`]. The verifier must agree on
/// `chal2_binder`.
pub fn prove_commit<R: Relation>(
    inst: &R,
    witness_suffix: &[u8],
    pending: PendingProof<R>,
    chal2_binder: Option<&Binder>,
) -> Vec<u8> {
    let PendingProof { layout: p, mut proof, pv, h2, delayed_instance, mut witness, .. } = pending;
    let prefix_bytes = witness.len();
    assert_eq!(p.witness_bytes, inst.witness_bytes());
    assert_eq!(prefix_bytes, inst.witness_prefix_bytes());
    assert_eq!(prefix_bytes + witness_suffix.len(), p.witness_bytes);
    witness.extend_from_slice(witness_suffix);

    let u = pv.u_bytes();
    let corr = &mut proof[p.off_correction..p.off_correction + p.witness_bytes];
    for i in prefix_bytes..p.witness_bytes {
        corr[i] = u[i] ^ witness[i];
    }
    let chal2 = finish_chal2(h2, inst, delayed_instance, chal2_binder, corr);

    const {
        assert!(R::QS_DEGREE >= 2 && R::QS_DEGREE <= MAX_QS_DEGREE);
    }
    let mut qs = qs::Prover::new(&witness, &pv.v[..p.witness_rows], &chal2, R::QS_DEGREE);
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
    layout: Layout,
    proof: &'a [u8],
    vv: vole::VerifierVole,
    chal1: [u8; VOLE_CHECK_CHALLENGE_BYTES],
    delayed_instance: bool,
    witness_prefix_bytes: usize,
    _relation: PhantomData<R>,
}

/// Verify a proof for the instance.
pub fn verify<R: Relation>(inst: &R, proof: &[u8]) -> bool {
    vole_reconstruct(proof, Binding::Instance(inst), None).is_some_and(|pending| verify_commit(inst, pending, None))
}

/// Reconstruct the verifier's VOLE keys from the proof, the counterpart of [`vole_gen`]. The
/// binding must be the same kind as the prover's: [`Binding::Instance`] if and only if the prover
/// bound the instance in [`vole_gen`]. Returns `None` if the proof is invalid.
pub fn vole_reconstruct<'a, R: Relation>(
    proof: &'a [u8],
    binding: Binding<'_, R>,
    chal1_binder: Option<&Binder>,
) -> Option<PendingVerification<'a, R>> {
    let witness_bytes = binding.witness_bytes();
    let witness_prefix_bytes = binding.witness_prefix_bytes();
    if witness_prefix_bytes == 0 || witness_prefix_bytes > witness_bytes || u32::try_from(witness_bytes).is_err() {
        return None;
    }
    let p = layout::<R>(witness_bytes);
    if proof.len() != p.proof_bytes {
        return None;
    }
    let delta_bytes: &[u8; 16] = proof[p.off_delta..p.off_delta + 16].try_into().unwrap();
    if !grinding_ok::<R::Params>(delta_bytes) {
        return None;
    }

    let mu = binding.mu();
    let iv = hash_iv(&proof[p.off_iv_pre..p.off_iv_pre + 16], &mu);
    let (vv, check) = vole::reconstruct::<R::Params>(&p, iv, proof)?;
    let chal1 = hash_chal1(&p, &mu, &check, proof, chal1_binder);
    let delayed_instance = binding.instance().is_none();
    Some(PendingVerification {
        layout: p,
        proof,
        vv,
        chal1,
        delayed_instance,
        witness_prefix_bytes,
        _relation: PhantomData,
    })
}

impl<R> PendingVerification<'_, R> {
    /// The digest of the output of VOLE generation; see [`PendingProof::vole_gen_digest`].
    pub fn vole_gen_digest(&self) -> VoleGenDigest {
        hash_vole_gen(&self.layout, &self.chal1, self.proof, self.witness_prefix_bytes)
    }
}

/// Finish verifying the proof for the instance, the counterpart of [`prove_commit`].
pub fn verify_commit<R: Relation>(
    inst: &R,
    pending: PendingVerification<'_, R>,
    chal2_binder: Option<&Binder>,
) -> bool {
    let PendingVerification { layout: p, proof, mut vv, chal1, delayed_instance, witness_prefix_bytes, .. } = pending;
    if inst.witness_bytes() != p.witness_bytes || inst.witness_prefix_bytes() != witness_prefix_bytes {
        return false;
    }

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

    for (i, q) in vv.q[..p.witness_rows].iter_mut().enumerate() {
        *q ^= vv.delta & Block::mask(((corr[i / 8] >> (i % 8)) & 1) as u64);
    }

    const {
        assert!(R::QS_DEGREE >= 2 && R::QS_DEGREE <= MAX_QS_DEGREE);
    }
    let qs_proof = &proof[p.off_qs_proof..p.off_open];
    let mut qs = qs::Verifier::new(&vv.q[..p.witness_rows], vv.delta, &chal2, R::QS_DEGREE);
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
    #[cfg(target_arch = "wasm32")]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    /// Knowledge of w with w[0] * w[1] = inst[0] in GF(2^8) and all bits being bits.
    struct Toy<P, const W: usize, const REUSE: bool>(u8, PhantomData<P>);
    impl<P: ParamSet, const W: usize, const REUSE: bool> Relation for Toy<P, W, REUSE> {
        type Params = P;
        const DST: Option<Dst> = Some(*b"toy\0");
        const QS_DEGREE: usize = 9;
        const REUSE_CRT_WITNESS: bool = REUSE;
        fn witness_bytes(&self) -> usize {
            W
        }
        fn hash_instance(&self, h: &mut Shake128) {
            h.update_byte(self.0);
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 * W {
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
            let bit = qs.witness_bit(if 8 * W > 17 { 17 } else { 0 });
            let y = qs.bit_val_mul::<1, 2, 3>(&bit, &x);
            qs.add_constraint(&y);
        }
    }

    /// Minimal 1-byte witness relation using the default `REUSE_CRT_WITNESS` (= false):
    /// proves knowledge of `w[0]` with `w[0]^2 = inst` in GF(2^8).
    struct Toy1<P>(u8, PhantomData<P>);
    impl<P: ParamSet> Relation for Toy1<P> {
        type Params = P;
        const DST: Option<Dst> = Some(*b"toy1");
        const QS_DEGREE: usize = 2;
        fn witness_bytes(&self) -> usize {
            1
        }
        fn hash_instance(&self, h: &mut Shake128) {
            h.update_byte(self.0);
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 {
                let b = qs.witness_bit(i);
                qs.add_bit_constraint(&b);
            }
            let a = qs.witness_byte(0);
            let a2 = qs.val_mul::<1, 1, 2>(&a, &a);
            let c = qs.val_const::<2>(embed8(self.0));
            let x = qs.val_add(&a2, &c);
            qs.add_constraint(&x);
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

    fn roundtrip<P: ParamSet, const W: usize, const REUSE: bool>() {
        let w: Vec<u8> = (0..W).map(|i| (i as u8).wrapping_mul(37) ^ 0x5a).collect();
        let inst = Toy::<P, W, REUSE>(gf256_mul(w[0], w[1]), PhantomData);
        let proof = prove(&inst, &w, &[7; 16]);
        let l = layout::<Toy<P, W, REUSE>>(W);
        assert_eq!(proof.len(), l.proof_bytes);
        assert!(verify(&inst, &proof));
        assert!(!verify(&Toy::<P, W, REUSE>(inst.0 ^ 1, PhantomData), &proof));
        let mut tamper_offsets = vec![
            0,
            l.off_cmult + 1,
            l.off_vole_check + 3,
            l.off_qs_proof + 5,
            l.off_correction,
            l.off_open + 7,
            l.off_ctr,
        ];
        if !REUSE {
            // Also tamper inside the separate label-row portion of the inter-tree corrections.
            tamper_offsets.push(l.off_corrections + l.witness_bytes);
            tamper_offsets.push(l.off_cmult - 1);
        }
        for off in tamper_offsets {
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
    fn roundtrip_128f_reuse() {
        roundtrip::<Em128f, 32, true>();
    }

    #[test]
    fn roundtrip_128s_reuse() {
        roundtrip::<Em128s, 32, true>();
    }

    #[test]
    fn roundtrip_128f_separate_labels() {
        roundtrip::<Em128f, 2, false>();
        roundtrip::<Em128f, 8, false>();
        roundtrip::<Em128f, 19, false>();
        roundtrip::<Em128f, 32, false>();
        roundtrip::<Em128f, 343, false>();
    }

    #[test]
    fn roundtrip_128s_separate_labels() {
        roundtrip::<Em128s, 2, false>();
        roundtrip::<Em128s, 8, false>();
        roundtrip::<Em128s, 19, false>();
        roundtrip::<Em128s, 32, false>();
        roundtrip::<Em128s, 343, false>();
    }

    #[test]
    fn roundtrip_default_short_1byte() {
        const {
            assert!(!Toy1::<Em128f>::REUSE_CRT_WITNESS);
            assert!(!Toy1::<Em128s>::REUSE_CRT_WITNESS);
            assert!(layout::<Toy1<Em128f>>(1).label_row_offset == 8);
            assert!(layout::<Toy1<Em128s>>(1).label_row_offset == 8);
        }

        let w = [0x5au8];
        let y = gf256_mul(w[0], w[0]);

        let inst_f = Toy1::<Em128f>(y, PhantomData);
        let proof_f = prove(&inst_f, &w, &[9; 16]);
        assert!(verify(&inst_f, &proof_f));
        assert!(!verify(&Toy1::<Em128f>(y ^ 1, PhantomData), &proof_f));

        let inst_s = Toy1::<Em128s>(y, PhantomData);
        let proof_s = prove(&inst_s, &w, &[9; 16]);
        assert!(verify(&inst_s, &proof_s));
        assert!(!verify(&Toy1::<Em128s>(y ^ 1, PhantomData), &proof_s));
    }

    #[test]
    fn roundtrip_degree_32() {
        struct Toy32<P>(bool, PhantomData<P>);
        impl<P: ParamSet> Relation for Toy32<P> {
            type Params = P;
            const DST: Option<Dst> = Some(*b"ty32");
            const QS_DEGREE: usize = 32;
            const REUSE_CRT_WITNESS: bool = true;
            fn witness_bytes(&self) -> usize {
                16
            }
            fn hash_instance(&self, h: &mut Shake128) {
                h.update_byte(u8::from(self.0));
            }
            fn constraints<Q: Qs>(&self, q: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
                for i in 0..128 {
                    let b = q.witness_bit(i);
                    q.add_bit_constraint(&b);
                }
                // Degree-32 AND of the first 32 witness bits equals self.0.
                let l1: [Q::Bit<1>; 32] = core::array::from_fn(|i| q.witness_bit(i));
                let l2: [Q::Bit<2>; 16] = core::array::from_fn(|i| q.bit_mul(&l1[2 * i], &l1[2 * i + 1]));
                let l4: [Q::Bit<4>; 8] = core::array::from_fn(|i| q.bit_mul(&l2[2 * i], &l2[2 * i + 1]));
                let l8: [Q::Bit<8>; 4] = core::array::from_fn(|i| q.bit_mul(&l4[2 * i], &l4[2 * i + 1]));
                let l16: [Q::Bit<16>; 2] = core::array::from_fn(|i| q.bit_mul(&l8[2 * i], &l8[2 * i + 1]));
                let l32: Q::Bit<32> = q.bit_mul(&l16[0], &l16[1]);
                let err = q.bit_add(&l32, &q.bit_const::<32>(self.0));
                q.add_constraint::<32>(&q.bit_to_val(&err));
            }
        }

        let mut w = [0xffu8; 16];
        for (all_one, byte0) in [(true, 0xff), (false, 0xfe)] {
            w[0] = byte0;
            let pf = prove(&Toy32::<Em128f>(all_one, PhantomData), &w, &[3; 16]);
            assert!(verify(&Toy32::<Em128f>(all_one, PhantomData), &pf));
            assert!(!verify(&Toy32::<Em128f>(!all_one, PhantomData), &pf));
            let ps = prove(&Toy32::<Em128s>(all_one, PhantomData), &w, &[4; 16]);
            assert!(verify(&Toy32::<Em128s>(all_one, PhantomData), &ps));
            assert!(!verify(&Toy32::<Em128s>(!all_one, PhantomData), &ps));
        }
    }

    /// Toy relation for voleith test vectors: knowledge of w with w[2k] * w[2k + 1] = x[k] in
    /// GF(2^8) for each k, and all bits being bits. The products are checked as a random linear
    /// combination with coefficients derived from chal2.
    const KAT_WITNESS_BYTES: usize = 32;

    struct KatToy<P, const PREFIX: usize, const REUSE: bool = true>([u8; 16], PhantomData<P>);
    impl<P: ParamSet, const PREFIX: usize, const REUSE: bool> Relation for KatToy<P, PREFIX, REUSE> {
        type Params = P;
        const DST: Option<Dst> = Some(*b"vole");
        const QS_DEGREE: usize = 9;
        const REUSE_CRT_WITNESS: bool = REUSE;
        fn witness_bytes(&self) -> usize {
            KAT_WITNESS_BYTES
        }
        fn witness_prefix_bytes(&self) -> usize {
            PREFIX
        }
        fn hash_instance(&self, h: &mut Shake128) {
            h.update(&self.0);
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 * KAT_WITNESS_BYTES {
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

    struct KatCase {
        delayed_instance: bool,
        partial_witness: bool,
        chal1_binder: Option<&'static Binder>,
        chal2_binder: Option<&'static Binder>,
        reuse_crt_witness: bool,
    }

    const KAT_CASES: [KatCase; 7] = {
        const fn case(
            delayed_instance: bool,
            partial_witness: bool,
            binders: bool,
            reuse_crt_witness: bool,
        ) -> KatCase {
            let (chal1_binder, chal2_binder): (Option<&Binder>, Option<&Binder>) =
                if binders { (Some(&[0xb1; BINDER_BYTES]), Some(&[0xb2; BINDER_BYTES])) } else { (None, None) };
            KatCase { delayed_instance, partial_witness, chal1_binder, chal2_binder, reuse_crt_witness }
        }
        [
            case(false, false, false, true),
            case(true, false, false, true),
            case(false, true, false, true),
            case(false, false, true, true),
            case(true, true, true, true),
            case(false, false, false, false),
            case(true, true, true, false),
        ]
    };

    /// Prove the relation in two steps for a KAT case, and check that the proof verifies, but not with
    /// the instance bound at the wrong step or with the wrong binders.
    fn kat_proof<P: ParamSet, const PREFIX: usize, const REUSE: bool>(
        c: &KatCase,
        x: [u8; 16],
        w: &[u8; 32],
        rho: &ProveSeed,
    ) -> Vec<u8> {
        let inst = KatToy::<P, PREFIX, REUSE>(x, PhantomData);
        let bound = |delayed: bool| {
            if delayed {
                Binding::Delayed { witness_bytes: KAT_WITNESS_BYTES, witness_prefix_bytes: PREFIX }
            } else {
                Binding::Instance(&inst)
            }
        };
        let pending = vole_gen(bound(c.delayed_instance), &w[..PREFIX], rho, c.chal1_binder);
        let proof = prove_commit(&inst, &w[PREFIX..], pending, c.chal2_binder);

        let verify2 = |delayed: bool, b1: Option<&Binder>, b2: Option<&Binder>| {
            vole_reconstruct(&proof, bound(delayed), b1).is_some_and(|v| verify_commit(&inst, v, b2))
        };
        let (delayed, b1, b2) = (c.delayed_instance, c.chal1_binder, c.chal2_binder);
        let wrong = Some(&[0x55; BINDER_BYTES]);
        assert!(verify2(delayed, b1, b2), "generated proof verifies");
        assert!(!verify2(!delayed, b1, b2), "verifies with the instance bound at the wrong step");
        assert!(!verify2(delayed, wrong, b2), "verifies with the wrong chal1 binder");
        assert!(!verify2(delayed, b1, wrong), "verifies with the wrong chal2 binder");
        if b1.is_some() {
            assert!(!verify2(delayed, None, b2), "verifies without the chal1 binder");
            assert!(!verify2(delayed, b1, None), "verifies without the chal2 binder");
        }
        if b1 != b2 {
            assert!(!verify2(delayed, b2, b1), "verifies with swapped binders");
        }
        if !delayed && PREFIX == 32 && b1.is_none() && b2.is_none() {
            assert_eq!(prove(&inst, w, rho), proof, "one-step prove matches");
            assert!(verify(&inst, &proof), "one-step verify accepts");
        }
        proof
    }

    fn generate_kat() -> serde_json::Value {
        use crate::kat::{filled, hex, params_name};
        let mut cases = vec![];
        for is_128f in [true, false] {
            for (i, c) in KAT_CASES.iter().enumerate() {
                let w: [u8; 32] = filled(0x20 * i as u8 + 0x11);
                let rho: ProveSeed = filled(0x10 * i as u8);
                let x: [u8; 16] = core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1]));
                let (params, proof) = match (is_128f, c.partial_witness, c.reuse_crt_witness) {
                    (true, false, true) => (params_name::<Em128f>(), kat_proof::<Em128f, 32, true>(c, x, &w, &rho)),
                    (true, true, true) => (params_name::<Em128f>(), kat_proof::<Em128f, 16, true>(c, x, &w, &rho)),
                    (true, false, false) => (params_name::<Em128f>(), kat_proof::<Em128f, 32, false>(c, x, &w, &rho)),
                    (true, true, false) => (params_name::<Em128f>(), kat_proof::<Em128f, 16, false>(c, x, &w, &rho)),
                    (false, false, true) => (params_name::<Em128s>(), kat_proof::<Em128s, 32, true>(c, x, &w, &rho)),
                    (false, true, true) => (params_name::<Em128s>(), kat_proof::<Em128s, 16, true>(c, x, &w, &rho)),
                    (false, false, false) => (params_name::<Em128s>(), kat_proof::<Em128s, 32, false>(c, x, &w, &rho)),
                    (false, true, false) => (params_name::<Em128s>(), kat_proof::<Em128s, 16, false>(c, x, &w, &rho)),
                };
                cases.push(serde_json::json!({
                    "params": params,
                    "delayed_instance": c.delayed_instance,
                    "witness_prefix_bytes": if c.partial_witness { 16 } else { 32 },
                    "reuse_crt_witness": c.reuse_crt_witness,
                    "rho": hex(&rho),
                    "witness": hex(&w),
                    "instance": hex(&x),
                    "chal1_binder": c.chal1_binder.map(|b| hex(b)),
                    "chal2_binder": c.chal2_binder.map(|b| hex(b)),
                    "proof": hex(&proof),
                }));
            }
        }
        serde_json::json!({
            "description": "VOLEitH known-answer tests, generated by src/voleith/mod.rs. Byte strings are hex \
                encoded. The relation is the toy relation KatToy of src/voleith/mod.rs (DST \"vole\"): \
                knowledge of a 32-byte witness w with w[2k] * w[2k + 1] = instance[k] in GF(2^8) for each k. \
                Each proof is generated with VOLE generation (given the instance unless delayed_instance is \
                set, the first witness_prefix_bytes of the witness, and chal1_binder), then commit-and-prove \
                (given the instance, the rest of the witness, and chal2_binder). A null binder is absent. \
                When reuse_crt_witness is \
                false, CRT VOLE masks use 128 separate label rows after the witness instead of reusing the \
                first 128 witness bits.",
            "cases": cases,
        })
    }

    #[test]
    fn voleith_kat_is_generated() {
        crate::kat::check_or_regenerate("voleith_kat.json", &generate_kat(), &|key, case| {
            let witness_bytes = KAT_WITNESS_BYTES;
            let reuse_crt_witness = case.get("reuse_crt_witness")?.as_bool()?;
            match (key, case.get("params")?.as_str()?) {
                ("proof", "Em128f") => Some((0, Layout::new::<Em128f>(witness_bytes, reuse_crt_witness, 9))),
                ("proof", "Em128s") => Some((0, Layout::new::<Em128s>(witness_bytes, reuse_crt_witness, 9))),
                _ => None,
            }
        });
    }

    /// The part of the proof written by VOLE generation.
    fn vole_gen_output<R: Relation>(pending: &PendingProof<R>) -> Vec<u8> {
        let p = pending.layout;
        let proof = &pending.proof;
        [&proof[..p.off_correction + pending.witness.len()], &proof[p.off_iv_pre..p.off_iv_pre + 16]].concat()
    }

    #[test]
    fn vole_gen_binding() {
        type R = KatToy<Em128f, 16>;
        let w: Vec<u8> = (0..32u8).collect();
        let x = |b| KatToy::<Em128f, 16>([b; 16], PhantomData);
        const DELAYED: Binding<'_, R> = Binding::Delayed { witness_bytes: 32, witness_prefix_bytes: 16 };
        let binder = Some(&[0xbb; BINDER_BYTES]);
        let gen_out = |binding: Binding<R>, w: &[u8], b1: Option<&Binder>| {
            vole_gen_output(&vole_gen(binding, &w[..16], &[1; 16], b1))
        };
        let base = gen_out(DELAYED, &w, None);
        // With delayed instance binding, VOLE generation is independent of the instance, ...
        assert_eq!(base, vole_gen_output(&vole_gen(DELAYED, &w[..16], &[1; 16], None)));
        // ... but not otherwise.
        assert_ne!(gen_out(Binding::Instance(&x(0)), &w, None), gen_out(Binding::Instance(&x(1)), &w, None));
        assert_ne!(base, gen_out(Binding::Instance(&x(0)), &w, None));
        // It depends on the witness prefix and chal1_binder, but not on the rest of the witness.
        let mut w2 = w.clone();
        w2[0] ^= 1;
        assert_ne!(base, gen_out(DELAYED, &w2, None));
        assert_ne!(base, gen_out(DELAYED, &w, binder));
        let mut w3 = w.clone();
        w3[16] ^= 1;
        assert_eq!(base, gen_out(DELAYED, &w3, None));
        // Commit-and-prove leaves the output of VOLE generation as it is.
        let inst = KatToy::<Em128f, 16>(core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1])), PhantomData);
        let pending = vole_gen(DELAYED, &w[..16], &[1; 16], None);
        let digest = pending.vole_gen_digest();
        let proof = prove_commit(&inst, &w[16..], pending, binder);
        assert!(vole_reconstruct(&proof, DELAYED, None).is_some_and(|v| verify_commit(&inst, v, binder)));
        // The verifier recomputes the digest of VOLE generation.
        assert_eq!(vole_reconstruct(&proof, DELAYED, None).unwrap().vole_gen_digest(), digest);
        // The witness and prefix lengths must match the proof.
        let delayed = |witness_bytes, witness_prefix_bytes| -> Binding<R> {
            Binding::Delayed { witness_bytes, witness_prefix_bytes }
        };
        assert!(vole_reconstruct(&proof, delayed(33, 16), None).is_none());
        assert!(vole_reconstruct(&proof, delayed(32, 0), None).is_none());
        assert!(vole_reconstruct(&proof, delayed(32, 33), None).is_none());
        let v = vole_reconstruct(&proof, delayed(32, 17), None).expect("reconstructs");
        assert!(!verify_commit(&inst, v, binder), "verifies with the wrong prefix length");
        let p = layout::<R>(32);
        assert_eq!(base, [&proof[..p.off_correction + 16], &proof[p.off_iv_pre..p.off_iv_pre + 16]].concat());
    }

    #[test]
    fn vole_gen_digest_binds_prefix_correction() {
        type R = KatToy<Em128f, 16>;
        const DELAYED: Binding<'_, R> = Binding::Delayed { witness_bytes: 32, witness_prefix_bytes: 16 };
        let w: Vec<u8> = (0..32u8).collect();
        let inst = KatToy::<Em128f, 16>(core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1])), PhantomData);
        let pending = vole_gen(DELAYED, &w[..16], &[1; 16], None);
        let digest = pending.vole_gen_digest();
        let proof = prove_commit(&inst, &w[16..], pending, None);
        let p = layout::<R>(32);
        // Changing the correction of the witness prefix, the VOLE check proof, or iv_pre changes the
        // digest, but changing the correction of the witness suffix doesn't.
        for (off, changes) in [
            (p.off_correction, true),
            (p.off_correction + 15, true),
            (p.off_vole_check, true),
            (p.off_correction + 16, false),
        ] {
            let mut bad = proof.clone();
            bad[off] ^= 1;
            let d = vole_reconstruct(&bad, DELAYED, None).map(|v| v.vole_gen_digest());
            assert_eq!(d != Some(digest), changes, "offset {off}");
        }
    }

    #[test]
    fn two_step_separate_labels() {
        fn check<P: ParamSet, const PREFIX: usize>() {
            type R<P, const PREFIX: usize> = KatToy<P, PREFIX, false>;
            const { assert!(!R::<P, PREFIX>::REUSE_CRT_WITNESS) };
            let w: [u8; 32] = core::array::from_fn(|i| (i as u8).wrapping_mul(29) ^ 0x3c);
            let x: [u8; 16] = core::array::from_fn(|k| gf256_mul(w[2 * k], w[2 * k + 1]));
            let inst = KatToy::<P, PREFIX, false>(x, PhantomData);
            let rho = [0x42; 16];
            let delayed = Binding::Delayed { witness_bytes: 32, witness_prefix_bytes: PREFIX };
            let (b1, b2, wrong) = (Some(&[1; BINDER_BYTES]), Some(&[2; BINDER_BYTES]), Some(&[3; BINDER_BYTES]));
            let pending = vole_gen(delayed, &w[..PREFIX], &rho, b1);
            let proof = prove_commit(&inst, &w[PREFIX..], pending, b2);
            assert!(vole_reconstruct(&proof, delayed, b1).is_some_and(|v| verify_commit(&inst, v, b2)));
            assert!(
                !vole_reconstruct(&proof, Binding::Instance(&inst), b1).is_some_and(|v| verify_commit(&inst, v, b2))
            );
            assert!(!vole_reconstruct(&proof, delayed, wrong).is_some_and(|v| verify_commit(&inst, v, b2)));
            assert!(!vole_reconstruct(&proof, delayed, b1).is_some_and(|v| verify_commit(&inst, v, wrong)));
            // Tampering inside the separate label-row portion of the inter-tree corrections fails.
            let p = layout::<R<P, PREFIX>>(32);
            let mut bad = proof.clone();
            bad[p.off_corrections + p.witness_bytes] ^= 1;
            assert!(!vole_reconstruct(&bad, delayed, b1).is_some_and(|v| verify_commit(&inst, v, b2)));
        }
        check::<Em128f, 8>();
        check::<Em128f, 16>();
        check::<Em128s, 8>();
        check::<Em128s, 16>();
    }

    /// Relation with an instance-dependent witness length: knowledge of a witness of `self.0`
    /// bytes, all of whose bits are bits.
    struct VarLen(usize);
    impl Relation for VarLen {
        type Params = Em128f;
        const DST: Option<Dst> = Some(*b"vlen");
        const QS_DEGREE: usize = 9;
        fn witness_bytes(&self) -> usize {
            self.0
        }
        fn hash_instance(&self, h: &mut Shake128) {
            h.update(&(self.0 as u64).to_le_bytes());
        }
        fn constraints<Q: Qs>(&self, qs: &mut Q, _chal2: &[u8; QS_CHALLENGE_BYTES]) {
            for i in 0..8 * self.0 {
                let b = qs.witness_bit(i);
                qs.add_bit_constraint(&b);
            }
        }
    }

    #[test]
    fn verify_commit_rejects_witness_length_mismatch() {
        let w = [0x5a; 32];
        let delayed = Binding::Delayed { witness_bytes: 32, witness_prefix_bytes: 32 };
        let proof = prove_commit(&VarLen(32), &[], vole_gen(delayed, &w, &[3; 16], None), None);
        assert!(vole_reconstruct(&proof, delayed, None).is_some_and(|v| verify_commit(&VarLen(32), v, None)));
        // The proof reconstructs for the delayed witness length, but the instance's differs.
        for n in [31, 33] {
            let v = vole_reconstruct(&proof, delayed, None).expect("reconstructs");
            assert!(!verify_commit(&VarLen(n), v, None), "witness_bytes {n}");
        }
    }
}
