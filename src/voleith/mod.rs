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
//! being proven and the parameter set ([`Em128f`] or [`params::Em128s`]).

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
    const DST: Dst;
    const LAYOUT: Layout = Layout::new::<Self::Params>(Self::WITNESS_BYTES);

    fn hash_instance(&self, h: &mut Shake128);
    fn constraints<Q: Qs>(&self, qs: &mut Q, chal2: &[u8; QS_CHALLENGE_BYTES]);
}

pub const fn proof_bytes<R: Relation>() -> usize {
    R::LAYOUT.proof_bytes
}

fn hash_mu<R: Relation>(inst: &R) -> [u8; 32] {
    let mut h = Shake128::new();
    inst.hash_instance(&mut h);
    h.update(&R::DST).update_byte(8);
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
) -> [u8; VOLE_CHECK_CHALLENGE_BYTES] {
    let mut h = Shake128::new();
    h.update(mu)
        .update(check)
        .update(&proof[p.off_corrections..p.off_vole_check])
        .update(&proof[p.off_iv_pre..p.off_iv_pre + 16])
        .update_byte(9);
    h.finalize()
}

/// Whether the bits of Delta beyond `DELTA_BITS` are zero.
fn grinding_ok<P: ParamSet>(delta: &[u8; 16]) -> bool {
    u128::from_le_bytes(*delta) >> P::DELTA_BITS == 0
}

pub fn prove<R: Relation>(inst: &R, witness: &[u8], rho: &ProveSeed) -> Vec<u8> {
    let p = R::LAYOUT;
    assert_eq!(witness.len(), p.witness_bytes);
    let mut proof = vec![0u8; p.proof_bytes];

    let mu = hash_mu(inst);
    let seed_iv_pre: [u8; 32] = {
        let mut h = Shake128::new();
        h.update(witness).update(&mu).update(rho).update_byte(3);
        h.finalize()
    };
    let seed = Block::load(&seed_iv_pre[..16]);
    let iv_pre = &seed_iv_pre[16..];
    proof[p.off_iv_pre..p.off_iv_pre + 16].copy_from_slice(iv_pre);
    let iv = hash_iv(iv_pre, &mu);

    let (pv, check) = vole::commit::<R::Params>(&p, seed, iv, &mut proof);
    let chal1 = hash_chal1(&p, &mu, &check, &proof);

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
    let corr = &mut proof[p.off_correction..p.off_correction + p.witness_bytes];
    for (c, (a, b)) in corr.iter_mut().zip(u.iter().zip(witness)) {
        *c = a ^ b;
    }
    h2.update(corr).update_byte(10);
    let chal2: [u8; QS_CHALLENGE_BYTES] = h2.finalize();

    let mut qs = qs::Prover::new(witness, &pv.v, &chal2);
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

pub fn verify<R: Relation>(inst: &R, proof: &[u8]) -> bool {
    let p = R::LAYOUT;
    if proof.len() != p.proof_bytes {
        return false;
    }
    let delta_bytes: &[u8; 16] = proof[p.off_delta..p.off_delta + 16].try_into().unwrap();
    if !grinding_ok::<R::Params>(delta_bytes) {
        return false;
    }

    let mu = hash_mu(inst);
    let iv = hash_iv(&proof[p.off_iv_pre..p.off_iv_pre + 16], &mu);
    let Some((mut vv, check)) = vole::reconstruct::<R::Params>(&p, iv, proof) else {
        return false;
    };
    let chal1 = hash_chal1(&p, &mu, &check, proof);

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
    h2.update(corr).update_byte(10);
    let chal2: [u8; QS_CHALLENGE_BYTES] = h2.finalize();

    for (i, q) in vv.q[..p.corr_rows].iter_mut().enumerate() {
        *q ^= vv.delta & Block::mask(((corr[i / 8] >> (i % 8)) & 1) as u64);
    }

    let qs_proof = &proof[p.off_qs_proof..p.off_qs_proof + QS_PROOF_BYTES];
    let mut qs = qs::Verifier::new(&vv.q, vv.delta, &chal2);
    inst.constraints(&mut qs, &chal2);
    let qs_check = qs.verify(&vv.q_mask, qs_proof);

    let mut h3 = Shake128::new();
    h3.update(&chal2).update(&qs_check).update(qs_proof).update(&proof[p.off_ctr..p.off_ctr + 4]).update_byte(11);
    let delta_check: [u8; 16] = h3.finalize();
    &delta_check == delta_bytes
}

#[cfg(test)]
mod tests {
    use super::gf128::embed8;
    use super::params::Em128s;
    use super::*;
    use core::marker::PhantomData;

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
        // From upstream's docs/perf.md: an ACT spend proof is 17319 bytes with FAEST-EM-128f and
        // 12013 bytes with FAEST-EM-128s.
        assert_eq!(Layout::new::<Em128f>(847).proof_bytes, 17319);
        assert_eq!(Layout::new::<Em128s>(847).proof_bytes, 12013);
    }
}
