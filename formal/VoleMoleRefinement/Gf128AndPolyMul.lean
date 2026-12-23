/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Refinement proofs for `GF(2^128)` arithmetic, `GF(256) ↪ GF(2^128)` embedding, and `poly_mul_into`

Proves functional correctness and panic-freedom of the Aeneas-extracted Rust routines in
`vole_mole::voleith::gf128` and `vole_mole::voleith::qs`:

1. `clmul64_toPoly`: 64×64 → 128 carry-less multiplication equals multiplication in `(ZMod 2)[X]`.
2. `wide_zero_spec`, `wide_mul_spec`, `wide_add_mul_spec`, `wide_reduce_spec`: exact semantics of
   the 3-limb lazy `Wide { lo, mid, hi }` representation `lo + mid * X^64 + hi * X^128` in
   `(ZMod 2)[X]` and reduction modulo `X^128 + X^7 + X^2 + X + 1`.
3. `gf128_mul_spec`, `gf128_mul_gf128_spec`: exact `GF(2^128)` multiplication both modulo
   `gf128Modulus` in `(ZMod 2)[X]` and in `Cslib.BinaryField 128` (`GF128`).
4. `poly_mul_into_spec`: exact polynomial multiply-accumulate for
   `vole_mole.voleith.qs.poly_mul_into` over arbitrary slices `a, b` and accumulator `[Wide; C]`.
5. `embed_basis_spec`, `embed8_table_spec`, `embed8_spec`: exact refinement of `EMBED_BASIS`,
   `EMBED8`, and `embed8` against `Cslib.Crypto.AnonymousToken.Circuits.UovRlc.{embedBasis,
   embedByte, embedF256}`.
-/

public section

noncomputable section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std Polynomial
open Cslib Cslib.GF2Pow128
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open vole_mole

private abbrev Block := _root_.voleith.block.Block
private abbrev Wide := voleith.gf128.Wide
private abbrev F2Poly := Polynomial (ZMod 2)

/-! ### Bit-vector to `(ZMod 2)[X]` and `GF128` interpretation -/

private lemma poly_ext {R : Type} [Semiring R] {p q : Polynomial R}
    (h : ∀ k, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma f2poly_two_eq_zero : (2 : F2Poly) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

/-- Interpret an `n`-bit vector as a polynomial of degree `< n` in `(ZMod 2)[X]`,
with bit `i` (LSB-first) as the coefficient of `X ^ i`. -/
@[expose] def bvToPoly {n : ℕ} (x : BitVec n) : Polynomial (ZMod 2) :=
  ∑ i ∈ Finset.range n, if x.getLsbD i then X ^ i else 0

/-- Interpret a 64-bit word as a polynomial of degree `< 64` in `(ZMod 2)[X]`. -/
@[expose] def bv64ToPoly (x : BitVec 64) : Polynomial (ZMod 2) :=
  bvToPoly x

/-- Interpret a 128-bit `Block` as a polynomial of degree `< 128` in `(ZMod 2)[X]`. -/
@[expose] def blockToPoly (x : BitVec 128) : Polynomial (ZMod 2) :=
  bvToPoly x

/-- Interpret a 3-limb lazy `Wide { lo, mid, hi }` accumulator as
`blockToPoly w.lo + blockToPoly w.mid * X ^ 64 + blockToPoly w.hi * X ^ 128` in `(ZMod 2)[X]`. -/
@[expose] def wideToPoly (w : voleith.gf128.Wide) : Polynomial (ZMod 2) :=
  blockToPoly w.lo + blockToPoly w.mid * X ^ 64 + blockToPoly w.hi * X ^ 128

/-- The `GF(2^128)` reduction polynomial `X^128 + X^7 + X^2 + X + 1` (low part `0x87 = 135`). -/
@[expose] def gf128Modulus : Polynomial (ZMod 2) :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

private def gf128Tail : Polynomial (ZMod 2) :=
  X ^ 7 + X ^ 2 + X + 1

private lemma sum_range_bit_coeff (f : ℕ → Bool) (m k : ℕ) :
    (∑ i ∈ Finset.range m, if f i then (X : F2Poly) ^ i else 0).coeff k =
      if k < m ∧ f k = true then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, coeff_add, ih]
    by_cases hkm : k = m
    · subst hkm
      cases hf : f k <;> simp [coeff_X_pow]
    · have hterm : (if f m = true then (X : F2Poly) ^ m else 0).coeff k = 0 := by
        cases f m <;> simp [coeff_X_pow, hkm]
      rw [hterm, add_zero]
      have hiff : k < m + 1 ↔ k < m := by omega
      simp only [hiff]

private lemma bvToPoly_coeff {n : ℕ} (x : BitVec n) (k : ℕ) :
    (bvToPoly x).coeff k = if x.getLsbD k then 1 else 0 := by
  rw [bvToPoly, sum_range_bit_coeff]
  by_cases hk : k < n
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge x k (by omega)]

@[simp] theorem bv64ToPoly_coeff (x : BitVec 64) (k : ℕ) :
    (bv64ToPoly x).coeff k = if x.getLsbD k then 1 else 0 :=
  bvToPoly_coeff x k

@[simp] theorem blockToPoly_coeff (x : BitVec 128) (k : ℕ) :
    (blockToPoly x).coeff k = if x.getLsbD k then 1 else 0 :=
  bvToPoly_coeff x k

theorem blockToPoly_degree_lt (x : BitVec 128) : (blockToPoly x).degree < (128 : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  simp [blockToPoly_coeff, BitVec.getLsbD_of_ge x m hm]

private lemma bvToPoly_zero (n : ℕ) : bvToPoly (0 : BitVec n) = 0 := by
  apply poly_ext; intro k; simp [bvToPoly_coeff]

private lemma bvToPoly_xor {n : ℕ} (a b : BitVec n) :
    bvToPoly (a ^^^ b) = bvToPoly a + bvToPoly b := by
  apply poly_ext; intro k
  simp only [bvToPoly_coeff, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD k <;> cases b.getLsbD k <;> decide

private lemma blockToPoly_zero : blockToPoly 0#128 = 0 := bvToPoly_zero 128

private lemma blockToPoly_xor (a b : BitVec 128) :
    blockToPoly (a ^^^ b) = blockToPoly a + blockToPoly b := bvToPoly_xor a b

private lemma bv64ToPoly_xor (a b : BitVec 64) :
    bv64ToPoly (a ^^^ b) = bv64ToPoly a + bv64ToPoly b := bvToPoly_xor a b

private lemma blockToPoly_setWidth_shl (b : BitVec 64) (i : ℕ) (hi : i < 64) :
    blockToPoly (b.setWidth 128 <<< i) = bv64ToPoly b * X ^ i := by
  apply poly_ext; intro k
  rw [blockToPoly_coeff, coeff_mul_X_pow', bv64ToPoly_coeff]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hk : k < 128
  · by_cases hik : i ≤ k
    · simp [hk, hik, show ¬ (k < i) by omega, show k - i < 128 by omega]
    · simp [hk, hik, show k < i by omega]
  · simp [hk, show i ≤ k by omega, BitVec.getLsbD_of_ge b (k - i) (by omega)]

private lemma blockToPoly_split (x : BitVec 128) :
    blockToPoly x =
      bv64ToPoly (x.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64) * X ^ 64 := by
  apply poly_ext; intro k
  rw [coeff_add, blockToPoly_coeff, bv64ToPoly_coeff, coeff_mul_X_pow', bv64ToPoly_coeff]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases hk : k < 64
  · simp [hk, show ¬ (64 ≤ k) by omega]
  · by_cases hk2 : k < 128
    · simp [hk, show 64 ≤ k by omega, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega]
    · simp [hk, show 64 ≤ k by omega, show ¬ (k - 64 < 64) by omega,
        BitVec.getLsbD_of_ge x k (by omega)]

private lemma blockToPoly_shl64 (x : BitVec 128) :
    blockToPoly (x <<< 64) = bv64ToPoly (x.setWidth 64) * X ^ 64 := by
  apply poly_ext; intro k
  rw [blockToPoly_coeff, coeff_mul_X_pow', bv64ToPoly_coeff]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hle : 64 ≤ k
  · by_cases hk2 : k < 128
    · simp [hle, show ¬ (k < 64) by omega, hk2, show k - 64 < 64 by omega]
    · simp [hle, show ¬ (k < 64) by omega, hk2, show ¬ (k - 64 < 64) by omega]
  · simp [hle, show k < 64 by omega]

private lemma blockToPoly_shr64 (x : BitVec 128) :
    blockToPoly (x >>> 64) = bv64ToPoly (x.extractLsb' 64 64) := by
  apply poly_ext; intro k
  rw [blockToPoly_coeff, bv64ToPoly_coeff, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  by_cases hk : k < 64
  · simp [hk]
  · simp [hk, BitVec.getLsbD_of_ge x (64 + k) (by omega)]

private lemma setWidth64_xor (a b : BitVec 128) :
    (a ^^^ b).setWidth 64 = a.setWidth 64 ^^^ b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private lemma setWidth64_shr64 (a : BitVec 128) :
    (a >>> 64).setWidth 64 = a.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- `blockToPoly x` equals `Cslib.polyOfCode x.toNat`. -/
theorem blockToPoly_eq_polyOfCode (x : BitVec 128) :
    blockToPoly x = polyOfCode x.toNat := by
  apply poly_ext
  intro k
  rw [blockToPoly_coeff, coeff_polyOfCode]
  change (if x.toNat.testBit k = true then (1 : ZMod 2) else 0) = _
  cases x.toNat.testBit k <;> rfl

/-- `Cslib.leastIrreducible 128` equals `gf128Modulus = X^128 + X^7 + X^2 + X + 1`. -/
theorem leastIrreducible_128_eq_gf128Modulus :
    leastIrreducible 128 = gf128Modulus :=
  leastIrreducible_128_eq

/-- Quotient projection `AdjoinRoot.mk (leastIrreducible 128) (blockToPoly x)` equals
`blockToGF128 x`. -/
theorem mk_blockToPoly_eq_blockToGF128 (x : BitVec 128) :
    AdjoinRoot.mk (leastIrreducible 128) (blockToPoly x) = blockToGF128 x := by
  apply gf128EquivFin.injective
  apply Fin.ext
  rw [blockToPoly_eq_polyOfCode, blockToGF128, Equiv.apply_symm_apply]
  exact BinaryField.val_equivFin_mk_polyOfCode (w := 128) (c := x.toNat) (by decide) x.isLt

/-! ### `clmul64`, `Wide`, and `gf128::mul` -/

private lemma clmul64_foldl_range (a b : BitVec 64) (m : ℕ) (hm : m ≤ 64) :
    blockToPoly
      ((List.range m).foldl
        (fun acc i => if a.getLsbD i then acc ^^^ (b.setWidth 128 <<< i) else acc)
        0#128) =
    (∑ i ∈ Finset.range m, if a.getLsbD i then (X : F2Poly) ^ i else 0) * bv64ToPoly b := by
  induction m with
  | zero => simp [blockToPoly_zero]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, add_mul]
    cases ha : a.getLsbD m with
    | true =>
      simp only [↓reduceIte]
      rw [blockToPoly_xor, ih (by omega), blockToPoly_setWidth_shl b m (by omega),
        mul_comm (bv64ToPoly b) (X ^ m)]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      exact ih (by omega)

/-- 64×64 → 128 carry-less multiplication computes the exact product in `(ZMod 2)[X]`. -/
theorem clmul64_toPoly (a b : BitVec 64) :
    blockToPoly (_root_.voleith.block.clmul64 a b) = bv64ToPoly a * bv64ToPoly b := by
  unfold _root_.voleith.block.clmul64
  exact clmul64_foldl_range a b 64 (le_refl 64)

/-- `Wide::zero` succeeds and represents `0 ∈ (ZMod 2)[X]`. -/
theorem wide_zero_spec :
    ∃ w, voleith.gf128.Wide.zero = .ok w ∧ wideToPoly w = 0 := by
  refine ⟨{ lo := 0#128, mid := 0#128, hi := 0#128 }, ?_, ?_⟩
  · simp [voleith.gf128.Wide.zero, _root_.voleith.block.Block.ZERO]
  · simp [wideToPoly, blockToPoly_zero]

/-- `Wide::mul` (direct 4-`clmul` carry-less multiply) succeeds and computes
`blockToPoly a * blockToPoly b` in `(ZMod 2)[X]`. -/
theorem wide_mul_spec (a b : _root_.voleith.block.Block) :
    ∃ w, voleith.gf128.Wide.mul a b = .ok w ∧
      wideToPoly w = blockToPoly a * blockToPoly b := by
  unfold voleith.gf128.Wide.mul
  simp only [_root_.voleith.block.Block.clmul_ll, _root_.voleith.block.Block.clmul_lh,
    _root_.voleith.block.Block.clmul_hl, _root_.voleith.block.Block.clmul_hh,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [wideToPoly, blockToPoly_xor, clmul64_toPoly]
  rw [blockToPoly_split a, blockToPoly_split b]
  ring

/-- `Wide::add_mul` succeeds and accumulates `blockToPoly a * blockToPoly b` into `acc`. -/
theorem wide_add_mul_spec (acc : voleith.gf128.Wide) (a b : _root_.voleith.block.Block) :
    ∃ w, voleith.gf128.Wide.add_mul acc a b = .ok w ∧
      wideToPoly w = wideToPoly acc + blockToPoly a * blockToPoly b := by
  unfold voleith.gf128.Wide.add_mul
  simp only [_root_.voleith.block.Block.clmul_ll, _root_.voleith.block.Block.clmul_lh,
    _root_.voleith.block.Block.clmul_hl, _root_.voleith.block.Block.clmul_hh,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [wideToPoly, blockToPoly_xor, clmul64_toPoly]
  rw [blockToPoly_split a, blockToPoly_split b]
  ring

private lemma gf128Modulus_eq : gf128Modulus = X ^ 128 + gf128Tail := by
  simp only [gf128Modulus, gf128Tail]; ring

private lemma gf128Tail_coeff_ge (m : ℕ) (hm : 8 ≤ m) : gf128Tail.coeff m = 0 := by
  simp only [gf128Tail, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  simp [show m ≠ 7 by omega, show m ≠ 2 by omega, show m ≠ 1 by omega, show m ≠ 0 by omega]

private lemma gf128Tail_degree_lt : gf128Tail.degree < (X ^ 128 : F2Poly).degree := by
  rw [degree_X_pow, degree_lt_iff_coeff_zero]
  intro m hm
  exact gf128Tail_coeff_ge m (by omega)

/-- `gf128Modulus` is monic. -/
theorem gf128Modulus_monic : gf128Modulus.Monic := by
  rw [gf128Modulus_eq]
  exact (monic_X_pow 128).add_of_left gf128Tail_degree_lt

/-- `gf128Modulus` has degree `128`. -/
theorem gf128Modulus_degree : gf128Modulus.degree = (128 : ℕ) := by
  rw [gf128Modulus_eq, degree_add_eq_left_of_degree_lt gf128Tail_degree_lt, degree_X_pow]

private lemma bv64ToPoly_135 :
    bv64ToPoly ((135#u128).bv.setWidth 64) = gf128Tail := by
  apply poly_ext; intro k
  rw [bv64ToPoly_coeff, BitVec.getLsbD_setWidth]
  change (if (decide (k < 64) && (135#128).getLsbD k) = true then (1 : ZMod 2) else 0) =
    gf128Tail.coeff k
  by_cases hk : k < 8
  · interval_cases k <;> simp [gf128Tail, coeff_X_pow, coeff_X, coeff_one]
  · have htest : (135#128).getLsbD k = false := by
      change (135 : ℕ).testBit k = false
      apply Nat.testBit_eq_false_of_lt
      have : (2 : ℕ) ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [htest, gf128Tail_coeff_ge k (by omega)]

/-- `Wide::reduce` succeeds and reduces any 3-limb `Wide` value modulo `gf128Modulus`. -/
theorem wide_reduce_spec (w : voleith.gf128.Wide) :
    ∃ r, voleith.gf128.Wide.reduce w = .ok r ∧
      blockToPoly r = wideToPoly w %ₘ gf128Modulus := by
  unfold voleith.gf128.Wide.reduce
  rw [voleith.gf128.MODULUS.eq_def]
  simp only [_root_.voleith.block.Block.from_u128_const, _root_.voleith.block.Block.shl64,
    _root_.voleith.block.Block.shr64, _root_.voleith.block.Block.clmul_hl,
    _root_.voleith.block.Block.clmul_ll,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, bind_ok]
  set lo : BitVec 128 := w.lo ^^^ (w.mid <<< 64)
  set hi : BitVec 128 := w.hi ^^^ (w.mid >>> 64)
  set x : BitVec 128 := _root_.voleith.block.clmul64 (hi.extractLsb' 64 64)
    ((135#u128).bv.setWidth 64)
  set r : BitVec 128 := (lo ^^^ (x <<< 64)) ^^^
    _root_.voleith.block.clmul64 ((hi ^^^ (x >>> 64)).setWidth 64) ((135#u128).bv.setWidth 64)
  refine ⟨r, rfl, ?_⟩
  have hcomb : wideToPoly w = blockToPoly lo + blockToPoly hi * X ^ 128 := by
    simp only [lo, hi, wideToPoly, blockToPoly_xor, blockToPoly_shl64, blockToPoly_shr64]
    rw [blockToPoly_split w.mid]; ring
  have hx : bv64ToPoly (x.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64) * X ^ 64 =
      bv64ToPoly (hi.extractLsb' 64 64) * gf128Tail := by
    rw [← blockToPoly_split x]; simp only [x, clmul64_toPoly, bv64ToPoly_135]
  have hr : blockToPoly r =
      blockToPoly lo + bv64ToPoly (x.setWidth 64) * X ^ 64 +
        (bv64ToPoly (hi.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64)) * gf128Tail := by
    simp only [r, blockToPoly_xor, blockToPoly_shl64, clmul64_toPoly, setWidth64_xor,
      setWidth64_shr64, bv64ToPoly_xor, bv64ToPoly_135]
  set q : F2Poly := bv64ToPoly (hi.extractLsb' 64 64) * X ^ 64 +
    (bv64ToPoly (hi.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64))
  have hdiv : wideToPoly w = blockToPoly r + gf128Modulus * q := by
    rw [hcomb, blockToPoly_split hi, hr, gf128Modulus_eq]
    dsimp only [q]
    have hx' :
        (bv64ToPoly (x.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64) * X ^ 64) * X ^ 64 =
          bv64ToPoly (hi.extractLsb' 64 64) * gf128Tail * X ^ 64 := by rw [hx]
    symm
    calc
      _ = blockToPoly lo +
            (bv64ToPoly (hi.setWidth 64) + bv64ToPoly (hi.extractLsb' 64 64) * X ^ 64) * X ^ 128 +
            (bv64ToPoly (x.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64) * X ^ 64) * X ^ 64 +
            bv64ToPoly (hi.extractLsb' 64 64) * gf128Tail * X ^ 64 +
            2 * ((bv64ToPoly (hi.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64)) *
              gf128Tail) := by ring
      _ = blockToPoly lo +
            (bv64ToPoly (hi.setWidth 64) + bv64ToPoly (hi.extractLsb' 64 64) * X ^ 64) * X ^ 128 +
            2 * (bv64ToPoly (hi.extractLsb' 64 64) * gf128Tail * X ^ 64 +
              (bv64ToPoly (hi.setWidth 64) + bv64ToPoly (x.extractLsb' 64 64)) *
                gf128Tail) := by rw [hx']; ring
      _ = _ := by rw [f2poly_two_eq_zero]; ring
  have hmod_q : (gf128Modulus * q) %ₘ gf128Modulus = 0 :=
    self_mul_modByMonic gf128Modulus_monic
  have hmod_r : blockToPoly r %ₘ gf128Modulus = blockToPoly r :=
    (modByMonic_eq_self_iff gf128Modulus_monic).mpr
      (by rw [gf128Modulus_degree]; exact blockToPoly_degree_lt r)
  rw [hdiv, add_modByMonic, hmod_q, hmod_r, add_zero]

/-- Quotient-field view of `Wide::reduce`: `blockToGF128 r` equals the canonical quotient image
of `wideToPoly w` in `GF128 = BinaryField 128`. -/
theorem wide_reduce_gf128_spec (w : voleith.gf128.Wide) :
    ∃ r, voleith.gf128.Wide.reduce w = .ok r ∧
      blockToGF128 r = AdjoinRoot.mk (leastIrreducible 128) (wideToPoly w) := by
  obtain ⟨r, hr, hpoly⟩ := wide_reduce_spec w
  refine ⟨r, hr, ?_⟩
  rw [← mk_blockToPoly_eq_blockToGF128, hpoly]
  have hdiv : wideToPoly w =
      wideToPoly w %ₘ gf128Modulus + leastIrreducible 128 * (wideToPoly w /ₘ gf128Modulus) := by
    rw [leastIrreducible_128_eq_gf128Modulus]
    exact (modByMonic_add_div (wideToPoly w) gf128Modulus).symm
  conv_rhs => rw [hdiv]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- `gf128::mul` succeeds and computes `(blockToPoly a * blockToPoly b) %ₘ gf128Modulus`. -/
theorem gf128_mul_spec (a b : _root_.voleith.block.Block) :
    ∃ r, voleith.gf128.mul a b = .ok r ∧
      blockToPoly r = (blockToPoly a * blockToPoly b) %ₘ gf128Modulus := by
  obtain ⟨w, hw, hwv⟩ := wide_mul_spec a b
  obtain ⟨r, hr, hrv⟩ := wide_reduce_spec w
  refine ⟨r, ?_, by rwa [← hwv]⟩
  simp [voleith.gf128.mul, hw, hr]

/-- `gf128::mul` computes exact field multiplication in `Cslib.BinaryField 128` (`GF128`). -/
theorem gf128_mul_gf128_spec (a b : _root_.voleith.block.Block) :
    ∃ r, voleith.gf128.mul a b = .ok r ∧
      blockToGF128 r = blockToGF128 a * blockToGF128 b := by
  obtain ⟨w, hw, hwv⟩ := wide_mul_spec a b
  obtain ⟨r, hr, hrf⟩ := wide_reduce_gf128_spec w
  refine ⟨r, by simp [voleith.gf128.mul, hw, hr], ?_⟩
  rw [hrf, hwv, map_mul, mk_blockToPoly_eq_blockToGF128, mk_blockToPoly_eq_blockToGF128]

/-! ### `qs::poly_mul_into` refinement -/

private lemma spec_elim {α : Type*} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma loop_done {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) (r : β)
    (h : body x = .ok (.done r)) : loop body x = .ok r := by
  rw [loop.eq_def, h]; simp

private lemma loop_cont {α β : Type} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = .ok (.cont x')) : loop body x = loop body x' := by
  rw [loop.eq_def, h]; simp

private lemma usize_max_ge_u32 : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; decide

private lemma lt_two_pow_usize {n : ℕ} (h : n ≤ Usize.max) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have h1 : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by
    rw [Usize.max_def, Usize.numBits_eq]; rfl
  have h2 : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
  omega

private lemma lt_two_pow_usize_of_le_u32 {n : ℕ} (h : n ≤ 2 ^ 32 - 1) :
    n < 2 ^ UScalarTy.Usize.numBits :=
  lt_two_pow_usize (h.trans usize_max_ge_u32)

private lemma usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val :=
  spec_elim (Usize.add_spec h)

private lemma poly_mul_into_inner_spec {C : Std.Usize}
    (i : Std.Usize) (x : Block) (b : Slice Block)
    (hbound : i.val + b.val.length ≤ Usize.max) :
    ∀ (rem j : ℕ) (hj : j ≤ b.val.length) (_hrem : b.val.length - j = rem)
      (acc : Aeneas.Std.Array Wide C),
      ∃ acc',
        voleith.qs.poly_mul_into_loop0_loop0
          { iter := { slice := b, i := j },
            count := UScalar.ofNatCore j (lt_two_pow_usize (by have := b.property; omega)) }
          acc i x = .ok acc' ∧
        ∀ k : Fin C.val,
          wideToPoly (acc'.val[k.val]'(by rw [acc'.property]; exact k.isLt)) =
            wideToPoly (acc.val[k.val]'(by rw [acc.property]; exact k.isLt)) +
              if h : i.val + j ≤ k.val ∧ k.val < i.val + b.val.length then
                blockToPoly x * blockToPoly (b.val[k.val - i.val]'(by omega))
              else 0 := by
  intro rem
  induction rem with
  | zero =>
    intro j hj hrem acc
    have hge : ¬ j < b.val.length := by omega
    have hbody :
        voleith.qs.poly_mul_into_loop0_loop0.body i x
          { iter := { slice := b, i := j },
            count := UScalar.ofNatCore j (lt_two_pow_usize (by have := b.property; omega)) } acc =
          .ok (.done acc) := by
      simp [voleith.qs.poly_mul_into_loop0_loop0.body,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, hge]
    unfold voleith.qs.poly_mul_into_loop0_loop0
    rw [loop_done _ _ _ hbody]
    refine ⟨acc, rfl, fun k => ?_⟩
    have hfalse : ¬ (i.val + j ≤ k.val ∧ k.val < i.val + b.val.length) := by omega
    simp [hfalse]
  | succ rem ih =>
    intro j hj hrem acc
    have hjlt : j < b.val.length := by omega
    let jU : Std.Usize := UScalar.ofNatCore j (lt_two_pow_usize (by have := b.property; omega))
    let j1U : Std.Usize :=
      UScalar.ofNatCore (j + 1) (lt_two_pow_usize (by have := b.property; omega))
    have hjadd : jU + 1#usize = Result.ok j1U := by
      obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := jU) (y := 1#usize)
        (by have := b.property; change j + 1 ≤ Usize.max; omega)
      rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
    have hnext :
        core.iter.adapters.enumerate.IteratorEnumerate.next
          (core.iter.traits.iterator.IteratorSliceIter Block)
          { iter := { slice := b, i := j }, count := jU } =
          .ok (some (jU, b.val[j]'hjlt), { iter := { slice := b, i := j + 1 }, count := j1U }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, hjlt, hjadd]
      rfl
    obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := i) (y := jU)
      (by change i.val + j ≤ Usize.max; omega)
    have hidx_eq : idx.val = i.val + j := hidxv
    by_cases hltC : idx < C
    · have hltC' : idx.val < C.val := hltC
      obtain ⟨⟨w, back⟩, hmut, rfl, rfl⟩ := spec_elim
        (Aeneas.Std.Array.index_mut_usize_spec acc idx
          (show idx.val < acc.val.length by rw [acc.property]; exact hltC'))
      obtain ⟨w1, hw1, hw1v⟩ := wide_add_mul_spec
        (acc.val[idx.val]'(by rw [acc.property]; exact hltC')) x (b.val[j]'hjlt)
      have hbody :
          voleith.qs.poly_mul_into_loop0_loop0.body i x
            { iter := { slice := b, i := j }, count := jU } acc =
            .ok (.cont ({ iter := { slice := b, i := j + 1 }, count := j1U }, acc.set idx w1)) := by
        simp only [voleith.qs.poly_mul_into_loop0_loop0.body, hnext, bind_ok, uncurry_apply_pair,
          hidx, hltC, ↓reduceIte, hmut, hw1]
      unfold voleith.qs.poly_mul_into_loop0_loop0
      rw [loop_cont _ _ _ hbody]
      obtain ⟨acc', hacc', hacc'v⟩ := ih (j + 1) (by omega) (by omega) (acc.set idx w1)
      refine ⟨acc', hacc', fun k => ?_⟩
      rw [hacc'v k]
      by_cases hkeq : k.val = i.val + j
      · have hset : (acc.set idx w1).val[k.val]'(by rw [(acc.set idx w1).property]; exact k.isLt) =
            w1 := by
          simp only [Array.set_val_eq, List.getElem_set, hidx_eq, hkeq, ↓reduceIte]
        have h1 : ¬ (i.val + (j + 1) ≤ k.val ∧ k.val < i.val + b.val.length) := by omega
        have h2 : i.val + j ≤ k.val ∧ k.val < i.val + b.val.length := by omega
        have hsub : k.val - i.val = j := by omega
        rw [hset, dite_eq_right h1, add_zero, hw1v, dite_eq_left h2]
        have hacc_eq : acc.val[idx.val]'(by rw [acc.property]; exact hltC') =
            acc.val[k.val]'(by rw [acc.property]; exact k.isLt) := by
          congr 1; omega
        have hb_eq : b.val[j]'hjlt = b.val[k.val - i.val]'(by omega) := by
          congr 1; omega
        rw [hacc_eq, hb_eq]
      · have hset : (acc.set idx w1).val[k.val]'(by rw [(acc.set idx w1).property]; exact k.isLt) =
            acc.val[k.val]'(by rw [acc.property]; exact k.isLt) := by
          have hne : idx.val ≠ k.val := by omega
          simp only [Array.set_val_eq, List.getElem_set, hne, ↓reduceIte]
        have hiff : (i.val + (j + 1) ≤ k.val ∧ k.val < i.val + b.val.length) ↔
            (i.val + j ≤ k.val ∧ k.val < i.val + b.val.length) := by omega
        rw [hset]
        by_cases hc : i.val + j ≤ k.val ∧ k.val < i.val + b.val.length
        · rw [dite_eq_left (hiff.mpr hc), dite_eq_left hc]
        · rw [dite_eq_right (fun h => hc (hiff.mp h)), dite_eq_right hc]
    · have hgeC : C.val ≤ i.val + j := by
        have : ¬ idx.val < C.val := hltC
        omega
      have hbody :
          voleith.qs.poly_mul_into_loop0_loop0.body i x
            { iter := { slice := b, i := j }, count := jU } acc =
            .ok (.cont ({ iter := { slice := b, i := j + 1 }, count := j1U }, acc)) := by
        simp only [voleith.qs.poly_mul_into_loop0_loop0.body, hnext, bind_ok, uncurry_apply_pair,
          hidx, hltC, ↓reduceIte]
      unfold voleith.qs.poly_mul_into_loop0_loop0
      rw [loop_cont _ _ _ hbody]
      obtain ⟨acc', hacc', hacc'v⟩ := ih (j + 1) (by omega) (by omega) acc
      refine ⟨acc', hacc', fun k => ?_⟩
      rw [hacc'v k]
      have h1 : ¬ (i.val + (j + 1) ≤ k.val ∧ k.val < i.val + b.val.length) := by
        have := k.isLt; omega
      have h2 : ¬ (i.val + j ≤ k.val ∧ k.val < i.val + b.val.length) := by
        have := k.isLt; omega
      rw [dite_eq_right h1, dite_eq_right h2]

/-- Exact schoolbook polynomial multiply-accumulate specification of
`vole_mole.voleith.qs.poly_mul_into`: adds the truncated convolution
`∑_{i + j = k} blockToPoly a[i] * blockToPoly b[j]` into every slot `k < C` of `acc`. -/
theorem poly_mul_into_spec {C : Std.Usize} (a b : Slice _root_.voleith.block.Block)
    (acc : Aeneas.Std.Array voleith.gf128.Wide C)
    (hbound : a.val.length + b.val.length ≤ Usize.max) :
    ∃ acc', voleith.qs.poly_mul_into a b acc = .ok acc' ∧
      ∀ k : Fin C.val,
        wideToPoly (acc'.val[k.val]'(by rw [acc'.property]; exact k.isLt)) =
          wideToPoly (acc.val[k.val]'(by rw [acc.property]; exact k.isLt)) +
            ∑ i : Fin a.val.length,
              if h : i.val ≤ k.val ∧ k.val - i.val < b.val.length then
                blockToPoly a.val[i.val] * blockToPoly (b.val[k.val - i.val]'h.2)
              else 0 := by
  have houter :
      ∀ (rem i : ℕ) (hi : i ≤ a.val.length) (hrem : a.val.length - i = rem)
        (cur : Aeneas.Std.Array Wide C),
        ∃ acc',
          voleith.qs.poly_mul_into_loop0
            { iter := { slice := a, i := i },
              count := UScalar.ofNatCore i (lt_two_pow_usize (by have := a.property; omega)) }
            b cur = .ok acc' ∧
          ∀ k : Fin C.val,
            wideToPoly (acc'.val[k.val]'(by rw [acc'.property]; exact k.isLt)) =
              wideToPoly (cur.val[k.val]'(by rw [cur.property]; exact k.isLt)) +
                ∑ m ∈ Finset.Ico i a.val.length,
                  if h : m < a.val.length ∧ m ≤ k.val ∧ k.val - m < b.val.length then
                    blockToPoly (a.val[m]'h.1) * blockToPoly (b.val[k.val - m]'h.2.2)
                  else 0 := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem cur
      have hge : ¬ i < a.val.length := by omega
      have hbody :
          voleith.qs.poly_mul_into_loop0.body b
            { iter := { slice := a, i := i },
              count := UScalar.ofNatCore i (lt_two_pow_usize (by have := a.property; omega)) }
            cur = .ok (.done cur) := by
        simp [voleith.qs.poly_mul_into_loop0.body,
          core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, hge]
      unfold voleith.qs.poly_mul_into_loop0
      rw [loop_done _ _ _ hbody]
      refine ⟨cur, rfl, fun k => ?_⟩
      simp [show a.val.length ≤ i by omega]
    | succ rem ih =>
      intro i hi hrem cur
      have hilt : i < a.val.length := by omega
      let iU : Std.Usize := UScalar.ofNatCore i (lt_two_pow_usize (by have := a.property; omega))
      let i1U : Std.Usize :=
        UScalar.ofNatCore (i + 1) (lt_two_pow_usize (by have := a.property; omega))
      have hiadd : iU + 1#usize = Result.ok i1U := by
        obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := iU) (y := 1#usize)
          (by have := a.property; change i + 1 ≤ Usize.max; omega)
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      have hnext :
          core.iter.adapters.enumerate.IteratorEnumerate.next
            (core.iter.traits.iterator.IteratorSliceIter Block)
            { iter := { slice := a, i := i }, count := iU } =
            .ok (some (iU, a.val[i]'hilt),
              { iter := { slice := a, i := i + 1 }, count := i1U }) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, hilt, hiadd]
        rfl
      obtain ⟨cur1, hcur1, hcur1v⟩ :=
        poly_mul_into_inner_spec iU (a.val[i]'hilt) b (by change i + b.val.length ≤ _; omega)
          b.val.length 0 (Nat.zero_le _) (Nat.sub_zero _) cur
      have hbody :
          voleith.qs.poly_mul_into_loop0.body b
            { iter := { slice := a, i := i }, count := iU } cur =
            .ok (.cont ({ iter := { slice := a, i := i + 1 }, count := i1U }, cur1)) := by
        have h0eq : (0#usize) = UScalar.ofNatCore 0
            (lt_two_pow_usize (by have := b.property; omega)) := UScalar.eq_of_val_eq rfl
        simp only [voleith.qs.poly_mul_into_loop0.body, hnext, bind_ok, uncurry_apply_pair,
          core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default, h0eq, hcur1]
      unfold voleith.qs.poly_mul_into_loop0
      rw [loop_cont _ _ _ hbody]
      obtain ⟨acc', hacc', hacc'v⟩ := ih (i + 1) (by omega) (by omega) cur1
      refine ⟨acc', hacc', fun k => ?_⟩
      rw [hacc'v k, hcur1v k, Finset.sum_eq_sum_Ico_succ_bot hilt]
      have hterm :
          (if h : iU.val + 0 ≤ k.val ∧ k.val < iU.val + b.val.length then
            blockToPoly (a.val[i]'hilt) * blockToPoly (b.val[k.val - iU.val]'(by omega))
          else 0) =
          (if h : i < a.val.length ∧ i ≤ k.val ∧ k.val - i < b.val.length then
            blockToPoly (a.val[i]'h.1) * blockToPoly (b.val[k.val - i]'h.2.2)
          else 0) := by
        have hiu : iU.val = i := rfl
        have hcond : (iU.val + 0 ≤ k.val ∧ k.val < iU.val + b.val.length) ↔
            (i < a.val.length ∧ i ≤ k.val ∧ k.val - i < b.val.length) := by omega
        by_cases h : i < a.val.length ∧ i ≤ k.val ∧ k.val - i < b.val.length
        · rw [dite_eq_left (hcond.mpr h), dite_eq_left h]
          congr 2
        · rw [dite_eq_right (fun hc => h (hcond.mp hc)), dite_eq_right h]
      rw [hterm]
      ring
  obtain ⟨acc', hacc', hacc'v⟩ := houter a.val.length 0 (Nat.zero_le _) (Nat.sub_zero _) acc
  refine ⟨acc', ?_, fun k => ?_⟩
  · unfold voleith.qs.poly_mul_into
    simp only [core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
    have h0eq : (0#usize) = UScalar.ofNatCore 0
        (lt_two_pow_usize (by have := a.property; omega)) := UScalar.eq_of_val_eq rfl
    rw [h0eq]
    exact hacc'
  · rw [hacc'v k, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val ≤ k.val ∧ k.val - i.val < b.val.length
    · rw [dite_eq_left ⟨i.isLt, h⟩, dite_eq_left h]
    · rw [dite_eq_right (fun hc => h hc.2), dite_eq_right h]

/-! ### `EMBED_BASIS`, `EMBED8`, and `embed8` refinement (`GF(256) ↪ GF(2^128)`) -/

private lemma gf8_in_gf128_val (j : Fin 7) :
    (voleith.gf128.GF8_IN_GF128.val[j.val]'(by
      have := voleith.gf128.GF8_IN_GF128.property
      change voleith.gf128.GF8_IN_GF128.val.length = 7 at this; omega)).val =
      embedBasisCodes ⟨j.val + 1, by omega⟩ := by
  fin_cases j <;> (simp only [voleith.gf128.GF8_IN_GF128]; decide)

/-- `vole_mole.voleith.gf128.EMBED_BASIS` succeeds and matches
`Cslib.Crypto.AnonymousToken.Circuits.UovRlc.embedBasis` at every `j : Fin 8`. -/
theorem embed_basis_spec :
    ∃ arr, voleith.gf128.EMBED_BASIS = .ok arr ∧
      ∀ j : Fin 8,
        blockToGF128 (arr.val[j.val]'(by rw [arr.property]; exact j.isLt)) = embedBasis j := by
  have hloop : ∀ (rem j : ℕ) (hj : 1 ≤ j) (hj8 : j ≤ 8) (hrem : 8 - j = rem)
      (cur : Aeneas.Std.Array Block 8#usize)
      (hcur : ∀ k : Fin 8, k.val < j →
        blockToGF128 (cur.val[k.val]'(by rw [cur.property]; exact k.isLt)) = embedBasis k),
      ∃ arr, voleith.gf128.EMBED_BASIS_loop cur
          (UScalar.ofNatCore j (lt_two_pow_usize_of_le_u32 (by omega))) = .ok arr ∧
        ∀ k : Fin 8,
          blockToGF128 (arr.val[k.val]'(by rw [arr.property]; exact k.isLt)) = embedBasis k := by
    intro rem
    induction rem with
    | zero =>
      intro j hj hj8 hrem cur hcur
      have hge :
          ¬ (UScalar.ofNatCore j (lt_two_pow_usize_of_le_u32 (by omega)) : Std.Usize) <
              8#usize := by
        change ¬ j < 8; omega
      have hbody :
          voleith.gf128.EMBED_BASIS_loop.body cur
            (UScalar.ofNatCore j (lt_two_pow_usize_of_le_u32 (by omega))) = .ok (.done cur) := by
        simp [voleith.gf128.EMBED_BASIS_loop.body, hge]
      unfold voleith.gf128.EMBED_BASIS_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, fun k => hcur k (by omega)⟩
    | succ rem ih =>
      intro j hj hj8 hrem cur hcur
      have hjlt : j < 8 := by omega
      let jU : Std.Usize := UScalar.ofNatCore j (lt_two_pow_usize_of_le_u32 (by omega))
      let jm1 : Std.Usize := UScalar.ofNatCore (j - 1) (lt_two_pow_usize_of_le_u32 (by omega))
      let j1U : Std.Usize := UScalar.ofNatCore (j + 1) (lt_two_pow_usize_of_le_u32 (by omega))
      have hsub : jU - 1#usize = Result.ok jm1 := by
        obtain ⟨z, hz, hzv, _⟩ := spec_elim (Usize.sub_spec (x := jU) (y := 1#usize)
          (by change 1 ≤ j; omega))
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      have hadd : jU + 1#usize = Result.ok j1U := by
        obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := jU) (y := 1#usize)
          (by have := usize_max_ge_u32; change j + 1 ≤ Usize.max; omega)
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      have hidx := spec_elim (Aeneas.Std.Array.index_usize_spec voleith.gf128.GF8_IN_GF128 jm1
        (show jm1.val < voleith.gf128.GF8_IN_GF128.val.length by
          rw [voleith.gf128.GF8_IN_GF128.property]; change j - 1 < 7; omega))
      obtain ⟨v, hv, rfl⟩ := hidx
      let elem := (voleith.gf128.GF8_IN_GF128.val[jm1.val]'(by
          rw [voleith.gf128.GF8_IN_GF128.property]; change j - 1 < 7; omega)).bv
      have hupd := spec_elim (Aeneas.Std.Array.update_spec cur jU elem
        (show jU.val < cur.val.length by rw [cur.property]; change j < 8; omega))
      obtain ⟨cur1, hcur1, rfl⟩ := hupd
      have hltU : jU < 8#usize := hjlt
      have hbody :
          voleith.gf128.EMBED_BASIS_loop.body cur jU = .ok (.cont (cur.set jU elem, j1U)) := by
        unfold voleith.gf128.EMBED_BASIS_loop.body
        rw [ite_eq_left hltU, hsub, bind_ok, hv, bind_ok]
        simp only [_root_.voleith.block.Block.from_u128_const, bind_ok, hadd]
        dsimp only [elem] at hcur1 ⊢
        rw [hcur1, bind_ok]
      unfold voleith.gf128.EMBED_BASIS_loop
      rw [loop_cont _ _ _ hbody]
      apply ih (j + 1) (by omega) (by omega) (by omega)
      intro k hk
      by_cases hkj : k.val = j
      · have hset :
            (cur.set jU elem).val[k.val]'(by rw [(cur.set jU elem).property]; exact k.isLt) =
            elem := by
          simp only [Array.set_val_eq, List.getElem_set,
            show jU.val = k.val by change j = k.val; omega, ↓reduceIte]
        rw [hset]
        have hval := gf8_in_gf128_val ⟨j - 1, by omega⟩
        simp only [blockToGF128, embedBasis, elem]
        congr 1
        apply Fin.ext
        change (voleith.gf128.GF8_IN_GF128.val[j - 1]'(by
          rw [voleith.gf128.GF8_IN_GF128.property]; change j - 1 < 7; omega)).val =
          embedBasisCodes k
        rw [hval]
        congr 1
        apply Fin.ext; dsimp only; omega
      · have hset :
            (cur.set jU elem).val[k.val]'(by rw [(cur.set jU elem).property]; exact k.isLt) =
            cur.val[k.val]'(by rw [cur.property]; exact k.isLt) := by
          simp only [Array.set_val_eq, List.getElem_set,
            show jU.val ≠ k.val by change j ≠ k.val; omega, ↓reduceIte]
        rw [hset]
        exact hcur k (by omega)
  let init := (Aeneas.Std.Array.repeat 8#usize 0#128).set 0#usize (1#u128).bv
  have hupd0 := spec_elim (Aeneas.Std.Array.update_spec
    (Aeneas.Std.Array.repeat 8#usize 0#128) 0#usize (1#u128).bv (by decide))
  obtain ⟨_, hupd0_eq, rfl⟩ := hupd0
  obtain ⟨arr, harr, harrv⟩ := hloop 7 1 (by decide) (by decide) (by decide) init (fun k hk => by
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    change blockToGF128 (init.val[0]'(by rw [init.property]; decide)) = embedBasis 0
    have hget : init.val[0]'(by rw [init.property]; decide) = (1#u128).bv := rfl
    rw [hget]
    change blockToGF128 1#128 = embedBasis 0
    rw [blockToGF128_one, embedBasis_pow 0]; exact (pow_zero _).symm)
  refine ⟨arr, ?_, harrv⟩
  rw [voleith.gf128.EMBED_BASIS.eq_def]
  simp only [_root_.voleith.block.Block.ZERO, _root_.voleith.block.Block.from_u128_const, bind_ok,
    hupd0_eq]
  exact harr

private lemma natTrailingZeros_spec (n limit : ℕ) (hn : 0 < n) (hlt : n < 2 ^ limit) :
    let j := _root_.natTrailingZeros n limit
    j < limit ∧ n.testBit j = true ∧ ∀ m < j, n.testBit m = false := by
  induction limit generalizing n with
  | zero => simp at hlt; omega
  | succ k ih =>
    unfold _root_.natTrailingZeros
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      refine ⟨Nat.zero_lt_succ k, ?_, fun _ hm => by omega⟩
      rw [Nat.testBit_zero]; simp [hodd]
    · simp only [hodd, ↓reduceIte]
      have hpos : 0 < n / 2 := by omega
      have hlt' : n / 2 < 2 ^ k := by rw [pow_succ'] at hlt; omega
      obtain ⟨hjk, htb, hlo⟩ := ih (n / 2) hpos hlt'
      refine ⟨by omega, ?_, fun m hm => ?_⟩
      · rw [Nat.add_comm, Nat.testBit_succ]; exact htb
      · cases m with
        | zero => rw [Nat.testBit_zero]; simp [show n % 2 ≠ 1 from hodd]
        | succ m => rw [Nat.testBit_succ]; exact hlo m (by omega)

private lemma testBit_mul_two_pow_add_lt (a r j k : ℕ) (hr : r < 2 ^ j) (hk : j ≤ k) :
    (a * 2 ^ j + r).testBit k = a.testBit (k - j) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
  have hdiv : (a * 2 ^ j + r) / 2 ^ k = a / 2 ^ (k - j) := by
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ j), Nat.mul_add_div (Nat.two_pow_pos j),
      Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hdiv]

private lemma nat_and_pred_testBit (b j : ℕ) (hb : 0 < b)
    (htb : b.testBit j = true) (hlo : ∀ m < j, b.testBit m = false) (m : ℕ) :
    (b &&& (b - 1)).testBit m = if m = j then false else b.testBit m := by
  have hdiv : 2 ^ j ∣ b := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hk : k < j
    · simp [hk, hlo k hk]
    · simp [hk]
  obtain ⟨q, hq⟩ := hdiv
  have hqodd : q % 2 = 1 := by
    have := htb
    rw [hq, Nat.testBit_two_pow_mul] at this
    simp only [le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_zero,
      decide_eq_true_eq] at this
    exact this
  have hqpos : 0 < q := by omega
  have hmul_sub : 2 ^ j * q = (q - 1) * 2 ^ j + 2 ^ j := by
    rw [Nat.mul_comm, Nat.sub_mul, one_mul, Nat.sub_add_cancel
      (Nat.le_mul_of_pos_left _ hqpos)]
  have hbm1 : b - 1 = (q - 1) * 2 ^ j + (2 ^ j - 1) := by
    have hpow : 0 < 2 ^ j := Nat.two_pow_pos j
    rw [hq, hmul_sub]; omega
  have hbit_and : b &&& (b - 1) = (q - 1) * 2 ^ j := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < j
    · have hb0 : b.testBit k = false := hlo k hk
      have hr0 : ((q - 1) * 2 ^ j).testBit k = false := by
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬ j ≤ k by omega]
      simp [hb0, hr0]
    · by_cases hkj : k = j
      · subst hkj
        have h1 : (b - 1).testBit k = false := by
          rw [hbm1, testBit_mul_two_pow_add_lt _ _ k k (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
            (le_refl k), Nat.sub_self, Nat.testBit_zero]
          have : (q - 1) % 2 = 0 := by omega
          simp [this]
        have h2 : ((q - 1) * 2 ^ k).testBit k = false := by
          rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp [Nat.testBit_zero, show (q - 1) % 2 = 0 by omega]
        simp [h1, h2]
      · have hgt : j < k := by omega
        have hb_hi : b.testBit k = (q - 1).testBit (k - j) := by
          rw [hq, Nat.testBit_two_pow_mul]
          simp only [show k ≥ j by omega, decide_true, Bool.true_and]
          obtain ⟨r, hr⟩ : ∃ r, q - 1 = 2 * r := ⟨(q - 1) / 2, by omega⟩
          have hq2 : q = 2 * r + 1 := by omega
          rw [hr, hq2]
          cases hkj' : k - j with
          | zero => omega
          | succ t => simp [Nat.testBit_succ, show (2 * r + 1) / 2 = r by omega]
        have hbm1_hi : (b - 1).testBit k = (q - 1).testBit (k - j) := by
          rw [hbm1, testBit_mul_two_pow_add_lt _ _ j k (Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos)
            (by omega)]
        have hr_hi : ((q - 1) * 2 ^ j).testBit k = (q - 1).testBit (k - j) := by
          rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
          simp [show k ≥ j by omega]
        rw [hb_hi, hbm1_hi, hr_hi, Bool.and_self]
  rw [hbit_and]
  by_cases hm : m = j
  · subst hm
    simp only [↓reduceIte]
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
    simp [Nat.testBit_zero, show (q - 1) % 2 = 0 by omega]
  · simp only [hm, ↓reduceIte]
    by_cases hlt : m < j
    · rw [hlo m hlt, Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ m ≥ j by omega]
    · have hgt : j < m := by omega
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul, hq, Nat.testBit_two_pow_mul]
      simp only [show m ≥ j by omega, decide_true, Bool.true_and]
      obtain ⟨r, hr⟩ : ∃ r, q - 1 = 2 * r := ⟨(q - 1) / 2, by omega⟩
      have hq2 : q = 2 * r + 1 := by omega
      rw [hr, hq2]
      cases hm' : m - j with
      | zero => omega
      | succ t => simp [Nat.testBit_succ, show (2 * r + 1) / 2 = r by omega]

private lemma embedByte_xor_bit (b : Cslib.Crypto.Byte) (j : Fin 8)
    (htb : b.val.testBit j.val = true) (hlo : ∀ m < j.val, b.val.testBit m = false) :
    let prev : Cslib.Crypto.Byte := ⟨b.val &&& (b.val - 1), lt_of_le_of_lt Nat.and_le_left b.isLt⟩
    embedByte prev + embedBasis j = embedByte b := by
  intro prev
  unfold embedByte
  have hsplit : ∀ k : Fin 8,
      (if prev.val.testBit k.val then embedBasis k else (0 : GF128)) +
        (if k = j then embedBasis j else 0) =
      if b.val.testBit k.val then embedBasis k else 0 := by
    intro k
    have hprev : prev.val.testBit k.val = if k.val = j.val then false else b.val.testBit k.val :=
      nat_and_pred_testBit b.val j.val (by
        by_contra h0; push Not at h0
        have hb0 : b.val = 0 := Nat.le_zero.mp h0
        rw [hb0, Nat.zero_testBit] at htb; exact Bool.false_ne_true htb) htb hlo k.val
    rw [hprev]
    by_cases hkj : k = j
    · subst hkj; simp [htb]
    · have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [hkj, hne]
  calc
    (∑ k : Fin 8, if prev.val.testBit k.val then embedBasis k else 0) + embedBasis j
      = (∑ k : Fin 8, if prev.val.testBit k.val then embedBasis k else 0) +
          ∑ k : Fin 8, if k = j then embedBasis j else 0 := by simp
    _ = ∑ k : Fin 8, ((if prev.val.testBit k.val then embedBasis k else 0) +
          if k = j then embedBasis j else 0) := (Finset.sum_add_distrib).symm
    _ = ∑ k : Fin 8, if b.val.testBit k.val then embedBasis k else 0 :=
        Finset.sum_congr rfl fun k _ => hsplit k

/-- `vole_mole.voleith.gf128.EMBED8` succeeds and entry `b` equals `embedByte b` in `GF128`. -/
theorem embed8_table_spec :
    ∃ arr, voleith.gf128.EMBED8 = .ok arr ∧
      ∀ b : Cslib.Crypto.Byte,
        blockToGF128 (arr.val[b.val]'(by rw [arr.property]; exact b.isLt)) = embedByte b := by
  have hnb : 8 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hloop0 :
      ∀ (rem b : ℕ) (hb1 : 1 ≤ b) (hb256 : b ≤ 256) (hrem : 256 - b = rem)
        (t : Aeneas.Std.Array Std.U128 256#usize)
        (ht : ∀ k : Cslib.Crypto.Byte, k.val < b →
          blockToGF128 (t.val[k.val]'(by rw [t.property]; exact k.isLt)).bv = embedByte k),
        ∃ t', voleith.gf128.EMBED8_loop0 t
            (UScalar.ofNatCore b (lt_two_pow_usize_of_le_u32 (by omega))) = .ok t' ∧
          ∀ k : Cslib.Crypto.Byte,
            blockToGF128 (t'.val[k.val]'(by rw [t'.property]; exact k.isLt)).bv = embedByte k := by
    intro rem
    induction rem with
    | zero =>
      intro b hb1 hb256 hrem t ht
      have hge :
          ¬ (UScalar.ofNatCore b (lt_two_pow_usize_of_le_u32 (by omega)) : Std.Usize) <
              256#usize := by
        change ¬ b < 256; omega
      have hbody : voleith.gf128.EMBED8_loop0.body t
          (UScalar.ofNatCore b (lt_two_pow_usize_of_le_u32 (by omega))) = .ok (.done t) := by
        simp [voleith.gf128.EMBED8_loop0.body, hge]
      unfold voleith.gf128.EMBED8_loop0
      rw [loop_done _ _ _ hbody]
      exact ⟨t, rfl, fun k => ht k (by omega)⟩
    | succ rem ih =>
      intro b hb1 hb256 hrem t ht
      have hblt : b < 256 := by omega
      let bU : Std.Usize := UScalar.ofNatCore b (lt_two_pow_usize_of_le_u32 (by omega))
      let bm1U : Std.Usize := UScalar.ofNatCore (b - 1) (lt_two_pow_usize_of_le_u32 (by omega))
      let b1U : Std.Usize := UScalar.ofNatCore (b + 1) (lt_two_pow_usize_of_le_u32 (by omega))
      have htz_spec := natTrailingZeros_spec b System.Platform.numBits (by omega)
        (lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide : 0 < 2) hnb))
      set jVal : ℕ := _root_.natTrailingZeros b System.Platform.numBits
      have hj8 : jVal < 8 := by
        by_contra hge
        have hfalse : b.testBit jVal = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hblt
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hge)))
        have htb := htz_spec.2.1
        rw [hfalse] at htb
        exact Bool.false_ne_true htb
      have hjFin : jVal < 2 ^ UScalarTy.Usize.numBits := lt_two_pow_usize_of_le_u32 (by omega)
      let jU : Std.Usize := UScalar.ofNatCore jVal hjFin
      have htz_cast :
          UScalar.cast .Usize (UScalar.ofNatCore (ty := .U32) jVal (by
            simp only [UScalarTy.numBits]; omega)) = jU := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.cast_val_eq, jU, UScalar.ofNatCore_val_eq]
        exact Nat.mod_eq_of_lt hjFin
      have hbasis : ∃ bas : Std.U128,
          (if jU = 0#usize then Result.ok 1#u128
           else do let i1 ← jU - 1#usize; Array.index_usize voleith.gf128.GF8_IN_GF128 i1) =
            .ok bas ∧
          blockToGF128 bas.bv = embedBasis ⟨jVal, hj8⟩ := by
        by_cases hj0 : jU = 0#usize
        · have hjv0 : jVal = 0 := congrArg UScalar.val hj0
          refine ⟨1#u128, by simp [hj0], ?_⟩
          have hfin : (⟨jVal, hj8⟩ : Fin 8) = 0 := Fin.ext hjv0
          rw [hfin, embedBasis_pow 0]
          exact blockToGF128_one.trans (pow_zero _).symm
        · have hjpos : 1 ≤ jVal := by
            have : jVal ≠ 0 := fun h => hj0 (UScalar.eq_of_val_eq h)
            omega
          let jm1 : Std.Usize :=
            UScalar.ofNatCore (jVal - 1) (lt_two_pow_usize_of_le_u32 (by omega))
          have hsub : jU - 1#usize = Result.ok jm1 := by
            obtain ⟨z, hz, hzv, _⟩ := spec_elim (Usize.sub_spec (x := jU) (y := 1#usize)
              (by change 1 ≤ jVal; omega))
            rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
          obtain ⟨v, hv, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec
            voleith.gf128.GF8_IN_GF128 jm1
            (show jm1.val < voleith.gf128.GF8_IN_GF128.val.length by
              rw [voleith.gf128.GF8_IN_GF128.property]; change jVal - 1 < 7; omega))
          refine ⟨_, by rw [ite_eq_right hj0, hsub, bind_ok, hv], ?_⟩
          have hval := gf8_in_gf128_val ⟨jVal - 1, by omega⟩
          simp only [blockToGF128, embedBasis]
          congr 1; apply Fin.ext
          change (voleith.gf128.GF8_IN_GF128.val[jVal - 1]'(by
            rw [voleith.gf128.GF8_IN_GF128.property]; change jVal - 1 < 7; omega)).val =
            embedBasisCodes ⟨jVal, hj8⟩
          rw [hval]; congr 1; apply Fin.ext; dsimp only; omega
      obtain ⟨bas, hbas_eq, hbas_gf⟩ := hbasis
      have hsub_b : bU - 1#usize = Result.ok bm1U := by
        obtain ⟨z, hz, hzv, _⟩ := spec_elim (Usize.sub_spec (x := bU) (y := 1#usize)
          (by change 1 ≤ b; omega))
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      have hadd_b : bU + 1#usize = Result.ok b1U := by
        obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := bU) (y := 1#usize)
          (by have := usize_max_ge_u32; change b + 1 ≤ Usize.max; omega)
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      have hand_lt : (bU &&& bm1U).val < b := by
        rw [UScalar.val_and]
        have hle : b &&& (b - 1) ≤ b - 1 := Nat.and_le_right
        change b &&& (b - 1) < b; omega
      have htlen : t.val.length = 256 := t.property
      have hand_lt_t : (bU &&& bm1U).val < t.val.length := by omega
      let newVal : Std.U128 := (t.val[(bU &&& bm1U).val]'hand_lt_t) ^^^ bas
      obtain ⟨prevV, hprevV, rfl⟩ := spec_elim
        (Aeneas.Std.Array.index_usize_spec t (bU &&& bm1U) hand_lt_t)
      obtain ⟨t1, ht1, rfl⟩ := spec_elim (Aeneas.Std.Array.update_spec t bU newVal
        (show bU.val < t.val.length by change b < t.val.length; omega))
      have hbody : voleith.gf128.EMBED8_loop0.body t bU =
          .ok (.cont (t.set bU newVal, b1U)) := by
        unfold voleith.gf128.EMBED8_loop0.body
        rw [ite_eq_left (show bU < 256#usize from hblt)]
        simp only [core.num.Usize.trailing_zeros, lift, bind_ok]
        have hbU : bU.val = b := rfl
        have htz_eq : UScalar.cast .Usize
            (UScalar.ofNatCore (ty := .U32)
              (_root_.natTrailingZeros bU.val System.Platform.numBits) (by
                simp only [UScalarTy.numBits, hbU]
                have := htz_spec.1; change _ < _; omega)) = jU :=
          htz_cast
        rw [htz_eq, hbas_eq, bind_ok, hsub_b, bind_ok, hprevV, bind_ok, ht1, bind_ok,
          hadd_b, bind_ok]
      unfold voleith.gf128.EMBED8_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih (b + 1) (by omega) (by omega) (by omega)
      intro k hk
      by_cases hkb : k.val = b
      · have hset :
            (t.set bU newVal).val[k.val]'(by rw [(t.set bU newVal).property]; exact k.isLt) =
            newVal := by
          simp only [Array.set_val_eq, List.getElem_set,
            show bU.val = k.val by change b = k.val; omega, ↓reduceIte]
        rw [hset]
        have hbv_xor : newVal.bv = (t.val[(bU &&& bm1U).val]'hand_lt_t).bv ^^^ bas.bv := rfl
        rw [hbv_xor, blockToGF128_xor, hbas_gf]
        have hprev_eq := ht ⟨(bU &&& bm1U).val, by omega⟩ hand_lt
        rw [hprev_eq]
        have hk_eq : k = ⟨b, hblt⟩ := Fin.ext hkb
        rw [hk_eq]
        have hprev_val : (⟨(bU &&& bm1U).val, by omega⟩ : Cslib.Crypto.Byte) =
            ⟨b &&& (b - 1), lt_of_le_of_lt Nat.and_le_left hblt⟩ :=
          Fin.ext (UScalar.val_and bU bm1U)
        rw [hprev_val]
        exact embedByte_xor_bit ⟨b, hblt⟩ ⟨jVal, hj8⟩ htz_spec.2.1 htz_spec.2.2
      · have hset :
            (t.set bU newVal).val[k.val]'(by rw [(t.set bU newVal).property]; exact k.isLt) =
            t.val[k.val]'(by rw [t.property]; exact k.isLt) := by
          simp only [Array.set_val_eq, List.getElem_set,
            show bU.val ≠ k.val by change b ≠ k.val; omega, ↓reduceIte]
        rw [hset]
        exact ht k (by omega)
  have hloop1 :
      ∀ (t : Aeneas.Std.Array Std.U128 256#usize)
        (rem i : ℕ) (hi : i ≤ 256) (hrem : 256 - i = rem)
        (out : Aeneas.Std.Array Block 256#usize)
        (hout : ∀ k : Cslib.Crypto.Byte, k.val < i →
          out.val[k.val]'(by rw [out.property]; exact k.isLt) =
            (t.val[k.val]'(by rw [t.property]; exact k.isLt)).bv),
        ∃ arr, voleith.gf128.EMBED8_loop1 t out
            (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))) = .ok arr ∧
          ∀ k : Cslib.Crypto.Byte,
            arr.val[k.val]'(by rw [arr.property]; exact k.isLt) =
              (t.val[k.val]'(by rw [t.property]; exact k.isLt)).bv := by
    intro t rem
    induction rem with
    | zero =>
      intro i hi hrem out hout
      have hge :
          ¬ (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega)) : Std.Usize) <
              256#usize := by
        change ¬ i < 256; omega
      have hbody : voleith.gf128.EMBED8_loop1.body t out
          (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))) = .ok (.done out) := by
        simp [voleith.gf128.EMBED8_loop1.body, hge]
      unfold voleith.gf128.EMBED8_loop1
      rw [loop_done _ _ _ hbody]
      exact ⟨out, rfl, fun k => hout k (by omega)⟩
    | succ rem ih =>
      intro i hi hrem out hout
      have hilt : i < 256 := by omega
      let iU : Std.Usize := UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))
      let i1U : Std.Usize := UScalar.ofNatCore (i + 1) (lt_two_pow_usize_of_le_u32 (by omega))
      have hadd_i : iU + 1#usize = Result.ok i1U := by
        obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := iU) (y := 1#usize)
          (by have := usize_max_ge_u32; change i + 1 ≤ Usize.max; omega)
        rw [hz]; exact congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl))
      obtain ⟨v, hv, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec t iU
        (show iU.val < t.val.length by rw [t.property]; change i < 256; omega))
      obtain ⟨out1, hout1, rfl⟩ := spec_elim (Aeneas.Std.Array.update_spec out iU
        (t.val[iU.val]'(by rw [t.property]; change i < 256; omega)).bv
        (show iU.val < out.val.length by rw [out.property]; change i < 256; omega))
      have hbody : voleith.gf128.EMBED8_loop1.body t out iU =
          .ok (.cont (out.set iU
            (t.val[iU.val]'(by rw [t.property]; change i < 256; omega)).bv, i1U)) := by
        unfold voleith.gf128.EMBED8_loop1.body
        rw [ite_eq_left (show iU < 256#usize from hilt), hv, bind_ok]
        simp only [_root_.voleith.block.Block.from_u128_const, bind_ok, hout1, hadd_i]
      unfold voleith.gf128.EMBED8_loop1
      rw [loop_cont _ _ _ hbody]
      apply ih (i + 1) (by omega) (by omega)
      intro k hk
      by_cases hki : k.val = i
      · simp only [Array.set_val_eq, List.getElem_set,
          show iU.val = k.val by change i = k.val; omega, ↓reduceIte]
      · simp only [Array.set_val_eq, List.getElem_set,
          show iU.val ≠ k.val by change i ≠ k.val; omega, ↓reduceIte]
        exact hout k (by omega)
  obtain ⟨t1, ht1, ht1v⟩ := hloop0 255 1 (by decide) (by decide) (by decide)
    (Aeneas.Std.Array.repeat 256#usize 0#u128) (fun k hk => by
      have hk0 : k = 0 := Fin.ext (by change k.val = 0; omega)
      subst hk0
      have h0 : ((Aeneas.Std.Array.repeat 256#usize 0#u128).val[0]'(by
          rw [(Aeneas.Std.Array.repeat 256#usize 0#u128).property]; decide)).bv = 0#128 := by
        simp only [Aeneas.Std.Array.repeat_val, List.getElem_replicate]; rfl
      change blockToGF128 ((Aeneas.Std.Array.repeat 256#usize 0#u128).val[0]'(by
          rw [(Aeneas.Std.Array.repeat 256#usize 0#u128).property]; decide)).bv = embedByte 0
      rw [h0, blockToGF128_zero]
      unfold embedByte
      symm
      exact Finset.sum_eq_zero fun j _ => by simp)
  obtain ⟨arr, harr, harrv⟩ := hloop1 t1 256 0 (by decide) (by decide)
    (Aeneas.Std.Array.repeat 256#usize 0#128) (fun _ hk => by omega)
  refine ⟨arr, ?_, fun k => by rw [harrv k, ht1v k]⟩
  rw [voleith.gf128.EMBED8.eq_def]
  simp only [ht1, _root_.voleith.block.Block.ZERO, bind_ok]
  exact harr

/-- `vole_mole.voleith.gf128.embed8` succeeds on every `u8` and matches
`embedByte (u8ToByte b) = embedF256 (f256EquivByte.symm (u8ToByte b))` in `GF128`. -/
theorem embed8_spec (b : Std.U8) :
    ∃ blk, voleith.gf128.embed8 b = .ok blk ∧
      blockToGF128 blk = embedByte (u8ToByte b) ∧
      blockToGF128 blk = embedF256 (Cslib.Crypto.UOV.f256EquivByte.symm (u8ToByte b)) := by
  obtain ⟨arr, harr, harrv⟩ := embed8_table_spec
  have hb256 : b.val < 256 := b.hmax
  have hcast : (UScalar.cast .Usize b : Std.Usize).val = b.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_two_pow_usize_of_le_u32 (by omega))
  obtain ⟨blk, hblk, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec arr
    (UScalar.cast .Usize b) (show (UScalar.cast .Usize b : Std.Usize).val < arr.val.length by
      rw [arr.property, hcast]; exact hb256))
  refine ⟨arr.val[(UScalar.cast .Usize b : Std.Usize).val]'(by
      rw [arr.property, hcast]; exact hb256), ?_, ?_, ?_⟩
  · unfold voleith.gf128.embed8
    rw [harr, bind_ok]
    simp only [lift, bind_ok]
    exact hblk
  · have h := harrv (u8ToByte b)
    have hidx : (arr.val[(UScalar.cast .Usize b : Std.Usize).val]'(by
        rw [arr.property, hcast]; exact hb256)) =
      (arr.val[(u8ToByte b).val]'(by rw [arr.property]; exact (u8ToByte b).isLt)) := by
      congr 1
    rw [hidx]; exact h
  · rw [embedF256_f256EquivByte_symm]
    have h := harrv (u8ToByte b)
    have hidx : (arr.val[(UScalar.cast .Usize b : Std.Usize).val]'(by
        rw [arr.property, hcast]; exact hb256)) =
      (arr.val[(u8ToByte b).val]'(by rw [arr.property]; exact (u8ToByte b).isLt)) := by
      congr 1
    rw [hidx]; exact h

end VoleMoleRefinement
