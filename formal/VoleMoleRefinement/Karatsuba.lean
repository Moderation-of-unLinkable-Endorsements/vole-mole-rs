/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Aeneas
public import VoleMoleRust.Funs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Refinement proofs for `GF(2^128)` arithmetic and Karatsuba polynomial multiplication

Proves functional correctness and panic-freedom of the Aeneas-extracted Rust routines in
`vole_mole::voleith::gf128` and `vole_mole::voleith::qs`:

1. `clmul64_toPoly`: 64×64 → 128 carry-less multiplication equals multiplication in `(ZMod 2)[X]`.
2. `wide_zero_spec`, `wide_xor_spec`, `wide_mul_spec`, `wide_add_mul_spec`: exact semantics of the
   3-limb lazy `Wide { lo, mid, hi }` representation `lo + mid * X^64 + hi * X^128` in
   `(ZMod 2)[X]`, including the 128-bit Karatsuba carry-less product.
3. `wide_reduce_spec`, `gf128_mul_spec`: two-step reduction modulo the monic polynomial
   `gf128Modulus = X^128 + X^7 + X^2 + X + 1` (matching `MODULUS = 135 = 0x87`).
4. `kmul_2_spec`, `kmul_3_spec`, `kmul_4_spec`, `kmul_8_spec`, `kmul_9_add_spec`,
   `kmul_16_add_spec`: exact polynomial multiplication over `(ZMod 2)[X]`.
5. `poly_mul_spec`: exact polynomial multiplication for all `a, b` with
   `C.val = a.val.length + b.val.length`, covering all 8 Karatsuba fast paths
   `(2,2), (3,3), (3,6), (4,4), (8,8), (9,9), (9,18), (16,16)` and the schoolbook fallback.
-/

public section

noncomputable section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std Polynomial
open vole_mole

private abbrev Block := _root_.voleith.block.Block
private abbrev Wide := voleith.gf128.Wide
private abbrev F2Poly := Polynomial (ZMod 2)

/-! ### Characteristic-2 Karatsuba identities -/

private lemma poly_ext {R : Type} [Semiring R] {p q : Polynomial R}
    (h : ∀ k, p.coeff k = q.coeff k) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

private lemma f2poly_two_eq_zero : (2 : F2Poly) = 0 := by
  change Polynomial.C (2 : ZMod 2) = 0
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

private lemma f2poly_poly_two_eq_zero : (2 : Polynomial F2Poly) = 0 := by
  change Polynomial.C (2 : F2Poly) = 0
  rw [f2poly_two_eq_zero, map_zero]

private lemma karatsuba2_id {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    (a0 a1 b0 b1 T : R) :
    a0 * b0 + ((a0 + a1) * (b0 + b1) + a0 * b0 + a1 * b1) * T + a1 * b1 * (T * T) =
      (a0 + a1 * T) * (b0 + b1 * T) := by
  calc
    a0 * b0 + ((a0 + a1) * (b0 + b1) + a0 * b0 + a1 * b1) * T + a1 * b1 * (T * T)
        = (a0 + a1 * T) * (b0 + b1 * T) + 2 * ((a0 * b0 + a1 * b1) * T) := by ring
    _ = (a0 + a1 * T) * (b0 + b1 * T) := by rw [h2]; ring

private lemma karatsuba3_id {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    (a0 a1 a2 b0 b1 b2 T : R) :
    a0 * b0
      + ((a0 + a1) * (b0 + b1) + a0 * b0 + a1 * b1) * T
      + ((a0 + a2) * (b0 + b2) + a0 * b0 + a1 * b1 + a2 * b2) * T ^ 2
      + ((a1 + a2) * (b1 + b2) + a1 * b1 + a2 * b2) * T ^ 3
      + a2 * b2 * T ^ 4 =
    (a0 + a1 * T + a2 * T ^ 2) * (b0 + b1 * T + b2 * T ^ 2) := by
  calc
    _ = (a0 + a1 * T + a2 * T ^ 2) * (b0 + b1 * T + b2 * T ^ 2) +
          2 * ((a0 * b0 + a1 * b1) * T + (a0 * b0 + a2 * b2) * T ^ 2 +
               (a1 * b1 + a2 * b2) * T ^ 3) := by ring
    _ = (a0 + a1 * T + a2 * T ^ 2) * (b0 + b1 * T + b2 * T ^ 2) := by rw [h2]; ring

/-! ### Bit-vector to `(ZMod 2)[X]` interpretation -/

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

/-- The `k`-th coefficient of `bv64ToPoly x` is `1` iff bit `k` of `x` is set. -/
@[simp] theorem bv64ToPoly_coeff (x : BitVec 64) (k : ℕ) :
    (bv64ToPoly x).coeff k = if x.getLsbD k then 1 else 0 :=
  bvToPoly_coeff x k

/-- The `k`-th coefficient of `blockToPoly x` is `1` iff bit `k` of `x` is set. -/
@[simp] theorem blockToPoly_coeff (x : BitVec 128) (k : ℕ) :
    (blockToPoly x).coeff k = if x.getLsbD k then 1 else 0 :=
  bvToPoly_coeff x k

/-- Every `blockToPoly x` has degree strictly less than `128`. -/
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

/-! ### `clmul64` and `GF(2^128)` (`Wide` and `gf128.mul`) -/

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

/-- `Wide::xor` succeeds and adds the represented polynomials in `(ZMod 2)[X]`. -/
theorem wide_xor_spec (a b : voleith.gf128.Wide) :
    ∃ w, voleith.gf128.Wide.xor a b = .ok w ∧ wideToPoly w = wideToPoly a + wideToPoly b := by
  refine ⟨{ lo := a.lo ^^^ b.lo, mid := a.mid ^^^ b.mid, hi := a.hi ^^^ b.hi }, ?_, ?_⟩
  · simp [voleith.gf128.Wide.xor,
      _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor]
  · simp only [wideToPoly, blockToPoly_xor]; ring

/-- `Wide::mul` (128-bit Karatsuba carry-less multiply) succeeds and computes the exact
product `blockToPoly a * blockToPoly b` in `(ZMod 2)[X]`. -/
theorem wide_mul_spec (a b : _root_.voleith.block.Block) :
    ∃ w, voleith.gf128.Wide.mul a b = .ok w ∧
      wideToPoly w = blockToPoly a * blockToPoly b := by
  unfold voleith.gf128.Wide.mul
  simp only [_root_.voleith.block.Block.clmul_ll, _root_.voleith.block.Block.clmul_hh,
    _root_.voleith.block.Block.shr64,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [wideToPoly, blockToPoly_xor, clmul64_toPoly, setWidth64_xor, setWidth64_shr64,
    bv64ToPoly_xor]
  rw [blockToPoly_split a, blockToPoly_split b, show (X : F2Poly) ^ 128 = X ^ 64 * X ^ 64 by ring]
  exact karatsuba2_id f2poly_two_eq_zero _ _ _ _ (X ^ 64)

/-- `Wide::add_mul` succeeds and accumulates `blockToPoly a * blockToPoly b` into `acc`. -/
theorem wide_add_mul_spec (acc : voleith.gf128.Wide) (a b : _root_.voleith.block.Block) :
    ∃ w, voleith.gf128.Wide.add_mul acc a b = .ok w ∧
      wideToPoly w = wideToPoly acc + blockToPoly a * blockToPoly b := by
  obtain ⟨p, hp, hpv⟩ := wide_mul_spec a b
  unfold voleith.gf128.Wide.add_mul
  simp only [hp, _root_.voleith.block.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign,
    bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [← hpv]
  simp only [wideToPoly, blockToPoly_xor]; ring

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

/-- `gf128::mul` succeeds and computes `(blockToPoly a * blockToPoly b) %ₘ gf128Modulus`. -/
theorem gf128_mul_spec (a b : _root_.voleith.block.Block) :
    ∃ r, voleith.gf128.mul a b = .ok r ∧
      blockToPoly r = (blockToPoly a * blockToPoly b) %ₘ gf128Modulus := by
  obtain ⟨w, hw, hwv⟩ := wide_mul_spec a b
  obtain ⟨r, hr, hrv⟩ := wide_reduce_spec w
  refine ⟨r, ?_, by rwa [← hwv]⟩
  simp [voleith.gf128.mul, hw, hr]

/-! ### List / slice / array to polynomial interpretation -/

/-- Interpret a list `l` via a coefficient map `f : α → R` as the polynomial
`∑_{i < |l|} C (f l[i]) * X ^ i`. -/
@[expose] def listToPoly {α R : Type} [Semiring R] (f : α → R) : List α → Polynomial R
  | [] => 0
  | x :: xs => Polynomial.C (f x) + listToPoly f xs * X

/-- Interpret a slice of `Block`s as a polynomial over `Polynomial (ZMod 2)`. -/
@[expose] def sliceToPoly (s : Slice _root_.voleith.block.Block) :
    Polynomial (Polynomial (ZMod 2)) :=
  listToPoly blockToPoly s.val

/-- Interpret a slice of `Wide` accumulators as a polynomial over `Polynomial (ZMod 2)`. -/
@[expose] def wideSliceToPoly (s : Slice voleith.gf128.Wide) :
    Polynomial (Polynomial (ZMod 2)) :=
  listToPoly wideToPoly s.val

/-- Interpret an array of `Wide` accumulators as a polynomial over `Polynomial (ZMod 2)`. -/
@[expose] def wideArrayToPoly {n : Std.Usize} (a : Aeneas.Std.Array voleith.gf128.Wide n) :
    Polynomial (Polynomial (ZMod 2)) :=
  listToPoly wideToPoly a.val

private lemma listToPoly_coeff {α R : Type} [Semiring R] (f : α → R) (l : List α) (k : ℕ) :
    (listToPoly f l).coeff k = if h : k < l.length then f l[k] else 0 := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons x xs ih =>
    cases k with
    | zero => simp [listToPoly, coeff_C_zero]
    | succ k =>
      simp only [listToPoly, coeff_add, coeff_C_succ, zero_add, coeff_mul_X, ih k,
        List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]

/-- Coefficient formula for `sliceToPoly`. -/
@[simp] theorem sliceToPoly_coeff (s : Slice _root_.voleith.block.Block) (k : ℕ) :
    (sliceToPoly s).coeff k = if h : k < s.val.length then blockToPoly s.val[k] else 0 :=
  listToPoly_coeff blockToPoly s.val k

/-- Coefficient formula for `wideSliceToPoly`. -/
@[simp] theorem wideSliceToPoly_coeff (s : Slice voleith.gf128.Wide) (k : ℕ) :
    (wideSliceToPoly s).coeff k = if h : k < s.val.length then wideToPoly s.val[k] else 0 :=
  listToPoly_coeff wideToPoly s.val k

/-- Coefficient formula for `wideArrayToPoly`. -/
@[simp] theorem wideArrayToPoly_coeff {n : Std.Usize}
    (a : Aeneas.Std.Array voleith.gf128.Wide n) (k : ℕ) :
    (wideArrayToPoly a).coeff k = if h : k < a.val.length then wideToPoly a.val[k] else 0 :=
  listToPoly_coeff wideToPoly a.val k

/-- Explicit Cauchy-convolution formula for the `k`-th coefficient of
`sliceToPoly a * sliceToPoly b`. -/
theorem sliceToPoly_mul_coeff (a b : Slice _root_.voleith.block.Block) (k : ℕ) :
    (sliceToPoly a * sliceToPoly b).coeff k =
      ∑ ij ∈ Finset.antidiagonal k,
        (if hi : ij.1 < a.val.length then blockToPoly a.val[ij.1] else 0) *
        (if hj : ij.2 < b.val.length then blockToPoly b.val[ij.2] else 0) := by
  simp only [coeff_mul, sliceToPoly_coeff]

private lemma listToPoly_append {α R : Type} [CommRing R] (f : α → R) (l₁ l₂ : List α) :
    listToPoly f (l₁ ++ l₂) = listToPoly f l₁ + listToPoly f l₂ * X ^ l₁.length := by
  induction l₁ with
  | nil => simp [listToPoly]
  | cons x xs ih =>
    simp only [List.cons_append, listToPoly, ih, List.length_cons, pow_succ]
    ring

private lemma listToPoly_replicate_zero {α R : Type} [Semiring R] (f : α → R) (z : α)
    (hz : f z = 0) (n : ℕ) : listToPoly f (List.replicate n z) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, listToPoly, hz, ih]

private lemma listToPoly_take_succ {α R : Type} [CommRing R] (f : α → R) (l : List α)
    (i : ℕ) (hi : i < l.length) :
    listToPoly f (l.take (i + 1)) = listToPoly f (l.take i) + monomial i (f l[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, listToPoly_append]
  simp only [listToPoly, zero_mul, add_zero, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    C_mul_X_pow_eq_monomial]

private lemma listToPoly_set_add {α R : Type} [CommRing R] (f : α → R) (l : List α)
    (i : ℕ) (hi : i < l.length) (w' : α) (d : R) (hw : f w' = f l[i] + d) :
    listToPoly f (l.set i w') = listToPoly f l + monomial i d := by
  apply poly_ext; intro k
  rw [coeff_add, listToPoly_coeff, listToPoly_coeff, coeff_monomial]
  by_cases hk : k < l.length
  · have hk' : k < (l.set i w').length := by simpa using hk
    simp only [hk, hk', ↓reduceDIte, List.getElem_set]
    by_cases hik : i = k
    · subst hik; simp [hw]
    · simp [hik]
  · have hk' : ¬ k < (l.set i w').length := by simpa using hk
    have hik : i ≠ k := by omega
    simp [hk, hik]

private lemma list_eq_take_slice_drop {α : Type} (l : List α) (i m : ℕ) :
    l.take i ++ l.slice i (i + m) ++ l.drop (i + m) = l := by
  simp only [List.slice, Nat.add_sub_cancel_left, List.append_assoc]
  rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

private lemma listToPoly_setSlice_add {α R : Type} [CommRing R] (f : α → R)
    (l s' : List α) (i : ℕ) (d : Polynomial R) (hi : i + s'.length ≤ l.length)
    (hs' : listToPoly f s' = listToPoly f (l.slice i (i + s'.length)) + d) :
    listToPoly f (l.setSlice! i s') = listToPoly f l + d * X ^ i := by
  have hmin : min s'.length (l.length - i) = s'.length := by omega
  have hset : l.setSlice! i s' = l.take i ++ s' ++ l.drop (i + s'.length) := by
    simp [List.setSlice!, hmin]
  have hlen_take : (l.take i).length = i := by rw [List.length_take]; omega
  have hlen_slice : (l.slice i (i + s'.length)).length = s'.length := by
    rw [List.slice_length]; omega
  have hdecomp : l = l.take i ++ l.slice i (i + s'.length) ++ l.drop (i + s'.length) :=
    (list_eq_take_slice_drop l i s'.length).symm
  rw [hset]
  conv_rhs => rw [hdecomp]
  simp only [listToPoly_append, List.length_append, hlen_take, hlen_slice, hs']
  ring

private lemma listToPoly_slice_split {α R : Type} [CommRing R] (f : α → R)
    (l : List α) (a b : ℕ) (hab : a + b ≤ l.length) :
    listToPoly f (l.slice 0 (a + b)) =
      listToPoly f (l.slice 0 a) + listToPoly f (l.slice a (a + b)) * X ^ a := by
  have h : l.slice 0 (a + b) = l.slice 0 a ++ l.slice a (a + b) := by
    simp only [List.slice, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel_left]
    exact List.take_add
  rw [h, listToPoly_append, List.slice_length]
  have : min (l.length - 0) (a - 0) = a := by omega
  rw [this]

private lemma list_slice_full {α : Type} (l : List α) : l.slice 0 l.length = l := by
  simp [List.slice]

private lemma listToPoly_split2 {α R : Type} [CommRing R] (f : α → R)
    (l : List α) (m : ℕ) (hl : l.length = m + m) :
    listToPoly f l =
      listToPoly f (l.slice 0 m) + listToPoly f (l.slice m (m + m)) * X ^ m := by
  have h := listToPoly_slice_split f l m m (by omega)
  rwa [← hl, list_slice_full, hl] at h

private lemma listToPoly_split3 {α R : Type} [CommRing R] (f : α → R)
    (l : List α) (hl : l.length = 9) :
    listToPoly f l =
      listToPoly f (l.slice 0 3) + listToPoly f (l.slice 3 6) * X ^ 3 +
        listToPoly f (l.slice 6 9) * X ^ 6 := by
  have h1 := listToPoly_slice_split f l 6 3 (by omega)
  have h2 := listToPoly_slice_split f l 3 3 (by omega)
  change listToPoly f (l.slice 0 9) = _ at h1
  change listToPoly f (l.slice 0 6) = _ at h2
  rw [← hl, list_slice_full] at h1
  rw [h1, h2]

private lemma listToPoly_slice_xor (s arr : List Block) (o1 o2 m : ℕ)
    (harr : arr.length = m) (h1 : o1 + m ≤ s.length) (h2 : o2 + m ≤ s.length)
    (hget : ∀ k (hk : k < m),
      arr[k]'(by omega) = s[o1 + k]'(by omega) ^^^ s[o2 + k]'(by omega)) :
    listToPoly blockToPoly arr =
      listToPoly blockToPoly (s.slice o1 (o1 + m)) +
        listToPoly blockToPoly (s.slice o2 (o2 + m)) := by
  apply poly_ext; intro k
  rw [coeff_add, listToPoly_coeff, listToPoly_coeff, listToPoly_coeff]
  have hl1 : (s.slice o1 (o1 + m)).length = m := by rw [List.slice_length]; omega
  have hl2 : (s.slice o2 (o2 + m)).length = m := by rw [List.slice_length]; omega
  by_cases hk : k < m
  · have hka : k < arr.length := by omega
    have hk1 : k < (s.slice o1 (o1 + m)).length := by omega
    have hk2 : k < (s.slice o2 (o2 + m)).length := by omega
    simp only [hka, hk1, hk2, ↓reduceDIte]
    simp only [hget k hk, blockToPoly_xor, List.slice, List.getElem_take, List.getElem_drop]
  · have hka : ¬ k < arr.length := by omega
    have hk1 : ¬ k < (s.slice o1 (o1 + m)).length := by omega
    have hk2 : ¬ k < (s.slice o2 (o2 + m)).length := by omega
    simp [hka, hk1, hk2]

private lemma monomial_shift {R : Type} [CommRing R] (i d : ℕ) (c : R) :
    monomial (i + d) c = monomial i c * X ^ d := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_add, mul_assoc]

private lemma list_eq_two {α : Type} (l : List α) (hl : l.length = 2) :
    l = [l[0], l[1]] := by
  match l, hl with
  | [_, _], _ => rfl

private lemma list_eq_three {α : Type} (l : List α) (hl : l.length = 3) :
    l = [l[0], l[1], l[2]] := by
  match l, hl with
  | [_, _, _], _ => rfl

/-! ### Compact Aeneas `Result` / indexing / loop helpers -/

private lemma spec_to_ok {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = .ok r ∧ P r := by
  cases m with
  | ret r => exact ⟨r, rfl, (WP.spec_ok r).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma usize_ofNat_val (x : ℕ) (h : x ≤ UScalar.cMax .Usize) :
    (Usize.ofNat x h).val = x := by simp

private lemma usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Std.Usize, a + b = Result.ok c ∧ c.val = a.val + b.val := by
  have hadd := @UScalar.add_equiv .Usize a b
  split at hadd
  · rename_i z heq
    exact ⟨z, by simpa using heq, hadd.2.1⟩
  · exfalso; simp only [UScalar.inBounds] at hadd; scalar_tac
  · exact hadd.elim

private lemma slice_index_usize_eq {α : Type} (s : Slice α) (i : Std.Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = .ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

private lemma array_index_usize_eq {α : Type} {n : Std.Usize}
    (a : Aeneas.Std.Array α n) (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_usize a i = .ok a.val[i.val] := by
  simp [Aeneas.Std.Array.index_usize, List.getElem?_eq_getElem h]

private lemma array_update_eq {α : Type} {n : Std.Usize}
    (a : Aeneas.Std.Array α n) (i : Std.Usize) (x : α) (h : i.val < a.val.length) :
    Aeneas.Std.Array.update a i x = .ok (a.set i x) := by
  simp [Aeneas.Std.Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem h]

private lemma slice_update_eq {α : Type} (s : Slice α) (i : Std.Usize) (x : α)
    (h : i.val < s.val.length) : Slice.update s i x = .ok (s.set i x) := by
  simp [Slice.update, Slice.set, Slice.setAtNat, List.getElem?_eq_getElem h]

private lemma array_index_mut_usize_eq {α : Type} {n : Std.Usize}
    (a : Aeneas.Std.Array α n) (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_mut_usize a i = .ok (a.val[i.val], a.set i) := by
  simp [Aeneas.Std.Array.index_mut_usize, array_index_usize_eq a i h]

private lemma slice_index_rangeTo_ok {α : Type} (s : Slice α) (e : Std.Usize)
    (he : e.val ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α)
        s { «end» := e } = .ok t ∧ t.val = s.val.slice 0 e.val := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.length, he, ↓reduceIte]
  exact ⟨_, rfl, Slice.from_val _ _⟩

private lemma slice_index_range_ok {α : Type} (s : Slice α) (lo hi : Std.Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
        s { start := lo, «end» := hi } = .ok t ∧ t.val = s.val.slice lo.val hi.val := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index, Slice.length]
  have hcond : lo ≤ hi ∧ hi.val ≤ s.val.length := ⟨h1, h2⟩
  simp only [hcond, and_self, ↓reduceIte]
  exact ⟨_, rfl, Slice.from_val _ _⟩

private lemma array_index_mut_rangeTo_ok {α : Type} {n : Std.Usize}
    (a : Aeneas.Std.Array α n) (e : Std.Usize) (he : e.val ≤ n.val) :
    ∃ s back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice α))
        a { «end» := e } = .ok (s, back) ∧
      s.val = a.val.slice 0 e.val ∧
      ∀ s' : Slice α, (back s').val = a.val.setSlice! 0 s'.val := by
  have he' : e.val ≤ a.to_slice.val.length := by simp [a.property, he]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.length, he', ↓reduceIte,
    bind_tc_ok]
  refine ⟨_, _, rfl, by simp, fun s' => ?_⟩
  rw [Aeneas.Std.Array.from_slice_val]
  · simp
  · simp [a.property]

private lemma array_index_mut_range_ok {α : Type} {n : Std.Usize}
    (a : Aeneas.Std.Array α n) (lo hi : Std.Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ n.val) :
    ∃ s back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice α))
        a { start := lo, «end» := hi } = .ok (s, back) ∧
      s.val = a.val.slice lo.val hi.val ∧
      ∀ s' : Slice α, (back s').val = a.val.setSlice! lo.val s'.val := by
  have hcond : lo ≤ hi ∧ hi.val ≤ a.to_slice.val.length := ⟨h1, by simp [a.property, h2]⟩
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, Slice.length, hcond, and_self,
    ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, by simp, fun s' => ?_⟩
  rw [Aeneas.Std.Array.from_slice_val]
  · simp
  · simp [a.property]

private lemma copy_from_slice_eq {α : Type} (inst : core.marker.Copy α)
    (s src : Slice α) (h : s.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice inst s src = .ok src := by
  have hlen : s.len = src.len := UScalar.eq_of_val_eq (by simp [h])
  simp [core.slice.Slice.copy_from_slice, hlen]

private lemma range_next_some_ok (it : core.ops.range.Range Std.Usize)
    (hlt : it.start.val < it.«end».val) :
    ∃ it', core.iter.range.IteratorRange.next core.iter.range.StepUsize it =
        .ok (some it.start, it') ∧
      it'.start.val = it.start.val + 1 ∧ it'.«end» = it.«end» := by
  obtain ⟨⟨o, it'⟩, heq, ho, hs, he⟩ :=
    spec_to_ok (core.iter.range.IteratorRange.next_Usize_some_spec it hlt)
  subst ho
  exact ⟨it', heq, hs, he⟩

private lemma range_next_none_ok (it : core.ops.range.Range Std.Usize)
    (hge : it.«end».val ≤ it.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = .ok (none, it) := by
  obtain ⟨⟨o, it'⟩, heq, ho, hit⟩ :=
    spec_to_ok (core.iter.range.IteratorRange.next_Usize_none_spec it hge)
  subst ho; subst hit; exact heq

private lemma range_loop_spec {σ : Type}
    (body : core.ops.range.Range Std.Usize → σ →
      Result (ControlFlow (core.ops.range.Range Std.Usize × σ) σ))
    (n : Std.Usize) (inv : ℕ → σ → Prop)
    (hdone : ∀ (it : core.ops.range.Range Std.Usize) (st : σ),
      it.«end» = n → it.start.val = n.val → inv n.val st →
      body it st = .ok (.done st))
    (hstep : ∀ (it : core.ops.range.Range Std.Usize) (st : σ),
      it.«end» = n → it.start.val < n.val → inv it.start.val st →
      ∃ it' st', body it st = .ok (.cont (it', st')) ∧
        it'.«end» = n ∧ it'.start.val = it.start.val + 1 ∧ inv (it.start.val + 1) st')
    (it : core.ops.range.Range Std.Usize) (st : σ)
    (hend : it.«end» = n) (hle : it.start.val ≤ n.val) (hinv : inv it.start.val st) :
    ∃ st', loop (fun (it1, st1) => body it1 st1) (it, st) = .ok st' ∧ inv n.val st' := by
  generalize hrem : n.val - it.start.val = rem
  induction rem generalizing it st with
  | zero =>
    have heq : it.start.val = n.val := by omega
    rw [loop.eq_def]
    simp only [hdone it st hend heq (heq ▸ hinv), bind_ok]
    exact ⟨st, rfl, heq ▸ hinv⟩
  | succ rem ih =>
    have hlt : it.start.val < n.val := by omega
    obtain ⟨it', st', hbody, hend', hstart', hinv'⟩ := hstep it st hend hlt hinv
    rw [loop.eq_def]
    simp only [hbody, bind_ok]
    exact ih it' st' hend' (by omega) (hstart' ▸ hinv') (by omega)

private lemma from_fn_xor_ok (N : Std.Usize)
    (inst : core.ops.function.FnMut (Slice Block) Std.Usize Block)
    (s : Slice Block) (o1 o2 : ℕ)
    (h1 : o1 + N.val ≤ s.val.length) (h2 : o2 + N.val ≤ s.val.length)
    (hcall : ∀ (i : Std.Usize) (hi : i.val < N.val),
      inst.call_mut s i =
        .ok (s.val[o1 + i.val]'(by omega) ^^^ s.val[o2 + i.val]'(by omega), s)) :
    ∃ arr, core.array.from_fn N inst s = .ok arr ∧
      listToPoly blockToPoly arr.val =
        listToPoly blockToPoly (s.val.slice o1 (o1 + N.val)) +
          listToPoly blockToPoly (s.val.slice o2 (o2 + N.val)) := by
  have hspec := core.array.from_fn.spec N inst s
    (fun _ g => g = s)
    (fun j v => ∃ hj : j < N.val,
      v = s.val[o1 + j]'(by omega) ^^^ s.val[o2 + j]'(by omega))
    rfl
    (fun i g hi hg => by
      subst hg; rw [hcall i hi, WP.spec_ok]; exact ⟨⟨hi, rfl⟩, rfl⟩)
  obtain ⟨arr, harr, hpost⟩ := spec_to_ok hspec
  refine ⟨arr, harr, listToPoly_slice_xor s.val arr.val o1 o2 N.val arr.property h1 h2 ?_⟩
  intro k hk
  obtain ⟨_, hv⟩ := hpost k (by rw [arr.property]; exact hk)
  exact hv

private lemma xor_call_zero (s : Slice Block) (off i : Std.Usize) (N : ℕ)
    (hi : i.val < N) (hlen : off.val + N ≤ s.val.length) :
    (do
      let b ← Slice.index_usize s i
      let i1 ← i + off
      let b1 ← Slice.index_usize s i1
      let b2 ← _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b b1
      Result.ok (b2, s)) =
    .ok (s.val[0 + i.val]'(by omega) ^^^ s.val[off.val + i.val]'(by omega), s) := by
  have hmax : i.val + off.val ≤ Usize.max := by have := s.property; omega
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok i off hmax
  simp only [slice_index_usize_eq s i (by omega), hi1,
    slice_index_usize_eq s i1 (by omega),
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, bind_tc_ok,
    Nat.zero_add, hi1v, Nat.add_comm i.val off.val]

private lemma xor_call_two (s : Slice Block) (o1 o2 i : Std.Usize) (N : ℕ)
    (hi : i.val < N) (h1 : o1.val + N ≤ s.val.length) (h2 : o2.val + N ≤ s.val.length) :
    (do
      let i1 ← i + o1
      let b ← Slice.index_usize s i1
      let i2 ← i + o2
      let b1 ← Slice.index_usize s i2
      let b2 ← _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor b b1
      Result.ok (b2, s)) =
    .ok (s.val[o1.val + i.val]'(by omega) ^^^ s.val[o2.val + i.val]'(by omega), s) := by
  have hs := s.property
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok i o1 (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok i o2 (by omega)
  simp only [hi1, slice_index_usize_eq s i1 (by omega), hi2,
    slice_index_usize_eq s i2 (by omega),
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, bind_tc_ok,
    hi1v, hi2v, Nat.add_comm i.val o1.val, Nat.add_comm i.val o2.val]

/-! ### Karatsuba routines: `kmul_2`, `kmul_3`, `kmul_4`, `kmul_8`, `kmul_9_add`, `kmul_16_add` -/

/-- `kmul_2` computes the exact product of two length-2 block polynomials over `(ZMod 2)[X]`. -/
theorem kmul_2_spec (a b : Slice _root_.voleith.block.Block)
    (ha : a.val.length = 2) (hb : b.val.length = 2) :
    ∃ out, voleith.qs.kmul_2 a b = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_2
  have ha0 : (0#usize).val < a.val.length := by simp [ha]
  have ha1 : (1#usize).val < a.val.length := by simp [ha]
  have hb0 : (0#usize).val < b.val.length := by simp [hb]
  have hb1 : (1#usize).val < b.val.length := by simp [hb]
  obtain ⟨p0, hp0, hp0v⟩ := wide_mul_spec a.val[0] b.val[0]
  obtain ⟨p1, hp1, hp1v⟩ := wide_mul_spec a.val[1] b.val[1]
  obtain ⟨pm, hpm, hpmv⟩ := wide_mul_spec (a.val[0] ^^^ a.val[1]) (b.val[0] ^^^ b.val[1])
  obtain ⟨w, hw, hwv⟩ := wide_xor_spec pm p0
  obtain ⟨w1, hw1, hw1v⟩ := wide_xor_spec w p1
  simp only [slice_index_usize_eq a 0#usize ha0, slice_index_usize_eq b 0#usize hb0,
    slice_index_usize_eq a 1#usize ha1, slice_index_usize_eq b 1#usize hb1,
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor,
    usize_ofNat_val, hp0, hp1, hpm, hw, hw1, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [wideArrayToPoly, sliceToPoly, Aeneas.Std.Array.make_val]
  conv_rhs => rw [list_eq_two a.val ha, list_eq_two b.val hb]
  simp only [listToPoly, zero_mul, add_zero, hw1v, hwv, hpmv, hp0v, hp1v, blockToPoly_xor,
    map_add, map_mul]
  have h := karatsuba2_id f2poly_poly_two_eq_zero
    (Polynomial.C (blockToPoly a.val[0])) (Polynomial.C (blockToPoly a.val[1]))
    (Polynomial.C (blockToPoly b.val[0])) (Polynomial.C (blockToPoly b.val[1])) X
  calc
    _ = Polynomial.C (blockToPoly a.val[0]) * Polynomial.C (blockToPoly b.val[0]) +
          ((Polynomial.C (blockToPoly a.val[0]) + Polynomial.C (blockToPoly a.val[1])) *
            (Polynomial.C (blockToPoly b.val[0]) + Polynomial.C (blockToPoly b.val[1])) +
            Polynomial.C (blockToPoly a.val[0]) * Polynomial.C (blockToPoly b.val[0]) +
            Polynomial.C (blockToPoly a.val[1]) * Polynomial.C (blockToPoly b.val[1])) * X +
          Polynomial.C (blockToPoly a.val[1]) * Polynomial.C (blockToPoly b.val[1]) *
            (X * X) := by ring
    _ = _ := h

/-- `kmul_3` computes the exact product of two length-3 block polynomials over `(ZMod 2)[X]`. -/
theorem kmul_3_spec (a b : Slice _root_.voleith.block.Block)
    (ha : a.val.length = 3) (hb : b.val.length = 3) :
    ∃ out, voleith.qs.kmul_3 a b = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_3
  obtain ⟨p0, hp0, hp0v⟩ := wide_mul_spec (a.val[0]'(by omega)) (b.val[0]'(by omega))
  obtain ⟨p1, hp1, hp1v⟩ := wide_mul_spec (a.val[1]'(by omega)) (b.val[1]'(by omega))
  obtain ⟨p2, hp2, hp2v⟩ := wide_mul_spec (a.val[2]'(by omega)) (b.val[2]'(by omega))
  obtain ⟨p01, hp01, hp01v⟩ := wide_mul_spec (a.val[0] ^^^ a.val[1]) (b.val[0] ^^^ b.val[1])
  obtain ⟨p02, hp02, hp02v⟩ := wide_mul_spec (a.val[0] ^^^ a.val[2]) (b.val[0] ^^^ b.val[2])
  obtain ⟨p12, hp12, hp12v⟩ := wide_mul_spec (a.val[1] ^^^ a.val[2]) (b.val[1] ^^^ b.val[2])
  obtain ⟨w, hw, hwv⟩ := wide_xor_spec p01 p0
  obtain ⟨w1, hw1, hw1v⟩ := wide_xor_spec w p1
  obtain ⟨w2, hw2, hw2v⟩ := wide_xor_spec p02 p0
  obtain ⟨w3, hw3, hw3v⟩ := wide_xor_spec w2 p1
  obtain ⟨w4, hw4, hw4v⟩ := wide_xor_spec w3 p2
  obtain ⟨w5, hw5, hw5v⟩ := wide_xor_spec p12 p1
  obtain ⟨w6, hw6, hw6v⟩ := wide_xor_spec w5 p2
  simp only [slice_index_usize_eq a 0#usize (by simp [ha]),
    slice_index_usize_eq b 0#usize (by simp [hb]),
    slice_index_usize_eq a 1#usize (by simp [ha]),
    slice_index_usize_eq b 1#usize (by simp [hb]),
    slice_index_usize_eq a 2#usize (by simp [ha]),
    slice_index_usize_eq b 2#usize (by simp [hb]),
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor,
    usize_ofNat_val, hp0, hp1, hp2, hp01, hp02, hp12,
    hw, hw1, hw2, hw3, hw4, hw5, hw6, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [wideArrayToPoly, sliceToPoly, Aeneas.Std.Array.make_val]
  conv_rhs => rw [list_eq_three a.val ha, list_eq_three b.val hb]
  simp only [listToPoly, zero_mul, add_zero, hw1v, hwv, hw4v, hw3v, hw2v, hw6v, hw5v,
    hp0v, hp1v, hp2v, hp01v, hp02v, hp12v, blockToPoly_xor, map_add, map_mul]
  set A0 : Polynomial F2Poly := Polynomial.C (blockToPoly a.val[0])
  set A1 : Polynomial F2Poly := Polynomial.C (blockToPoly a.val[1])
  set A2 : Polynomial F2Poly := Polynomial.C (blockToPoly a.val[2])
  set B0 : Polynomial F2Poly := Polynomial.C (blockToPoly b.val[0])
  set B1 : Polynomial F2Poly := Polynomial.C (blockToPoly b.val[1])
  set B2 : Polynomial F2Poly := Polynomial.C (blockToPoly b.val[2])
  calc
    _ = A0 * B0 + ((A0 + A1) * (B0 + B1) + A0 * B0 + A1 * B1) * X +
          ((A0 + A2) * (B0 + B2) + A0 * B0 + A1 * B1 + A2 * B2) * X ^ 2 +
          ((A1 + A2) * (B1 + B2) + A1 * B1 + A2 * B2) * X ^ 3 +
          A2 * B2 * X ^ 4 := by ring
    _ = (A0 + A1 * X + A2 * X ^ 2) * (B0 + B1 * X + B2 * X ^ 2) :=
          karatsuba3_id f2poly_poly_two_eq_zero A0 A1 A2 B0 B1 B2 X
    _ = _ := by ring

private def k2ArrayBody {L N : Std.Usize} (m m2 : Std.Usize)
    (z0 z2 zm : Aeneas.Std.Array Wide L)
    (iter1 : core.ops.range.Range Std.Usize) (out1 : Aeneas.Std.Array Wide N) :
    Result (ControlFlow (core.ops.range.Range Std.Usize × Aeneas.Std.Array Wide N)
      (Aeneas.Std.Array Wide N)) := do
  let (o, iter2) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize iter1
  match o with
  | none => Result.ok (ControlFlow.done out1)
  | some i =>
    let w ← Aeneas.Std.Array.index_usize out1 i
    let w1 ← Aeneas.Std.Array.index_usize z0 i
    let w2 ← voleith.gf128.Wide.xor w w1
    let outa ← Aeneas.Std.Array.update out1 i w2
    let i1 ← i + m
    let w3 ← Aeneas.Std.Array.index_usize outa i1
    let w4 ← Aeneas.Std.Array.index_usize zm i
    let w5 ← voleith.gf128.Wide.xor w3 w4
    let w6 ← voleith.gf128.Wide.xor w5 w1
    let w7 ← Aeneas.Std.Array.index_usize z2 i
    let w8 ← voleith.gf128.Wide.xor w6 w7
    let outb ← Aeneas.Std.Array.update outa i1 w8
    let i2 ← i + m2
    let w9 ← Aeneas.Std.Array.index_usize outb i2
    let w10 ← voleith.gf128.Wide.xor w9 w7
    let outc ← Aeneas.Std.Array.update outb i2 w10
    Result.ok (ControlFlow.cont (iter2, outc))

/-- Shared loop spec for the 2-way Karatsuba accumulation loop on `Array Wide N`
(used by both `kmul_4` and `kmul_8`). -/
private lemma k2_array_loop_spec {L N : Std.Usize} (m m2 : Std.Usize)
    (hm2 : m2.val = m.val + m.val) (hbound : ∀ i < L.val, i + m2.val < N.val)
    (z0 z2 zm : Aeneas.Std.Array Wide L) (out0 : Aeneas.Std.Array Wide N) :
    ∃ out',
      loop (fun (iter1, out1) => k2ArrayBody m m2 z0 z2 zm iter1 out1)
        ({ start := 0#usize, «end» := L }, out0) = .ok out' ∧
      wideArrayToPoly out' =
        wideArrayToPoly out0 + wideArrayToPoly z0 +
          (wideArrayToPoly zm + wideArrayToPoly z0 + wideArrayToPoly z2) * X ^ m.val +
          wideArrayToPoly z2 * X ^ m2.val := by
  let inv : ℕ → Aeneas.Std.Array Wide N → Prop := fun s out =>
    listToPoly wideToPoly out.val =
      listToPoly wideToPoly out0.val +
        listToPoly wideToPoly (z0.val.take s) +
        (listToPoly wideToPoly (zm.val.take s) + listToPoly wideToPoly (z0.val.take s) +
          listToPoly wideToPoly (z2.val.take s)) * X ^ m.val +
        listToPoly wideToPoly (z2.val.take s) * X ^ m2.val
  have hres := range_loop_spec (k2ArrayBody m m2 z0 z2 zm) L inv
    (fun it st hend hstart _ => by
      unfold k2ArrayBody
      simp only [range_next_none_ok it (by rw [hend, hstart]), bind_ok, uncurry_apply_pair])
    (fun it st hend hlt hinv => by
      unfold k2ArrayBody
      have hiL : it.start.val < L.val := hlt
      have hiN : it.start.val + m2.val < N.val := hbound _ hiL
      have hNmax : N.val ≤ Usize.max := by scalar_tac
      obtain ⟨it', hnext, hst', hend'⟩ := range_next_some_ok it (by rw [hend]; exact hlt)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok it.start m (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok it.start m2 (by omega)
      have hz0l : it.start.val < z0.val.length := by rw [z0.property]; exact hiL
      have hzml : it.start.val < zm.val.length := by rw [zm.property]; exact hiL
      have hz2l : it.start.val < z2.val.length := by rw [z2.property]; exact hiL
      have h0 : it.start.val < st.val.length := by rw [st.property]; omega
      obtain ⟨w2, hw2, hw2v⟩ := wide_xor_spec st.val[it.start.val] z0.val[it.start.val]
      set outa := st.set it.start w2 with houta_def
      have h1 : i1.val < outa.val.length := by rw [outa.property]; omega
      obtain ⟨w5, hw5, hw5v⟩ := wide_xor_spec outa.val[i1.val] zm.val[it.start.val]
      obtain ⟨w6, hw6, hw6v⟩ := wide_xor_spec w5 z0.val[it.start.val]
      obtain ⟨w8, hw8, hw8v⟩ := wide_xor_spec w6 z2.val[it.start.val]
      set outb := outa.set i1 w8 with houtb_def
      have h2 : i2.val < outb.val.length := by rw [outb.property]; omega
      obtain ⟨w10, hw10, hw10v⟩ := wide_xor_spec outb.val[i2.val] z2.val[it.start.val]
      refine ⟨it', outb.set i2 w10, ?_, hend'.trans hend, hst', ?_⟩
      · simp only [hnext, bind_ok, uncurry_apply_pair,
          array_index_usize_eq st it.start h0, array_index_usize_eq z0 it.start hz0l,
          hw2, array_update_eq st it.start w2 h0, ← houta_def, hi1,
          array_index_usize_eq outa i1 h1, array_index_usize_eq zm it.start hzml,
          hw5, hw6, array_index_usize_eq z2 it.start hz2l, hw8,
          array_update_eq outa i1 w8 h1, ← houtb_def, hi2,
          array_index_usize_eq outb i2 h2, hw10,
          array_update_eq outb i2 w10 h2]
      · dsimp only [inv] at hinv ⊢
        rw [Aeneas.Std.Array.set_val_eq,
          listToPoly_set_add wideToPoly outb.val i2.val h2 w10 _ hw10v]
        simp only [outb, Aeneas.Std.Array.set_val_eq]
        rw [listToPoly_set_add wideToPoly outa.val i1.val h1 w8
          (wideToPoly zm.val[it.start.val] + wideToPoly z0.val[it.start.val] +
            wideToPoly z2.val[it.start.val]) (by rw [hw8v, hw6v, hw5v]; ring)]
        simp only [outa, Aeneas.Std.Array.set_val_eq]
        rw [listToPoly_set_add wideToPoly st.val it.start.val h0 w2 _ hw2v,
          hinv, hi1v, hi2v, monomial_shift, monomial_shift,
          listToPoly_take_succ wideToPoly z0.val it.start.val hz0l,
          listToPoly_take_succ wideToPoly zm.val it.start.val hzml,
          listToPoly_take_succ wideToPoly z2.val it.start.val hz2l,
          map_add, map_add]
        ring)
    { start := 0#usize, «end» := L } out0 rfl (by simp)
    (by simp [inv, listToPoly])
  obtain ⟨out', hout', hinv'⟩ := hres
  refine ⟨out', hout', ?_⟩
  dsimp only [inv] at hinv'
  have ht : ∀ q : Aeneas.Std.Array Wide L, q.val.take L.val = q.val := fun q =>
    List.take_of_length_le (by rw [q.property])
  simp only [wideArrayToPoly, hinv', ht]

/-- `kmul_4` computes the exact product of two length-4 block polynomials over `(ZMod 2)[X]`. -/
theorem kmul_4_spec (a b : Slice _root_.voleith.block.Block)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    ∃ out, voleith.qs.kmul_4 a b = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_4
  obtain ⟨sa0, hsa0, hsa0v⟩ := slice_index_rangeTo_ok a 2#usize (by simp [ha])
  obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_rangeTo_ok b 2#usize (by simp [hb])
  obtain ⟨z0, hz0, hz0v⟩ := kmul_2_spec sa0 sb0
    (by rw [hsa0v, List.slice_length]; simp [ha])
    (by rw [hsb0v, List.slice_length]; simp [hb])
  obtain ⟨sa1, hsa1, hsa1v⟩ := slice_index_range_ok a 2#usize 4#usize (by simp) (by simp [ha])
  obtain ⟨sb1, hsb1, hsb1v⟩ := slice_index_range_ok b 2#usize 4#usize (by simp) (by simp [hb])
  obtain ⟨z2, hz2, hz2v⟩ := kmul_2_spec sa1 sb1
    (by rw [hsa1v, List.slice_length]; simp [ha])
    (by rw [hsb1v, List.slice_length]; simp [hb])
  set ma := Aeneas.Std.Array.make 2#usize
    [a.val[0]'(by omega) ^^^ a.val[2]'(by omega), a.val[1]'(by omega) ^^^ a.val[3]'(by omega)]
  set mb := Aeneas.Std.Array.make 2#usize
    [b.val[0]'(by omega) ^^^ b.val[2]'(by omega), b.val[1]'(by omega) ^^^ b.val[3]'(by omega)]
  obtain ⟨zm, hzm, hzmv⟩ := kmul_2_spec ma.to_slice mb.to_slice (by simp [ma]) (by simp [mb])
  obtain ⟨wz, hwz, hwzv⟩ := wide_zero_spec
  simp only [hsa0, hsb0, hz0, hsa1, hsb1, hz2,
    slice_index_usize_eq a 0#usize (by simp [ha]), slice_index_usize_eq a 2#usize (by simp [ha]),
    slice_index_usize_eq a 1#usize (by simp [ha]), slice_index_usize_eq a 3#usize (by simp [ha]),
    slice_index_usize_eq b 0#usize (by simp [hb]), slice_index_usize_eq b 2#usize (by simp [hb]),
    slice_index_usize_eq b 1#usize (by simp [hb]), slice_index_usize_eq b 3#usize (by simp [hb]),
    _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor,
    usize_ofNat_val, lift, hwz, bind_ok]
  dsimp only [ma, mb] at hzm
  simp only [hzm, bind_ok]
  obtain ⟨out, hout, houtv⟩ := k2_array_loop_spec (L := 3#usize) (N := 7#usize) 2#usize 4#usize
    (by simp) (fun i hi => by simp only [usize_ofNat_val] at hi ⊢; omega)
    z0 z2 zm (Aeneas.Std.Array.repeat 7#usize wz)
  refine ⟨out, hout, ?_⟩
  have hma : sliceToPoly ma.to_slice = sliceToPoly sa0 + sliceToPoly sa1 := by
    simp only [sliceToPoly, Aeneas.Std.Array.val_to_slice, hsa0v, hsa1v, usize_ofNat_val]
    exact listToPoly_slice_xor a.val ma.val 0 2 2 (by simp [ma]) (by omega) (by omega)
      (fun k hk => by
        match k, hk with
        | 0, _ => simp [ma]
        | 1, _ => simp [ma])
  have hmb : sliceToPoly mb.to_slice = sliceToPoly sb0 + sliceToPoly sb1 := by
    simp only [sliceToPoly, Aeneas.Std.Array.val_to_slice, hsb0v, hsb1v, usize_ofNat_val]
    exact listToPoly_slice_xor b.val mb.val 0 2 2 (by simp [mb]) (by omega) (by omega)
      (fun k hk => by
        match k, hk with
        | 0, _ => simp [mb]
        | 1, _ => simp [mb])
  have hzero : wideArrayToPoly (Aeneas.Std.Array.repeat 7#usize wz) = 0 := by
    rw [wideArrayToPoly, Aeneas.Std.Array.repeat_val,
      listToPoly_replicate_zero wideToPoly wz hwzv]
  rw [houtv, hzero, zero_add, hz0v, hz2v, hzmv, hma, hmb]
  simp only [usize_ofNat_val, sliceToPoly, hsa0v, hsa1v, hsb0v, hsb1v]
  rw [listToPoly_split2 blockToPoly a.val 2 ha, listToPoly_split2 blockToPoly b.val 2 hb]
  have hpow : (X : Polynomial F2Poly) ^ 4 = X ^ 2 * X ^ 2 := by ring
  rw [hpow]
  exact karatsuba2_id f2poly_poly_two_eq_zero _ _ _ _ (X ^ 2)

/-- `kmul_8` computes the exact product of two length-8 block polynomials over `(ZMod 2)[X]`. -/
theorem kmul_8_spec (a b : Slice _root_.voleith.block.Block)
    (ha : a.val.length = 8) (hb : b.val.length = 8) :
    ∃ out, voleith.qs.kmul_8 a b = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_8
  obtain ⟨sa0, hsa0, hsa0v⟩ := slice_index_rangeTo_ok a 4#usize (by simp [ha])
  obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_rangeTo_ok b 4#usize (by simp [hb])
  obtain ⟨z0, hz0, hz0v⟩ := kmul_4_spec sa0 sb0
    (by rw [hsa0v, List.slice_length]; simp [ha])
    (by rw [hsb0v, List.slice_length]; simp [hb])
  obtain ⟨sa1, hsa1, hsa1v⟩ := slice_index_range_ok a 4#usize 8#usize (by simp) (by simp [ha])
  obtain ⟨sb1, hsb1, hsb1v⟩ := slice_index_range_ok b 4#usize 8#usize (by simp) (by simp [hb])
  obtain ⟨z2, hz2, hz2v⟩ := kmul_4_spec sa1 sb1
    (by rw [hsa1v, List.slice_length]; simp [ha])
    (by rw [hsb1v, List.slice_length]; simp [hb])
  obtain ⟨sa, hsa, hsav⟩ := from_fn_xor_ok 4#usize
    voleith.qs.kmul_8.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock a 0 4
    (by simp [ha]) (by simp [ha])
    (fun i hi => xor_call_zero a 4#usize i 4 (by simpa using hi) (by simp [ha]))
  obtain ⟨sb, hsb, hsbv⟩ := from_fn_xor_ok 4#usize
    voleith.qs.kmul_8.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBlock b 0 4
    (by simp [hb]) (by simp [hb])
    (fun i hi => xor_call_zero b 4#usize i 4 (by simpa using hi) (by simp [hb]))
  obtain ⟨zm, hzm, hzmv⟩ := kmul_4_spec sa.to_slice sb.to_slice (by simp) (by simp)
  obtain ⟨wz, hwz, hwzv⟩ := wide_zero_spec
  simp only [hsa0, hsb0, hz0, hsa1, hsb1, hz2, hsa, hsb, lift, hzm, hwz, bind_ok]
  obtain ⟨out, hout, houtv⟩ := k2_array_loop_spec (L := 7#usize) (N := 15#usize) 4#usize 8#usize
    (by simp) (fun i hi => by simp only [usize_ofNat_val] at hi ⊢; omega)
    z0 z2 zm (Aeneas.Std.Array.repeat 15#usize wz)
  refine ⟨out, hout, ?_⟩
  have hzero : wideArrayToPoly (Aeneas.Std.Array.repeat 15#usize wz) = 0 := by
    rw [wideArrayToPoly, Aeneas.Std.Array.repeat_val,
      listToPoly_replicate_zero wideToPoly wz hwzv]
  rw [houtv, hzero, zero_add, hz0v, hz2v, hzmv]
  simp only [sliceToPoly, Aeneas.Std.Array.val_to_slice, hsav, hsbv, hsa0v, hsa1v, hsb0v, hsb1v,
    usize_ofNat_val, Nat.zero_add]
  rw [listToPoly_split2 blockToPoly a.val 4 ha, listToPoly_split2 blockToPoly b.val 4 hb]
  have hpow : (X : Polynomial F2Poly) ^ 8 = X ^ 4 * X ^ 4 := by ring
  rw [hpow]
  exact karatsuba2_id f2poly_poly_two_eq_zero _ _ _ _ (X ^ 4)

private lemma kmul_9_add_loop_spec
    (out0 : Slice Wide) (hout0 : 17 ≤ out0.val.length)
    (p0 p1 p2 p01 p02 p12 : Aeneas.Std.Array Wide 5#usize) :
    ∃ out',
      voleith.qs.kmul_9_add_loop { start := 0#usize, «end» := 5#usize }
        out0 p0 p1 p2 p01 p02 p12 = .ok out' ∧
      out'.val.length = out0.val.length ∧
      wideSliceToPoly out' =
        wideSliceToPoly out0 + wideArrayToPoly p0 +
          (wideArrayToPoly p01 + wideArrayToPoly p0 + wideArrayToPoly p1) * X ^ 3 +
          (wideArrayToPoly p02 + wideArrayToPoly p0 + wideArrayToPoly p1 +
            wideArrayToPoly p2) * X ^ 6 +
          (wideArrayToPoly p12 + wideArrayToPoly p1 + wideArrayToPoly p2) * X ^ 9 +
          wideArrayToPoly p2 * X ^ 12 := by
  unfold voleith.qs.kmul_9_add_loop
  let inv : ℕ → Slice Wide → Prop := fun s out =>
    out.val.length = out0.val.length ∧
    listToPoly wideToPoly out.val =
      listToPoly wideToPoly out0.val +
        listToPoly wideToPoly (p0.val.take s) +
        (listToPoly wideToPoly (p01.val.take s) + listToPoly wideToPoly (p0.val.take s) +
          listToPoly wideToPoly (p1.val.take s)) * X ^ 3 +
        (listToPoly wideToPoly (p02.val.take s) + listToPoly wideToPoly (p0.val.take s) +
          listToPoly wideToPoly (p1.val.take s) + listToPoly wideToPoly (p2.val.take s)) * X ^ 6 +
        (listToPoly wideToPoly (p12.val.take s) + listToPoly wideToPoly (p1.val.take s) +
          listToPoly wideToPoly (p2.val.take s)) * X ^ 9 +
        listToPoly wideToPoly (p2.val.take s) * X ^ 12
  have hres := range_loop_spec
    (voleith.qs.kmul_9_add_loop.body p0 p1 p2 p01 p02 p12) 5#usize inv
    (fun it st hend hstart hinv => by
      unfold voleith.qs.kmul_9_add_loop.body
      simp only [range_next_none_ok it (by rw [hend, hstart]), bind_ok, uncurry_apply_pair])
    (fun it st hend hlt ⟨hlen, hpoly⟩ => by
      unfold voleith.qs.kmul_9_add_loop.body
      have hi5 : it.start.val < 5 := by simpa using hlt
      have hmax : out0.val.length ≤ Usize.max := out0.property
      obtain ⟨it', hnext, hst', hend'⟩ := range_next_some_ok it (by rw [hend]; exact hlt)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok it.start 3#usize (by rw [usize_ofNat_val]; omega)
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok it.start 6#usize (by rw [usize_ofNat_val]; omega)
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok it.start 9#usize (by rw [usize_ofNat_val]; omega)
      obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok it.start 12#usize (by rw [usize_ofNat_val]; omega)
      have hp0l : it.start.val < p0.val.length := by simp [hi5]
      have hp1l : it.start.val < p1.val.length := by simp [hi5]
      have hp2l : it.start.val < p2.val.length := by simp [hi5]
      have hp01l : it.start.val < p01.val.length := by simp [hi5]
      have hp02l : it.start.val < p02.val.length := by simp [hi5]
      have hp12l : it.start.val < p12.val.length := by simp [hi5]
      have h0 : it.start.val < st.val.length := by omega
      obtain ⟨w2, hw2, hw2v⟩ := wide_xor_spec st.val[it.start.val] p0.val[it.start.val]
      set s1 := st.set it.start w2 with hs1_def
      have h1 : i1.val < s1.val.length := by
        simp only [s1, Slice.set_val_eq, List.length_set, hlen, hi1v, usize_ofNat_val]; omega
      obtain ⟨w5, hw5, hw5v⟩ := wide_xor_spec s1.val[i1.val] p01.val[it.start.val]
      obtain ⟨w6, hw6, hw6v⟩ := wide_xor_spec w5 p0.val[it.start.val]
      obtain ⟨w8, hw8, hw8v⟩ := wide_xor_spec w6 p1.val[it.start.val]
      set s2 := s1.set i1 w8 with hs2_def
      have h2 : i2.val < s2.val.length := by
        simp only [s2, s1, Slice.set_val_eq, List.length_set, hlen, hi2v, usize_ofNat_val]; omega
      obtain ⟨w11, hw11, hw11v⟩ := wide_xor_spec s2.val[i2.val] p02.val[it.start.val]
      obtain ⟨w12, hw12, hw12v⟩ := wide_xor_spec w11 p0.val[it.start.val]
      obtain ⟨w13, hw13, hw13v⟩ := wide_xor_spec w12 p1.val[it.start.val]
      obtain ⟨w15, hw15, hw15v⟩ := wide_xor_spec w13 p2.val[it.start.val]
      set s3 := s2.set i2 w15 with hs3_def
      have h3 : i3.val < s3.val.length := by
        simp only [s3, s2, s1, Slice.set_val_eq, List.length_set, hlen, hi3v, usize_ofNat_val]
        omega
      obtain ⟨w18, hw18, hw18v⟩ := wide_xor_spec s3.val[i3.val] p12.val[it.start.val]
      obtain ⟨w19, hw19, hw19v⟩ := wide_xor_spec w18 p1.val[it.start.val]
      obtain ⟨w20, hw20, hw20v⟩ := wide_xor_spec w19 p2.val[it.start.val]
      set s4 := s3.set i3 w20 with hs4_def
      have h4 : i4.val < s4.val.length := by
        simp only [s4, s3, s2, s1, Slice.set_val_eq, List.length_set, hlen, hi4v, usize_ofNat_val]
        omega
      obtain ⟨w22, hw22, hw22v⟩ := wide_xor_spec s4.val[i4.val] p2.val[it.start.val]
      refine ⟨it', s4.set i4 w22, ?_, hend'.trans hend, hst', ?_, ?_⟩
      · simp only [hnext, bind_ok, uncurry_apply_pair,
          slice_index_usize_eq st it.start h0, array_index_usize_eq p0 it.start hp0l,
          hw2, slice_update_eq st it.start w2 h0, ← hs1_def, hi1,
          slice_index_usize_eq s1 i1 h1, array_index_usize_eq p01 it.start hp01l,
          hw5, hw6, array_index_usize_eq p1 it.start hp1l, hw8,
          slice_update_eq s1 i1 w8 h1, ← hs2_def, hi2,
          slice_index_usize_eq s2 i2 h2, array_index_usize_eq p02 it.start hp02l,
          hw11, hw12, hw13, array_index_usize_eq p2 it.start hp2l, hw15,
          slice_update_eq s2 i2 w15 h2, ← hs3_def, hi3,
          slice_index_usize_eq s3 i3 h3, array_index_usize_eq p12 it.start hp12l,
          hw18, hw19, hw20, slice_update_eq s3 i3 w20 h3, ← hs4_def, hi4,
          slice_index_usize_eq s4 i4 h4, hw22, slice_update_eq s4 i4 w22 h4]
      · simp [s4, s3, s2, s1, hlen]
      · rw [Slice.set_val_eq, listToPoly_set_add wideToPoly s4.val i4.val h4 w22 _ hw22v]
        simp only [s4, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly s3.val i3.val h3 w20
          (wideToPoly p12.val[it.start.val] + wideToPoly p1.val[it.start.val] +
            wideToPoly p2.val[it.start.val]) (by rw [hw20v, hw19v, hw18v]; ring)]
        simp only [s3, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly s2.val i2.val h2 w15
          (wideToPoly p02.val[it.start.val] + wideToPoly p0.val[it.start.val] +
            wideToPoly p1.val[it.start.val] + wideToPoly p2.val[it.start.val])
          (by rw [hw15v, hw13v, hw12v, hw11v]; ring)]
        simp only [s2, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly s1.val i1.val h1 w8
          (wideToPoly p01.val[it.start.val] + wideToPoly p0.val[it.start.val] +
            wideToPoly p1.val[it.start.val]) (by rw [hw8v, hw6v, hw5v]; ring)]
        simp only [s1, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly st.val it.start.val h0 w2 _ hw2v,
          hpoly, hi1v, hi2v, hi3v, hi4v]
        simp only [usize_ofNat_val, monomial_shift,
          listToPoly_take_succ wideToPoly p0.val it.start.val hp0l,
          listToPoly_take_succ wideToPoly p1.val it.start.val hp1l,
          listToPoly_take_succ wideToPoly p2.val it.start.val hp2l,
          listToPoly_take_succ wideToPoly p01.val it.start.val hp01l,
          listToPoly_take_succ wideToPoly p02.val it.start.val hp02l,
          listToPoly_take_succ wideToPoly p12.val it.start.val hp12l, map_add]
        ring)
    { start := 0#usize, «end» := 5#usize } out0 rfl (by simp)
    ⟨rfl, by simp [listToPoly]⟩
  obtain ⟨out', hout', hlen', hpoly'⟩ := hres
  refine ⟨out', hout', hlen', ?_⟩
  simp only [wideSliceToPoly, wideArrayToPoly, hpoly', usize_ofNat_val]
  have ht : ∀ q : Aeneas.Std.Array Wide 5#usize, q.val.take 5 = q.val := fun q =>
    List.take_of_length_le (by simp)
  simp only [ht]

/-- `kmul_9_add` adds the exact product of two length-9 block polynomials into `out`
(for any `out` of length at least `17`). -/
theorem kmul_9_add_spec (a b : Slice _root_.voleith.block.Block)
    (out : Slice voleith.gf128.Wide)
    (ha : a.val.length = 9) (hb : b.val.length = 9) (hout : 17 ≤ out.val.length) :
    ∃ out', voleith.qs.kmul_9_add a b out = .ok out' ∧
      out'.val.length = out.val.length ∧
      wideSliceToPoly out' = wideSliceToPoly out + sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_9_add
  obtain ⟨sa0, hsa0, hsa0v⟩ := slice_index_range_ok a 0#usize 3#usize (by simp) (by simp [ha])
  obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_range_ok b 0#usize 3#usize (by simp) (by simp [hb])
  obtain ⟨p0, hp0, hp0v⟩ := kmul_3_spec sa0 sb0
    (by rw [hsa0v, List.slice_length]; simp [ha]) (by rw [hsb0v, List.slice_length]; simp [hb])
  obtain ⟨sa1, hsa1, hsa1v⟩ := slice_index_range_ok a 3#usize 6#usize (by simp) (by simp [ha])
  obtain ⟨sb1, hsb1, hsb1v⟩ := slice_index_range_ok b 3#usize 6#usize (by simp) (by simp [hb])
  obtain ⟨p1, hp1, hp1v⟩ := kmul_3_spec sa1 sb1
    (by rw [hsa1v, List.slice_length]; simp [ha]) (by rw [hsb1v, List.slice_length]; simp [hb])
  obtain ⟨sa2, hsa2, hsa2v⟩ := slice_index_range_ok a 6#usize 9#usize (by simp) (by simp [ha])
  obtain ⟨sb2, hsb2, hsb2v⟩ := slice_index_range_ok b 6#usize 9#usize (by simp) (by simp [hb])
  obtain ⟨p2, hp2, hp2v⟩ := kmul_3_spec sa2 sb2
    (by rw [hsa2v, List.slice_length]; simp [ha]) (by rw [hsb2v, List.slice_length]; simp [hb])
  obtain ⟨a01, ha01, ha01v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock a 0 3
    (by simp [ha]) (by simp [ha])
    (fun i hi => xor_call_zero a 3#usize i 3 (by simpa using hi) (by simp [ha]))
  obtain ⟨b01, hb01, hb01v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBlock b 0 3
    (by simp [hb]) (by simp [hb])
    (fun i hi => xor_call_zero b 3#usize i 3 (by simpa using hi) (by simp [hb]))
  obtain ⟨a02, ha02, ha02v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeBlock a 0 6
    (by simp [ha]) (by simp [ha])
    (fun i hi => xor_call_zero a 6#usize i 3 (by simpa using hi) (by simp [ha]))
  obtain ⟨b02, hb02, hb02v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeBlock b 0 6
    (by simp [hb]) (by simp [hb])
    (fun i hi => xor_call_zero b 6#usize i 3 (by simpa using hi) (by simp [hb]))
  obtain ⟨a12, ha12, ha12v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeBlock a 3 6
    (by simp [ha]) (by simp [ha])
    (fun i hi => xor_call_two a 3#usize 6#usize i 3 (by simpa using hi) (by simp [ha])
      (by simp [ha]))
  obtain ⟨b12, hb12, hb12v⟩ := from_fn_xor_ok 3#usize
    voleith.qs.kmul_9_add.closure_5.Insts.CoreOpsFunctionFnMutTupleUsizeBlock b 3 6
    (by simp [hb]) (by simp [hb])
    (fun i hi => xor_call_two b 3#usize 6#usize i 3 (by simpa using hi) (by simp [hb])
      (by simp [hb]))
  obtain ⟨p01, hp01, hp01v⟩ := kmul_3_spec a01.to_slice b01.to_slice (by simp) (by simp)
  obtain ⟨p02, hp02, hp02v⟩ := kmul_3_spec a02.to_slice b02.to_slice (by simp) (by simp)
  obtain ⟨p12, hp12, hp12v⟩ := kmul_3_spec a12.to_slice b12.to_slice (by simp) (by simp)
  simp only [hsa0, hsb0, hp0, hsa1, hsb1, hp1, hsa2, hsb2, hp2,
    ha01, hb01, ha02, hb02, ha12, hb12, lift, hp01, hp02, hp12, bind_ok]
  obtain ⟨out', hout', hlen', hpoly'⟩ := kmul_9_add_loop_spec out hout p0 p1 p2 p01 p02 p12
  refine ⟨out', hout', hlen', ?_⟩
  rw [hpoly', hp0v, hp1v, hp2v, hp01v, hp02v, hp12v]
  simp only [sliceToPoly, Aeneas.Std.Array.val_to_slice, hsa0v, hsa1v, hsa2v, hsb0v, hsb1v, hsb2v,
    ha01v, hb01v, ha02v, hb02v, ha12v, hb12v, usize_ofNat_val, Nat.zero_add]
  rw [listToPoly_split3 blockToPoly a.val ha, listToPoly_split3 blockToPoly b.val hb]
  have hk := karatsuba3_id f2poly_poly_two_eq_zero
    (listToPoly blockToPoly (a.val.slice 0 3))
    (listToPoly blockToPoly (a.val.slice 3 6))
    (listToPoly blockToPoly (a.val.slice 6 9))
    (listToPoly blockToPoly (b.val.slice 0 3))
    (listToPoly blockToPoly (b.val.slice 3 6))
    (listToPoly blockToPoly (b.val.slice 6 9))
    ((X : Polynomial F2Poly) ^ 3)
  simp only [← pow_mul] at hk
  rw [← hk]; ring

private lemma kmul_16_add_loop_spec (out0 : Slice Wide) (hout0 : 31 ≤ out0.val.length)
    (z0 z2 zm : Aeneas.Std.Array Wide 15#usize) :
    ∃ out',
      voleith.qs.kmul_16_add_loop { start := 0#usize, «end» := 15#usize } out0 z0 z2 zm = .ok out' ∧
      out'.val.length = out0.val.length ∧
      wideSliceToPoly out' =
        wideSliceToPoly out0 + wideArrayToPoly z0 +
          (wideArrayToPoly zm + wideArrayToPoly z0 + wideArrayToPoly z2) * X ^ 8 +
          wideArrayToPoly z2 * X ^ 16 := by
  unfold voleith.qs.kmul_16_add_loop
  let inv : ℕ → Slice Wide → Prop := fun s out =>
    out.val.length = out0.val.length ∧
    listToPoly wideToPoly out.val =
      listToPoly wideToPoly out0.val + listToPoly wideToPoly (z0.val.take s) +
        (listToPoly wideToPoly (zm.val.take s) + listToPoly wideToPoly (z0.val.take s) +
          listToPoly wideToPoly (z2.val.take s)) * X ^ 8 +
        listToPoly wideToPoly (z2.val.take s) * X ^ 16
  have hres := range_loop_spec (voleith.qs.kmul_16_add_loop.body z0 z2 zm) 15#usize inv
    (fun it st hend hstart _ => by
      unfold voleith.qs.kmul_16_add_loop.body
      simp only [range_next_none_ok it (by rw [hend, hstart]), bind_ok, uncurry_apply_pair])
    (fun it st hend hlt ⟨hlen, hpoly⟩ => by
      unfold voleith.qs.kmul_16_add_loop.body
      have hi15 : it.start.val < 15 := by simpa using hlt
      have hmax : out0.val.length ≤ Usize.max := out0.property
      obtain ⟨it', hnext, hst', hend'⟩ := range_next_some_ok it (by rw [hend]; exact hlt)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok it.start 8#usize (by rw [usize_ofNat_val]; omega)
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok it.start 16#usize (by rw [usize_ofNat_val]; omega)
      have hz0l : it.start.val < z0.val.length := by simp [hi15]
      have hzml : it.start.val < zm.val.length := by simp [hi15]
      have hz2l : it.start.val < z2.val.length := by simp [hi15]
      have h0 : it.start.val < st.val.length := by omega
      obtain ⟨w2, hw2, hw2v⟩ := wide_xor_spec st.val[it.start.val] z0.val[it.start.val]
      set s1 := st.set it.start w2 with hs1_def
      have h1 : i1.val < s1.val.length := by
        simp only [s1, Slice.set_val_eq, List.length_set, hlen, hi1v, usize_ofNat_val]; omega
      obtain ⟨w5, hw5, hw5v⟩ := wide_xor_spec s1.val[i1.val] zm.val[it.start.val]
      obtain ⟨w6, hw6, hw6v⟩ := wide_xor_spec w5 z0.val[it.start.val]
      obtain ⟨w8, hw8, hw8v⟩ := wide_xor_spec w6 z2.val[it.start.val]
      set s2 := s1.set i1 w8 with hs2_def
      have h2 : i2.val < s2.val.length := by
        simp only [s2, s1, Slice.set_val_eq, List.length_set, hlen, hi2v, usize_ofNat_val]; omega
      obtain ⟨w10, hw10, hw10v⟩ := wide_xor_spec s2.val[i2.val] z2.val[it.start.val]
      refine ⟨it', s2.set i2 w10, ?_, hend'.trans hend, hst', ?_, ?_⟩
      · simp only [hnext, bind_ok, uncurry_apply_pair,
          slice_index_usize_eq st it.start h0, array_index_usize_eq z0 it.start hz0l,
          hw2, slice_update_eq st it.start w2 h0, ← hs1_def, hi1,
          slice_index_usize_eq s1 i1 h1, array_index_usize_eq zm it.start hzml,
          hw5, hw6, array_index_usize_eq z2 it.start hz2l, hw8,
          slice_update_eq s1 i1 w8 h1, ← hs2_def, hi2,
          slice_index_usize_eq s2 i2 h2, hw10, slice_update_eq s2 i2 w10 h2]
      · simp [s2, s1, hlen]
      · rw [Slice.set_val_eq, listToPoly_set_add wideToPoly s2.val i2.val h2 w10 _ hw10v]
        simp only [s2, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly s1.val i1.val h1 w8
          (wideToPoly zm.val[it.start.val] + wideToPoly z0.val[it.start.val] +
            wideToPoly z2.val[it.start.val]) (by rw [hw8v, hw6v, hw5v]; ring)]
        simp only [s1, Slice.set_val_eq]
        rw [listToPoly_set_add wideToPoly st.val it.start.val h0 w2 _ hw2v, hpoly, hi1v, hi2v]
        simp only [usize_ofNat_val, monomial_shift,
          listToPoly_take_succ wideToPoly z0.val it.start.val hz0l,
          listToPoly_take_succ wideToPoly zm.val it.start.val hzml,
          listToPoly_take_succ wideToPoly z2.val it.start.val hz2l, map_add]
        ring)
    { start := 0#usize, «end» := 15#usize } out0 rfl (by simp)
    ⟨rfl, by simp [listToPoly]⟩
  obtain ⟨out', hout', hlen', hpoly'⟩ := hres
  refine ⟨out', hout', hlen', ?_⟩
  simp only [wideSliceToPoly, wideArrayToPoly, hpoly', usize_ofNat_val]
  have ht : ∀ q : Aeneas.Std.Array Wide 15#usize, q.val.take 15 = q.val := fun q =>
    List.take_of_length_le (by simp)
  simp only [ht]

/-- `kmul_16_add` adds the exact product of two length-16 block polynomials into `out`
(for any `out` of length at least `31`). -/
theorem kmul_16_add_spec (a b : Slice _root_.voleith.block.Block)
    (out : Slice voleith.gf128.Wide)
    (ha : a.val.length = 16) (hb : b.val.length = 16) (hout : 31 ≤ out.val.length) :
    ∃ out', voleith.qs.kmul_16_add a b out = .ok out' ∧
      out'.val.length = out.val.length ∧
      wideSliceToPoly out' = wideSliceToPoly out + sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.kmul_16_add
  obtain ⟨sa0, hsa0, hsa0v⟩ := slice_index_rangeTo_ok a 8#usize (by simp [ha])
  obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_rangeTo_ok b 8#usize (by simp [hb])
  obtain ⟨z0, hz0, hz0v⟩ := kmul_8_spec sa0 sb0
    (by rw [hsa0v, List.slice_length]; simp [ha]) (by rw [hsb0v, List.slice_length]; simp [hb])
  obtain ⟨sa1, hsa1, hsa1v⟩ := slice_index_range_ok a 8#usize 16#usize (by simp) (by simp [ha])
  obtain ⟨sb1, hsb1, hsb1v⟩ := slice_index_range_ok b 8#usize 16#usize (by simp) (by simp [hb])
  obtain ⟨z2, hz2, hz2v⟩ := kmul_8_spec sa1 sb1
    (by rw [hsa1v, List.slice_length]; simp [ha]) (by rw [hsb1v, List.slice_length]; simp [hb])
  obtain ⟨sa, hsa, hsav⟩ := from_fn_xor_ok 8#usize
    voleith.qs.kmul_16_add.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock a 0 8
    (by simp [ha]) (by simp [ha])
    (fun i hi => xor_call_zero a 8#usize i 8 (by simpa using hi) (by simp [ha]))
  obtain ⟨sb, hsb, hsbv⟩ := from_fn_xor_ok 8#usize
    voleith.qs.kmul_16_add.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeBlock b 0 8
    (by simp [hb]) (by simp [hb])
    (fun i hi => xor_call_zero b 8#usize i 8 (by simpa using hi) (by simp [hb]))
  obtain ⟨zm, hzm, hzmv⟩ := kmul_8_spec sa.to_slice sb.to_slice (by simp) (by simp)
  simp only [hsa0, hsb0, hz0, hsa1, hsb1, hz2, hsa, hsb, lift, hzm, bind_ok]
  obtain ⟨out', hout', hlen', hpoly'⟩ := kmul_16_add_loop_spec out hout z0 z2 zm
  refine ⟨out', hout', hlen', ?_⟩
  rw [hpoly', hz0v, hz2v, hzmv]
  simp only [sliceToPoly, Aeneas.Std.Array.val_to_slice, hsav, hsbv, hsa0v, hsa1v, hsb0v, hsb1v,
    usize_ofNat_val, Nat.zero_add]
  rw [listToPoly_split2 blockToPoly a.val 8 ha, listToPoly_split2 blockToPoly b.val 8 hb]
  have hk := karatsuba2_id f2poly_poly_two_eq_zero
    (listToPoly blockToPoly (a.val.slice 0 8))
    (listToPoly blockToPoly (a.val.slice 8 16))
    (listToPoly blockToPoly (b.val.slice 0 8))
    (listToPoly blockToPoly (b.val.slice 8 16))
    ((X : Polynomial F2Poly) ^ 8)
  rw [show (X : Polynomial F2Poly) ^ 8 * X ^ 8 = X ^ 16 by ring] at hk
  rw [← hk]; ring

/-! ### `poly_mul`: helper loops (schoolbook fallback and `(3, 6)` shift-add) -/

private lemma enum_slice_next_some (it : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter Block))
    (hcnt : it.count.val = it.iter.i) (hlt : it.iter.i < it.iter.slice.val.length) :
    ∃ it',
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Block) it =
        .ok (some (it.count, it.iter.slice.val[it.iter.i]), it') ∧
      it'.iter.slice = it.iter.slice ∧ it'.iter.i = it.iter.i + 1 ∧
      it'.count.val = it.iter.i + 1 := by
  have hinner : (core.iter.traits.iterator.IteratorSliceIter Block).next it.iter =
      .ok (some it.iter.slice.val[it.iter.i], { it.iter with i := it.iter.i + 1 }) := by
    simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length, hlt,
      ↓reduceDIte]
    rfl
  have hbound : it.count.val + 1 ≤ Usize.max := by
    have := it.iter.slice.property; omega
  have hspec := core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
    (core.iter.traits.iterator.IteratorSliceIter Block) it
    it.iter.slice.val[it.iter.i] { it.iter with i := it.iter.i + 1 }
    (by rw [hinner, WP.spec_ok]; exact ⟨rfl, rfl⟩) hbound
  obtain ⟨⟨o, it'⟩, heq, ho, hit, hc⟩ := spec_to_ok hspec
  subst ho
  refine ⟨it', heq, by rw [hit], by rw [hit], by omega⟩

private lemma enum_slice_next_none (it : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter Block))
    (hge : it.iter.slice.val.length ≤ it.iter.i) :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Block) it = .ok (none, it) := by
  have hinner : (core.iter.traits.iterator.IteratorSliceIter Block).next it.iter =
      .ok (none, it.iter) := by
    simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, Slice.length,
      show ¬ it.iter.i < it.iter.slice.val.length by omega, ↓reduceDIte]
  have hspec := core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
    (core.iter.traits.iterator.IteratorSliceIter Block) it it.iter
    (by rw [hinner, WP.spec_ok]; exact ⟨rfl, rfl⟩)
  obtain ⟨⟨o, it'⟩, heq, ho, hit, hc⟩ := spec_to_ok hspec
  subst ho
  have : it' = it := by cases it; cases it'; simp_all
  rwa [this] at heq

private lemma schoolbook_inner_spec {C : Std.Usize} (b : Slice Block)
    (i : Std.Usize) (x : Block) (hi : i.val + b.val.length ≤ C.val)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Block))
    (acc : Aeneas.Std.Array Wide C) (base : Polynomial F2Poly)
    (hsl : it.iter.slice = b) (hcnt : it.count.val = it.iter.i)
    (hle : it.iter.i ≤ b.val.length)
    (hinv : wideArrayToPoly acc =
      base + monomial i.val (blockToPoly x) * listToPoly blockToPoly (b.val.take it.iter.i)) :
    ∃ acc', voleith.qs.poly_mul_loop0_loop0 it acc i x = .ok acc' ∧
      wideArrayToPoly acc' = base + monomial i.val (blockToPoly x) * sliceToPoly b := by
  unfold voleith.qs.poly_mul_loop0_loop0
  generalize hrem : b.val.length - it.iter.i = rem
  induction rem generalizing it acc with
  | zero =>
    have heq : it.iter.i = b.val.length := by omega
    rw [loop.eq_def]
    simp only [voleith.qs.poly_mul_loop0_loop0.body,
      enum_slice_next_none it (by rw [hsl, heq]), bind_ok, uncurry_apply_pair]
    refine ⟨acc, rfl, ?_⟩
    rwa [heq, List.take_length] at hinv
  | succ rem ih =>
    have hlt : it.iter.i < b.val.length := by omega
    obtain ⟨it', hnext, hsl', hi', hc'⟩ :=
      enum_slice_next_some it hcnt (by rwa [hsl])
    have hCmax : C.val ≤ Usize.max := by scalar_tac
    obtain ⟨ij, hij, hijv⟩ := usize_add_ok i it.count (by omega)
    have hij_lt : ij.val < acc.val.length := by rw [acc.property]; omega
    obtain ⟨w1, hw1, hw1v⟩ :=
      wide_add_mul_spec acc.val[ij.val] x (it.iter.slice.val[it.iter.i]'(by rwa [hsl]))
    rw [loop.eq_def]
    simp only [voleith.qs.poly_mul_loop0_loop0.body, hnext, bind_ok, uncurry_apply_pair,
      hij, array_index_mut_usize_eq acc ij hij_lt, hw1]
    apply ih it' (acc.set ij w1) (hsl'.trans hsl) (by omega) (by omega) ?_ (by omega)
    simp only [wideArrayToPoly, Aeneas.Std.Array.set_val_eq]
    rw [listToPoly_set_add wideToPoly acc.val ij.val hij_lt w1 _ hw1v]
    change wideArrayToPoly acc + _ = _
    rw [hinv, hi', hijv, hcnt, listToPoly_take_succ blockToPoly b.val it.iter.i hlt,
      mul_add, monomial_mul_monomial]
    have hget : it.iter.slice.val[it.iter.i]'(by rwa [hsl]) = b.val[it.iter.i] := by
      cases hsl; rfl
    rw [hget, add_assoc]

private lemma schoolbook_outer_spec {C : Std.Usize} (a b : Slice Block)
    (hC : a.val.length + b.val.length ≤ C.val)
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Block))
    (acc : Aeneas.Std.Array Wide C)
    (hsl : it.iter.slice = a) (hcnt : it.count.val = it.iter.i)
    (hle : it.iter.i ≤ a.val.length)
    (hinv : wideArrayToPoly acc =
      listToPoly blockToPoly (a.val.take it.iter.i) * sliceToPoly b) :
    ∃ acc', voleith.qs.poly_mul_loop0 it b acc = .ok acc' ∧
      wideArrayToPoly acc' = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.poly_mul_loop0
  generalize hrem : a.val.length - it.iter.i = rem
  induction rem generalizing it acc with
  | zero =>
    have heq : it.iter.i = a.val.length := by omega
    rw [loop.eq_def]
    simp only [voleith.qs.poly_mul_loop0.body,
      enum_slice_next_none it (by rw [hsl, heq]), bind_ok, uncurry_apply_pair]
    refine ⟨acc, rfl, ?_⟩
    rwa [heq, List.take_length] at hinv
  | succ rem ih =>
    have hlt : it.iter.i < a.val.length := by omega
    obtain ⟨it', hnext, hsl', hi', hc'⟩ :=
      enum_slice_next_some it hcnt (by rwa [hsl])
    let x := it.iter.slice.val[it.iter.i]'(by rwa [hsl])
    obtain ⟨acc1, hacc1, hacc1v⟩ := schoolbook_inner_spec b it.count x (by omega)
      { iter := ⟨b, 0⟩, count := 0#usize } acc (wideArrayToPoly acc) rfl (by simp)
      (Nat.zero_le _) (by simp [listToPoly])
    dsimp only [x] at hacc1
    have hbody : voleith.qs.poly_mul_loop0.body b it acc = .ok (.cont (it', acc1)) := by
      simp only [voleith.qs.poly_mul_loop0.body, hnext, core.slice.Slice.iter,
        core.iter.traits.iterator.Iterator.enumerate.trait_default,
        core.iter.traits.iterator.Iterator.enumerate.default, bind_ok, uncurry_apply_pair, hacc1]
    rw [loop.eq_def]
    simp only [hbody, bind_ok]
    apply ih it' acc1 (hsl'.trans hsl) (by omega) (by omega) ?_ (by omega)
    rw [hacc1v, hinv, hi', hcnt, listToPoly_take_succ blockToPoly a.val it.iter.i hlt, add_mul]
    have hx : x = a.val[it.iter.i] := by dsimp only [x]; cases hsl; rfl
    rw [hx]

private lemma schoolbook_run_spec {C : Std.Usize} (a b : Slice Block)
    (acc : Aeneas.Std.Array Wide C) (hC : a.val.length + b.val.length ≤ C.val)
    (hacc : wideArrayToPoly acc = 0) :
    ∃ out,
      (do
        let i4 ← core.slice.Slice.iter a
        let iter ← core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorSliceIter Block) i4
        voleith.qs.poly_mul_loop0 iter b acc) = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  exact schoolbook_outer_spec a b hC { iter := ⟨a, 0⟩, count := 0#usize } acc
    rfl (by simp) (Nat.zero_le _) (by simp [hacc, listToPoly])

private lemma poly_mul_loop1_spec {C : Std.Usize} (hC : 8 ≤ C.val)
    (acc0 : Aeneas.Std.Array Wide C) (r1 : Aeneas.Std.Array Wide 5#usize) :
    ∃ out, voleith.qs.poly_mul_loop1 { start := 0#usize, «end» := 5#usize } acc0 r1 = .ok out ∧
      wideArrayToPoly out = wideArrayToPoly acc0 + wideArrayToPoly r1 * X ^ 3 := by
  unfold voleith.qs.poly_mul_loop1
  let inv : ℕ → Aeneas.Std.Array Wide C → Prop := fun s acc =>
    listToPoly wideToPoly acc.val =
      listToPoly wideToPoly acc0.val + listToPoly wideToPoly (r1.val.take s) * X ^ 3
  have hres := range_loop_spec (voleith.qs.poly_mul_loop1.body r1) 5#usize inv
    (fun it st hend hstart _ => by
      unfold voleith.qs.poly_mul_loop1.body
      simp only [range_next_none_ok it (by rw [hend, hstart]), bind_ok, uncurry_apply_pair])
    (fun it st hend hlt hpoly => by
      unfold voleith.qs.poly_mul_loop1.body
      have hi5 : it.start.val < 5 := by simpa using hlt
      have hCmax : C.val ≤ Usize.max := by scalar_tac
      obtain ⟨it', hnext, hst', hend'⟩ := range_next_some_ok it (by rw [hend]; exact hlt)
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok it.start 3#usize (by rw [usize_ofNat_val]; omega)
      have h1 : i1.val < st.val.length := by
        rw [st.property, hi1v, usize_ofNat_val]; omega
      have hr1 : it.start.val < r1.val.length := by simp [hi5]
      obtain ⟨w2, hw2, hw2v⟩ := wide_xor_spec st.val[i1.val] r1.val[it.start.val]
      refine ⟨it', st.set i1 w2, ?_, hend'.trans hend, hst', ?_⟩
      · simp only [hnext, bind_ok, uncurry_apply_pair, hi1, array_index_usize_eq st i1 h1,
          array_index_usize_eq r1 it.start hr1, hw2, array_update_eq st i1 w2 h1]
      · dsimp only [inv] at hpoly ⊢
        rw [Aeneas.Std.Array.set_val_eq,
          listToPoly_set_add wideToPoly st.val i1.val h1 w2 _ hw2v, hpoly, hi1v]
        simp only [usize_ofNat_val, monomial_shift,
          listToPoly_take_succ wideToPoly r1.val it.start.val hr1]
        ring)
    { start := 0#usize, «end» := 5#usize } acc0 rfl (by simp) (by simp [inv, listToPoly])
  obtain ⟨out, hout, hpoly'⟩ := hres
  refine ⟨out, hout, ?_⟩
  dsimp only [inv] at hpoly'
  have hr : r1.val.take (5#usize).val = r1.val := by
    rw [← r1.property, List.take_length]
  simp only [wideArrayToPoly, hpoly', hr]

private lemma setSlice_zero_prefix {C m : Std.Usize} (wz : Wide) (hwz : wideToPoly wz = 0)
    (a1 : Aeneas.Std.Array Wide m) (hm : m.val ≤ C.val) :
    listToPoly wideToPoly ((List.replicate C.val wz).setSlice! 0 a1.val) = wideArrayToPoly a1 := by
  have hrep : (List.replicate C.val wz).slice 0 (0 + a1.val.length) =
      List.replicate a1.val.length wz := by
    simp [List.slice, List.take_replicate, a1.property, hm]
  have h := listToPoly_setSlice_add wideToPoly (List.replicate C.val wz) a1.val 0
    (wideArrayToPoly a1) (by simp [a1.property, hm])
    (by rw [hrep, listToPoly_replicate_zero wideToPoly wz hwz, zero_add]; rfl)
  simpa [listToPoly_replicate_zero wideToPoly wz hwz] using h

private lemma copy_kmul_branch {C m : Std.Usize} (wz : Wide) (hwz : wideToPoly wz = 0)
    (hm : m.val ≤ C.val) (km : Result (Aeneas.Std.Array Wide m))
    (target : Polynomial F2Poly)
    (hkm : ∃ a1, km = .ok a1 ∧ wideArrayToPoly a1 = target) :
    ∃ out,
      (do
        let (s, back) ← core.array.Array.index_mut
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Wide))
          (Aeneas.Std.Array.repeat C wz) { «end» := m }
        let a1 ← km
        let s1 ← lift (Aeneas.Std.Array.to_slice a1)
        let s2 ← core.slice.Slice.copy_from_slice
          voleith.gf128.Wide.Insts.CoreMarkerCopy s s1
        Result.ok (back s2)) = .ok out ∧
      wideArrayToPoly out = target := by
  obtain ⟨s, back, hidx, hsv, hback⟩ :=
    array_index_mut_rangeTo_ok (Aeneas.Std.Array.repeat C wz) m hm
  obtain ⟨a1, ha1, ha1v⟩ := hkm
  have hlen : s.val.length = a1.to_slice.val.length := by
    rw [hsv, List.slice_length, Aeneas.Std.Array.repeat_val, List.length_replicate,
      Aeneas.Std.Array.val_to_slice, a1.property]; omega
  simp only [hidx, bind_tc_ok, ha1, lift, copy_from_slice_eq _ s a1.to_slice hlen]
  refine ⟨back a1.to_slice, rfl, ?_⟩
  simp only [wideArrayToPoly, hback, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.val_to_slice]
  rw [setSlice_zero_prefix (C := C) wz hwz a1 hm, ha1v]

/-- Polynomial-level specification of `poly_mul`: for all slices `a, b` with
`C.val = a.val.length + b.val.length`, `poly_mul C a b` succeeds and returns `out` whose
polynomial interpretation equals `sliceToPoly a * sliceToPoly b`. -/
theorem poly_mul_poly_spec (C : Std.Usize)
    (a b : Slice _root_.voleith.block.Block)
    (hC : C.val = a.val.length + b.val.length) :
    ∃ out, voleith.qs.poly_mul C a b = .ok out ∧
      wideArrayToPoly out = sliceToPoly a * sliceToPoly b := by
  unfold voleith.qs.poly_mul
  have hCmax : a.val.length + b.val.length ≤ Usize.max := by
    have : C.val ≤ Usize.max := by scalar_tac
    omega
  obtain ⟨rv, hrv, hrvv⟩ := usize_add_ok (Slice.len a) (Slice.len b) (by simpa using hCmax)
  have hCrv : C = rv := UScalar.eq_of_val_eq (by simp [hrvv, hC])
  obtain ⟨wz, hwz, hwzv⟩ := wide_zero_spec
  have hacc0 : wideArrayToPoly (Aeneas.Std.Array.repeat C wz) = 0 := by
    rw [wideArrayToPoly, Aeneas.Std.Array.repeat_val,
      listToPoly_replicate_zero wideToPoly wz hwzv]
  have hfb := schoolbook_run_spec (C := C) a b (Aeneas.Std.Array.repeat C wz) (by omega) hacc0
  simp only [hrv, bind_ok, massert, hCrv, ↓reduceIte, hwz, Slice.len_val, Slice.length]
  -- Dispatch on `(a.val.length, b.val.length)` across all 8 fast paths and the fallback.
  split
  · rename_i ha2
    split
    · rename_i hb2
      exact copy_kmul_branch (C := C) wz hwzv (by simp [hC, ha2, hb2]) _ _ (kmul_2_spec a b ha2 hb2)
    · exact hfb
  · rename_i ha3
    split
    · rename_i hb3
      exact copy_kmul_branch (C := C) wz hwzv (by simp [hC, ha3, hb3]) _ _ (kmul_3_spec a b ha3 hb3)
    · rename_i hb6
      obtain ⟨s, back, hidx, hsv, hback⟩ :=
        array_index_mut_rangeTo_ok (Aeneas.Std.Array.repeat C wz) 5#usize (by simp [hC, ha3, hb6])
      obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_rangeTo_ok b 3#usize (by simp [hb6])
      obtain ⟨a1, ha1, ha1v⟩ := kmul_3_spec a sb0 ha3
        (by rw [hsb0v, List.slice_length]; simp [hb6])
      have hlen : s.val.length = a1.to_slice.val.length := by
        rw [hsv, List.slice_length, Aeneas.Std.Array.repeat_val, List.length_replicate,
          Aeneas.Std.Array.val_to_slice, a1.property]; simp [hC, ha3, hb6]
      obtain ⟨sb1, hsb1, hsb1v⟩ :=
        slice_index_range_ok b 3#usize 6#usize (by simp) (by simp [hb6])
      obtain ⟨r1, hr1, hr1v⟩ := kmul_3_spec a sb1 ha3
        (by rw [hsb1v, List.slice_length]; simp [hb6])
      simp only [hidx, bind_ok, uncurry_apply_pair, hsb0, ha1, lift,
        copy_from_slice_eq _ s a1.to_slice hlen, hsb1, hr1]
      obtain ⟨out, hout, houtv⟩ := poly_mul_loop1_spec (C := C) (by omega) (back a1.to_slice) r1
      refine ⟨out, hout, ?_⟩
      have hacc1 : wideArrayToPoly (back a1.to_slice) = sliceToPoly a * sliceToPoly sb0 := by
        simp only [wideArrayToPoly, hback, Aeneas.Std.Array.repeat_val,
          Aeneas.Std.Array.val_to_slice]
        rw [setSlice_zero_prefix (C := C) wz hwzv a1 (by simp [hC, ha3, hb6]), ha1v]
      rw [houtv, hacc1, hr1v]
      simp only [sliceToPoly, hsb0v, hsb1v, usize_ofNat_val]
      rw [listToPoly_split2 blockToPoly b.val 3 hb6]; ring
    · exact hfb
  · rename_i ha4
    split
    · rename_i hb4
      exact copy_kmul_branch (C := C) wz hwzv (by simp [hC, ha4, hb4]) _ _ (kmul_4_spec a b ha4 hb4)
    · exact hfb
  · rename_i ha8
    split
    · rename_i hb8
      exact copy_kmul_branch (C := C) wz hwzv (by simp [hC, ha8, hb8]) _ _ (kmul_8_spec a b ha8 hb8)
    · exact hfb
  · rename_i ha9
    split
    · rename_i hb9
      simp only [Aeneas.Std.Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair]
      obtain ⟨s1, hs1, hlen1, hs1v⟩ := kmul_9_add_spec a b
        (Aeneas.Std.Array.repeat C wz).to_slice ha9 hb9 (by simp [hC, ha9, hb9])
      simp only [hs1, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hs1C : s1.val.length = C.val := by
        rw [hlen1, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.property]
      rw [wideArrayToPoly, Aeneas.Std.Array.from_slice_val _ s1 hs1C]
      change wideSliceToPoly s1 = _
      rw [hs1v, wideSliceToPoly, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.repeat_val,
        listToPoly_replicate_zero wideToPoly wz hwzv, zero_add]
    · rename_i hb18
      obtain ⟨sb0, hsb0, hsb0v⟩ := slice_index_rangeTo_ok b 9#usize (by simp [hb18])
      obtain ⟨s1, back1, hidx1, hs1v, hback1⟩ :=
        array_index_mut_rangeTo_ok (Aeneas.Std.Array.repeat C wz) 17#usize
          (by simp [hC, ha9, hb18])
      have hs1len : s1.val.length = 17 := by
        rw [hs1v, List.slice_length, Aeneas.Std.Array.repeat_val, List.length_replicate]
        simp [hC, ha9, hb18]
      obtain ⟨s2, hs2, hs2len, hs2p⟩ := kmul_9_add_spec a sb0 s1 ha9
        (by rw [hsb0v, List.slice_length]; simp [hb18]) (by omega)
      obtain ⟨sb1, hsb1, hsb1v⟩ :=
        slice_index_range_ok b 9#usize 18#usize (by simp) (by simp [hb18])
      obtain ⟨s4, back2, hidx2, hs4v, hback2⟩ :=
        array_index_mut_range_ok (back1 s2) 9#usize 26#usize (by simp) (by simp [hC, ha9, hb18])
      have hs4len : s4.val.length = 17 := by
        rw [hs4v, List.slice_length, (back1 s2).property]; simp [hC, ha9, hb18]
      obtain ⟨s5, hs5, hs5len, hs5p⟩ := kmul_9_add_spec a sb1 s4 ha9
        (by rw [hsb1v, List.slice_length]; simp [hb18]) (by omega)
      simp only [hsb0, hidx1, bind_ok, uncurry_apply_pair, hs2, hsb1, hidx2, hs5]
      refine ⟨back2 s5, rfl, ?_⟩
      have hacc1 : listToPoly wideToPoly (back1 s2).val = sliceToPoly a * sliceToPoly sb0 := by
        rw [hback1, Aeneas.Std.Array.repeat_val]
        have h := listToPoly_setSlice_add wideToPoly (List.replicate C.val wz) s2.val 0
          (sliceToPoly a * sliceToPoly sb0) (by simp [hs2len, hs1len, hC, ha9, hb18])
          (by
            change wideSliceToPoly s2 = _
            rw [hs2p, wideSliceToPoly, hs1v, Aeneas.Std.Array.repeat_val, hs2len, hs1len]
            simp)
        simpa [listToPoly_replicate_zero wideToPoly wz hwzv] using h
      simp only [wideArrayToPoly, hback2]
      have h2 := listToPoly_setSlice_add wideToPoly (back1 s2).val s5.val 9
        (sliceToPoly a * sliceToPoly sb1)
        (by rw [(back1 s2).property, hs5len, hs4len, hC, ha9, hb18]; omega)
        (by
          change wideSliceToPoly s5 = _
          rw [hs5p, wideSliceToPoly, hs4v, hs5len, hs4len]; rfl)
      simp only [usize_ofNat_val]
      rw [h2, hacc1]
      simp only [sliceToPoly, hsb0v, hsb1v, usize_ofNat_val]
      rw [listToPoly_split2 blockToPoly b.val 9 hb18]; ring
    · exact hfb
  · rename_i ha16
    split
    · rename_i hb16
      simp only [Aeneas.Std.Array.to_slice_mut, lift, bind_ok, uncurry_apply_pair]
      obtain ⟨s1, hs1, hlen1, hs1v⟩ := kmul_16_add_spec a b
        (Aeneas.Std.Array.repeat C wz).to_slice ha16 hb16 (by simp [hC, ha16, hb16])
      simp only [hs1, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hs1C : s1.val.length = C.val := by
        rw [hlen1, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.property]
      rw [wideArrayToPoly, Aeneas.Std.Array.from_slice_val _ s1 hs1C]
      change wideSliceToPoly s1 = _
      rw [hs1v, wideSliceToPoly, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.repeat_val,
        listToPoly_replicate_zero wideToPoly wz hwzv, zero_add]
    · exact hfb
  · exact hfb

/-- `poly_mul` succeeds for all slices `a, b` with `C.val = a.val.length + b.val.length`
(covering all 8 Karatsuba fast paths and the schoolbook fallback), returning `out` whose
`k`-th entry equals `(sliceToPoly a * sliceToPoly b).coeff k` for every `k < C.val`. -/
theorem poly_mul_spec (C : Std.Usize)
    (a b : Slice _root_.voleith.block.Block)
    (hC : C.val = a.val.length + b.val.length) :
    ∃ out, voleith.qs.poly_mul C a b = .ok out ∧
      ∀ k (hk : k < C.val),
        wideToPoly (out[k]'(by rw [out.property]; exact hk)) =
          (sliceToPoly a * sliceToPoly b).coeff k := by
  obtain ⟨out, hout, hpoly⟩ := poly_mul_poly_spec C a b hC
  refine ⟨out, hout, fun k hk => ?_⟩
  have hk' : k < out.val.length := by rwa [out.property]
  rw [← hpoly, wideArrayToPoly_coeff]
  simp only [hk', ↓reduceDIte, Aeneas.Std.Array.getElem_Nat_eq]

/-- When `C.val = a.val.length + b.val.length > 0`, the top slot `out[C.val - 1]` produced by
`poly_mul` represents `0`. -/
theorem poly_mul_top_zero (C : Std.Usize)
    (a b : Slice _root_.voleith.block.Block)
    (hC : C.val = a.val.length + b.val.length) (hpos : 0 < C.val)
    {out : Aeneas.Std.Array voleith.gf128.Wide C}
    (hout : voleith.qs.poly_mul C a b = .ok out) :
    wideToPoly (out[C.val - 1]'(by rw [out.property]; omega)) = 0 := by
  obtain ⟨out', hout', hcoeff⟩ := poly_mul_spec C a b hC
  have heq : out = out' := Result.ok_injective (hout.symm.trans hout')
  subst heq
  rw [hcoeff (C.val - 1) (by omega), coeff_mul]
  apply Finset.sum_eq_zero
  intro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  simp only [sliceToPoly_coeff]
  by_cases hi : i < a.val.length
  · have hj : ¬ j < b.val.length := by omega
    simp [hj]
  · simp [hi]

end VoleMoleRefinement

end
