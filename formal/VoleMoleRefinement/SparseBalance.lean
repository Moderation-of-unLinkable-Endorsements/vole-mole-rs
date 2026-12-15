/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Refinement of the ACT sparse-carry 64-bit balance circuit and shared circuit helpers

Proves panic-freedom, QuickSilver degree compliance, and exact semantic equivalence between the
Aeneas-extracted Rust functions in `VoleMoleRust.Funs` and the algebraic specifications in
`CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.SparseCarryAndRange` using only its public
interface:

* `spend_wit_off_t_eq`, `spend_wit_off_x_eq`, `spend_wit_off_t_next_eq`,
  `spend_wit_off_carries_eq`: exact byte offsets `16`, `24`, `88`, `231`.
* `carries_spec`, `carries_eq_carryChain`: `act.spend.carries a b` computes the exact carry-out bit
  at every position `i < 64` of `a + b`, matching `carryChain`.
* `encode_carries_spec`: `act.spend.encode_carries t x t_next d` packs the checkpoint carries at
  bits `15, 31, 47` of `t + x` (bits `0..2`) and `t_next + d` (bits `3..5`) with zero padding in
  bits `6..7`.
* `carry_step_spec`: single-bit full-adder step over any `QsSemantics inst F` (`CommRing F`,
  `CharP F 2`).
* `add_balance_constraints_charTwo_iff`, `add_balance_constraints_of_bitConstraint`,
  `add_balance_constraints_spec`, `add_balance_constraints_iff`,
  `add_balance_constraints_complete`: exact equivalence of `act.spend.add_balance_constraints`
  with `sparseBalanceConstraints` and non-wrapping 65-bit `ℕ` equality
  `bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 t_next + d.val`, plus honest completeness for
  `act.spend.encode_carries`.
* `add_bit_constraints_spec`: `circuit.add_bit_constraints` appends `w_i * (w_i + 1)` for `i < n`.
* `add_output_constraints_spec`: `circuit.add_output_constraints` enforces that the first
  `8 * bytes.len` bits of `out` equal the LSB-first bits of `bytes`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange
open vole_mole

/-! ### Small Aeneas `Result` / `Range` / `UScalar` helpers -/

private lemma of_wp {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma result_ok_inj {α : Type} {a b : α} (h : Result.ok a = Result.ok b) : a = b :=
  (WP.spec_ok b (p := fun x => a = x)).mp (h ▸ (WP.spec_ok a).mpr rfl)

private lemma usize_max_ge_u32 : (2 ^ 32 - 1 : ℕ) ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq]
  rcases Usize.bounds_eq with h | h <;> rw [h]
  · rw [U32.max_eq]; omega
  · rw [U64.max_eq]; omega

private lemma usize_add_ok (x y : Std.Usize) (h : x.val + y.val ≤ UScalar.max .Usize) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val :=
  of_wp (UScalar.add_spec h)

private lemma usize_sub_ok (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, x - y = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := of_wp (UScalar.sub_spec h)
  exact ⟨z, hz, hzv⟩

private lemma usize_mul_ok (x y : Std.Usize) (h : x.val * y.val ≤ UScalar.max .Usize) :
    ∃ z : Std.Usize, x * y = Result.ok z ∧ z.val = x.val * y.val :=
  of_wp (UScalar.mul_spec h)

private lemma usize_add_eq (x y z : Std.Usize) (h : x.val + y.val = z.val) :
    x + y = Result.ok z := by
  have hle : x.val + y.val ≤ UScalar.max .Usize := by
    rw [h, UScalar.max_USize_eq, Usize.max_def, Usize.numBits_eq]
    have hz := z.hmax
    simp only [UScalarTy.numBits] at hz
    omega
  obtain ⟨w, hw, hwv⟩ := usize_add_ok x y hle
  rw [hw]
  exact congrArg Result.ok (UScalar.eq_of_val_eq (hwv.trans h))

private lemma usize_mul_eq (x y z : Std.Usize) (h : x.val * y.val = z.val) :
    x * y = Result.ok z := by
  have hle : x.val * y.val ≤ UScalar.max .Usize := by
    rw [h, UScalar.max_USize_eq, Usize.max_def, Usize.numBits_eq]
    have hz := z.hmax
    simp only [UScalarTy.numBits] at hz
    omega
  obtain ⟨w, hw, hwv⟩ := usize_mul_ok x y hle
  rw [hw]
  exact congrArg Result.ok (UScalar.eq_of_val_eq (hwv.trans h))

private lemma range_next_some (r : core.ops.range.Range Std.Usize)
    (hlt : r.start.val < r.«end».val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepUsize r =
      .ok (some r.start, r') ∧ r'.start.val = r.start.val + 1 ∧ r'.«end» = r.«end» := by
  have hs := core.iter.range.IteratorRange.next_UScalar_some_spec
    (ty := .Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) r hlt
  obtain ⟨⟨opt, r'⟩, hres, hpost⟩ := of_wp hs
  simp only [WP.uncurry'_pair] at hpost
  obtain ⟨rfl, hst, hend⟩ := hpost
  exact ⟨r', hres, hst, hend⟩

private lemma range_next_none (r : core.ops.range.Range Std.Usize)
    (hge : r.«end».val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (none, r) := by
  have hs := core.iter.range.IteratorRange.next_UScalar_none_spec
    (ty := .Usize) (cloneInst := core.clone.CloneUsize)
    (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ _ => rfl) r hge
  obtain ⟨⟨opt, r'⟩, hres, hpost⟩ := of_wp hs
  simp only [WP.uncurry'_pair] at hpost
  obtain ⟨rfl, rfl⟩ := hpost
  exact hres

private lemma u64_size_eq : UScalar.size .U64 = 2 ^ 64 := by
  simp [UScalar.size_def, UScalarTy.numBits]

private lemma u8_size_eq : UScalar.size .U8 = 2 ^ 8 := by
  simp [UScalar.size_def, UScalarTy.numBits]

private lemma shiftRight_and_one_eq_toNat (x i : ℕ) :
    (x >>> i) &&& 1 = (x.testBit i).toNat := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : x / 2 ^ i % 2 = 1
  · simp [h]
  · simp only [h, decide_false, Bool.toNat_false]; omega

private lemma testBit_bool_toNat (b : Bool) (j : ℕ) :
    b.toNat.testBit j = (decide (j = 0) && b) := by
  cases b <;> cases j with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    simp [Nat.testBit_succ, Nat.zero_testBit]

private lemma uscalar_eq_one_iff_testBit {ty : UScalarTy} (x : UScalar ty) (one : UScalar ty)
    (hone : one.val = 1) (b : Bool) (hx : x.val = b.toNat) :
    x = one ↔ b = true := by
  constructor
  · intro h; have hv := congrArg UScalar.val h; rw [hx, hone] at hv; cases b <;> simp_all
  · intro h; apply UScalar.eq_of_val_eq; rw [hx, hone, h]; rfl

/-! ### Spend witness byte offsets and slice projections -/

/-- `SPEND_WIT_OFF_T` evaluates to byte offset `16`. -/
theorem spend_wit_off_t_eq : act.spend.SPEND_WIT_OFF_T = .ok 16#usize := by
  unfold act.spend.SPEND_WIT_OFF_T act.spend.SPEND_WIT_OFF_R act.R_BYTES
  exact usize_add_eq _ _ _ (by rfl)

/-- `SPEND_WIT_OFF_X` evaluates to byte offset `24`. -/
theorem spend_wit_off_x_eq : act.spend.SPEND_WIT_OFF_X = .ok 24#usize := by
  unfold act.spend.SPEND_WIT_OFF_X act.CREDIT_BYTES
  simp only [spend_wit_off_t_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

private lemma spend_wit_off_c_eq : act.spend.SPEND_WIT_OFF_C = .ok 32#usize := by
  unfold act.spend.SPEND_WIT_OFF_C act.CREDIT_BYTES
  simp only [spend_wit_off_x_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

private lemma spend_wit_off_nf_next_eq : act.spend.SPEND_WIT_OFF_NF_NEXT = .ok 64#usize := by
  unfold act.spend.SPEND_WIT_OFF_NF_NEXT act.COMMITMENT_BYTES
  simp only [spend_wit_off_c_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

/-- `SPEND_WIT_OFF_T_NEXT` evaluates to byte offset `88`. -/
theorem spend_wit_off_t_next_eq : act.spend.SPEND_WIT_OFF_T_NEXT = .ok 88#usize := by
  unfold act.spend.SPEND_WIT_OFF_T_NEXT act.NF_BYTES
  simp only [spend_wit_off_nf_next_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

private lemma spend_wit_off_r_next_eq : act.spend.SPEND_WIT_OFF_R_NEXT = .ok 96#usize := by
  unfold act.spend.SPEND_WIT_OFF_R_NEXT act.CREDIT_BYTES
  simp only [spend_wit_off_t_next_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

private lemma spend_wit_off_s_eq : act.spend.SPEND_WIT_OFF_S = .ok 112#usize := by
  unfold act.spend.SPEND_WIT_OFF_S act.R_BYTES
  simp only [spend_wit_off_r_next_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

/-- `SPEND_WIT_OFF_CARRIES` evaluates to byte offset `231`. -/
theorem spend_wit_off_carries_eq : act.spend.SPEND_WIT_OFF_CARRIES = .ok 231#usize := by
  unfold act.spend.SPEND_WIT_OFF_CARRIES uov.N
  simp only [spend_wit_off_s_eq, bind_ok]
  exact usize_add_eq _ _ _ (by rfl)

/-- LSB-first `ZMod 2` bit vector of an Aeneas `u8`. -/
@[expose] def u8ToBits (x : Std.U8) : Fin 8 → ZMod 2 :=
  fun i => if x.val.testBit i.val then 1 else 0

/-- Extract the 64-bit `t` slice (byte offset `16`) from an ACT spend witness bit stream. -/
@[expose] def spendWitT {F : Type*} (w : ℕ → F) : Fin 64 → F :=
  fun i => w (8 * 16 + i.val)

/-- Extract the 64-bit `x` slice (byte offset `24`) from an ACT spend witness bit stream. -/
@[expose] def spendWitX {F : Type*} (w : ℕ → F) : Fin 64 → F :=
  fun i => w (8 * 24 + i.val)

/-- Extract the 64-bit `t_next` slice (byte offset `88`) from an ACT spend witness bit stream. -/
@[expose] def spendWitTNext {F : Type*} (w : ℕ → F) : Fin 64 → F :=
  fun i => w (8 * 88 + i.val)

/-- Extract the 8-bit carry-byte slice (byte offset `231`) from an ACT spend witness bit stream. -/
@[expose] def spendWitCarries {F : Type*} (w : ℕ → F) : Fin 8 → F :=
  fun i => w (8 * 231 + i.val)

/-! ### Binary-encoding and `carryChain` / `sumChain` bridge lemmas -/

private lemma mod_two_pow_succ (x n : ℕ) :
    x % 2 ^ (n + 1) = x % 2 ^ n + 2 ^ n * (x.testBit n).toNat := by
  have htb : (x.testBit n).toNat = x / 2 ^ n % 2 := by
    rw [← shiftRight_and_one_eq_toNat, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [htb, Nat.pow_succ]
  have hd1 := Nat.div_add_mod x (2 ^ n)
  have hd2 := Nat.div_add_mod (x / 2 ^ n) 2
  have hmod1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (Nat.two_pow_pos n)
  have hmod2 : x / 2 ^ n % 2 < 2 := Nat.mod_lt _ (by omega)
  have hx : x = (x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2)) + 2 ^ n * 2 * (x / 2 ^ n / 2) := by
    calc x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := hd1.symm
      _ = 2 ^ n * (2 * (x / 2 ^ n / 2) + x / 2 ^ n % 2) + x % 2 ^ n := by rw [hd2]
      _ = (x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2)) + 2 ^ n * 2 * (x / 2 ^ n / 2) := by ring
  have hlt : x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2) < 2 ^ n * 2 := by
    have : 2 ^ n * (x / 2 ^ n % 2) ≤ 2 ^ n * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  conv_lhs => rw [hx]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma bitsToNat_snoc' (n : ℕ) (b : Fin (n + 1) → ZMod 2) :
    bitsToNat (n + 1) b =
      bitsToNat n (fun i => b i.castSucc) + 2 ^ n * (b (Fin.last n)).val := by
  simp only [bitsToNat_eq_sum, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_comm]

private lemma bitsToNat_testBit_eq_mod (w x : ℕ) :
    bitsToNat w (fun i : Fin w => if x.testBit i.val then (1 : ZMod 2) else 0) = x % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [bitsToNat_snoc', mod_two_pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    by_cases h : x.testBit w = true
    · simp only [h, ↓reduceIte, Bool.toNat_true]; rfl
    · have hf : x.testBit w = false := Bool.eq_false_iff.mpr h
      simp [hf]

/-- `bitsToNat 64 (u64ToBits x)` recovers `x.val`. -/
theorem bitsToNat_u64ToBits (x : Std.U64) : bitsToNat 64 (u64ToBits x) = x.val := by
  change bitsToNat 64 (fun i : Fin 64 => if x.val.testBit i.val then 1 else 0) = x.val
  rw [bitsToNat_testBit_eq_mod]
  exact Nat.mod_eq_of_lt x.hmax

private lemma bitsToNat_testBit_slice (w m x : ℕ) :
    bitsToNat w (fun i : Fin w => if x.testBit (i.val + m) then (1 : ZMod 2) else 0) =
      (x / 2 ^ m) % 2 ^ w := by
  have heq : (fun i : Fin w => if x.testBit (i.val + m) then (1 : ZMod 2) else 0) =
      (fun i : Fin w => if (x / 2 ^ m).testBit i.val then (1 : ZMod 2) else 0) := by
    funext i
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]
  rw [heq, bitsToNat_testBit_eq_mod]

private lemma nat_carry_step (a b n : ℕ) :
    decide (2 ^ (n + 1) ≤ a % 2 ^ (n + 1) + b % 2 ^ (n + 1)) =
      ((a.testBit n && b.testBit n) ||
        (a.testBit n && decide (2 ^ n ≤ a % 2 ^ n + b % 2 ^ n)) ||
        (b.testBit n && decide (2 ^ n ≤ a % 2 ^ n + b % 2 ^ n))) := by
  rw [mod_two_pow_succ a n, mod_two_pow_succ b n, Nat.pow_succ]
  have ha : a % 2 ^ n < 2 ^ n := Nat.mod_lt a (Nat.two_pow_pos n)
  have hb : b % 2 ^ n < 2 ^ n := Nat.mod_lt b (Nat.two_pow_pos n)
  by_cases hc : 2 ^ n ≤ a % 2 ^ n + b % 2 ^ n <;>
    cases a.testBit n <;> cases b.testBit n <;>
    simp only [hc, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false,
      mul_one, mul_zero, add_zero, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
      decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

private lemma bool_maj_toNat (ba bb bk : Bool) :
    (ba.toNat &&& bb.toNat ||| ba.toNat &&& bk.toNat ||| bb.toNat &&& bk.toNat) =
      ((ba && bb) || (ba && bk) || (bb && bk)).toNat := by
  cases ba <;> cases bb <;> cases bk <;> rfl

private lemma carryChain_eq_decide (w : ℕ) (a b : Fin w → ZMod 2) (k : ZMod 2) :
    carryChain w a b k =
      boolToRing (ZMod 2) (decide (2 ^ w ≤ bitsToNat w a + bitsToNat w b + k.val)) := by
  have hcs := carry_sum_eq w a b k
  have hs : bitsToNat w (sumChain w a b k) < 2 ^ w := bitsToNat_lt w _
  have hc : (carryChain w a b k).val < 2 := (carryChain w a b k).val_lt
  have hc01 : (carryChain w a b k).val = 0 ∨ (carryChain w a b k).val = 1 := by omega
  apply ZMod.val_injective 2
  by_cases h : 2 ^ w ≤ bitsToNat w a + bitsToNat w b + k.val
  · simp only [boolToRing, h, decide_true, ↓reduceIte]
    rcases hc01 with h0 | h1
    · rw [h0, mul_zero, add_zero] at hcs; omega
    · exact h1
  · simp only [boolToRing, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rcases hc01 with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hcs; omega

/-! ### 1. `act.spend.carries` -/

private lemma carries_loop_spec (a b : Std.U64) :
    ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (k out : Std.U64),
      iter.«end».val = 64 →
      iter.start.val + rem = 64 →
      k.val = (decide (2 ^ iter.start.val ≤
        a.val % 2 ^ iter.start.val + b.val % 2 ^ iter.start.val)).toNat →
      (∀ j < 64, out.val.testBit j =
        if j < iter.start.val then
          decide (2 ^ (j + 1) ≤ a.val % 2 ^ (j + 1) + b.val % 2 ^ (j + 1))
        else false) →
      ∃ res, act.spend.carries_loop iter a b k out = .ok res ∧
        ∀ j < 64, res.val.testBit j =
          decide (2 ^ (j + 1) ≤ a.val % 2 ^ (j + 1) + b.val % 2 ^ (j + 1))
  | 0, iter, k, out, hend, hrem, _, hout => by
    have hbody : act.spend.carries_loop.body a b iter k out = .ok (.done out) := by
      unfold act.spend.carries_loop.body
      simp only [range_next_none iter (by omega), bind_ok, uncurry_apply_pair]
    refine ⟨out, ?_, fun j hj => ?_⟩
    · unfold act.spend.carries_loop
      rw [loop.eq_def]
      simp only [hbody, bind_ok]
    · rw [hout j hj, ite_eq_left (by omega)]
  | rem + 1, iter, k, out, hend, hrem, hk, hout => by
    have hlt : iter.start.val < iter.«end».val := by omega
    have hi64 : iter.start.val < UScalarTy.U64.numBits := by
      simp only [UScalarTy.numBits]; omega
    obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
    obtain ⟨i1, hi1, hi1v, _⟩ := of_wp (UScalar.ShiftRight_spec a iter.start hi64)
    obtain ⟨i2, hi2, hi2v, _⟩ := of_wp (UScalar.ShiftRight_spec b iter.start hi64)
    set ai : Std.U64 := i1 &&& 1#u64
    set bi : Std.U64 := i2 &&& 1#u64
    set k1 : Std.U64 := (ai &&& bi) ||| (ai &&& k) ||| (bi &&& k)
    obtain ⟨i7, hi7, hi7v, _⟩ :=
      of_wp (UScalar.ShiftLeft_spec k1 iter.start (UScalar.size .U64) hi64 rfl)
    have hk1v : k1.val = (decide (2 ^ (iter.start.val + 1) ≤
        a.val % 2 ^ (iter.start.val + 1) + b.val % 2 ^ (iter.start.val + 1))).toNat := by
      have haiv : ai.val = (a.val.testBit iter.start.val).toNat := by
        simp only [ai, UScalar.val_and, hi1v]; exact shiftRight_and_one_eq_toNat a.val _
      have hbiv : bi.val = (b.val.testBit iter.start.val).toNat := by
        simp only [bi, UScalar.val_and, hi2v]; exact shiftRight_and_one_eq_toNat b.val _
      simp only [k1, UScalar.val_or, UScalar.val_and, haiv, hbiv, hk]
      rw [bool_maj_toNat, ← nat_carry_step]
    have hout1 : ∀ j < 64, (out ||| i7).val.testBit j =
        if j < iter1.start.val then
          decide (2 ^ (j + 1) ≤ a.val % 2 ^ (j + 1) + b.val % 2 ^ (j + 1))
        else false := by
      intro j hj
      rw [UScalar.val_or, Nat.testBit_or, hi7v, u64_size_eq, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, hk1v, testBit_bool_toNat, hout j hj, hst1]
      simp only [hj, decide_true, Bool.true_and]
      rcases lt_trichotomy j iter.start.val with h | rfl | h
      · simp [h, show ¬ (iter.start.val ≤ j) by omega, show j < iter.start.val + 1 by omega]
      · simp [show iter.start.val < iter.start.val + 1 by omega]
      · simp [show ¬ (j < iter.start.val) by omega, show iter.start.val ≤ j by omega,
          show j - iter.start.val ≠ 0 by omega, show ¬ (j < iter.start.val + 1) by omega]
    have hbody : act.spend.carries_loop.body a b iter k out =
        .ok (.cont (iter1, k1, out ||| i7)) := by
      unfold act.spend.carries_loop.body
      simp only [hnext, bind_ok, uncurry_apply_pair, hi1, hi2, hi7, lift, ai, bi, k1]
    have hstep : act.spend.carries_loop iter a b k out =
        act.spend.carries_loop iter1 a b k1 (out ||| i7) := by
      unfold act.spend.carries_loop
      conv_lhs => rw [loop.eq_def]
      simp only [hbody, bind_ok]
    rw [hstep]
    exact carries_loop_spec a b rem iter1 k1 (out ||| i7)
      (by rw [hend1]; exact hend) (by omega) (by rw [hst1]; exact hk1v) hout1

/-- `act.spend.carries a b` always succeeds and returns `out` whose `i`-th bit (`i < 64`) is the
exact carry-out of adding the low `i + 1` bits of `a` and `b`. -/
theorem carries_spec (a b : Std.U64) :
    ∃ out, act.spend.carries a b = .ok out ∧
      ∀ i < 64, out.val.testBit i =
        decide (2 ^ (i + 1) ≤ a.val % 2 ^ (i + 1) + b.val % 2 ^ (i + 1)) := by
  unfold act.spend.carries act.CREDIT_BITS
  exact carries_loop_spec a b 64 { start := 0#usize, «end» := 64#usize } 0#u64 0#u64
    rfl rfl (by simp [Nat.mod_one]) (fun j _ => by simp [Nat.zero_testBit])

/-- Every bit `i < 64` produced by `act.spend.carries a b` equals the `(i + 1)`-stage
`SparseCarryAndRange.carryChain` carry-out on the low `i + 1` bits of `a` and `b`. -/
theorem carries_eq_carryChain (a b : Std.U64) {out : Std.U64}
    (h : act.spend.carries a b = .ok out) (i : ℕ) (hi : i < 64) :
    boolToRing (ZMod 2) (out.val.testBit i) =
      carryChain (i + 1)
        (fun j => u64ToBits a ⟨j.val, by omega⟩)
        (fun j => u64ToBits b ⟨j.val, by omega⟩) 0 := by
  obtain ⟨out', h', hbits⟩ := carries_spec a b
  have heq : out = out' := result_ok_inj (h.symm.trans h')
  subst heq
  rw [hbits i hi, carryChain_eq_decide]
  simp only [u64ToBits, bitsToNat_testBit_eq_mod, ZMod.val_zero, add_zero]

/-! ### 2. `act.spend.encode_carries` -/

private lemma u64_shr_i32_ok (x : Std.U64) (s : Std.I32) (h0 : 0 ≤ s.val) (h1 : s.val < 64) :
    ∃ z, x >>> s = .ok z ∧ z.val = x.val >>> s.toNat := by
  obtain ⟨z, hz, hzv, _⟩ := of_wp (UScalar.ShiftRight_IScalar_spec x s h0 h1)
  exact ⟨z, hz, hzv⟩

private lemma u64_shl_i32_ok (x : Std.U64) (s : Std.I32) (h0 : 0 ≤ s.val) (h1 : s.val < 64) :
    ∃ z, x <<< s = .ok z ∧ z.val = (x.val <<< s.toNat) % 2 ^ 64 := by
  obtain ⟨z, hz, hzv, _⟩ :=
    of_wp (UScalar.ShiftLeft_IScalar_spec x s (UScalar.size .U64) h0 h1 rfl)
  exact ⟨z, hz, by rwa [u64_size_eq] at hzv⟩

private lemma u8_shl_i32_ok (x : Std.U8) (s : Std.I32) (h0 : 0 ≤ s.val) (h1 : s.val < 8) :
    ∃ z, x <<< s = .ok z ∧ z.val = (x.val <<< s.toNat) % 2 ^ 8 := by
  obtain ⟨z, hz, hzv, _⟩ :=
    of_wp (UScalar.ShiftLeft_IScalar_spec x s (UScalar.size .U8) h0 h1 rfl)
  exact ⟨z, hz, by rwa [u8_size_eq] at hzv⟩

private lemma pack3_testBit (k : ℕ) (j : ℕ) (hj : j < 8) :
    ((((k >>> 15) &&& 1) ||| ((((k >>> 31) &&& 1) <<< 1) % 2 ^ 64) |||
        ((((k >>> 47) &&& 1) <<< 2) % 2 ^ 64)) % 2 ^ 8).testBit j =
      if j = 0 then k.testBit 15
      else if j = 1 then k.testBit 31
      else if j = 2 then k.testBit 47
      else false := by
  simp only [shiftRight_and_one_eq_toNat, Nat.testBit_mod_two_pow, Nat.testBit_or,
    Nat.testBit_shiftLeft, testBit_bool_toNat, hj, show j < 64 by omega, decide_true,
    Bool.true_and]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp
  | j + 8 => omega

/-- `act.spend.encode_carries t x t_next d` always succeeds and packs the checkpoint carries of
`t + x` at bits `15, 31, 47` into bits `0, 1, 2`, the checkpoint carries of `t_next + d` at bits
`15, 31, 47` into bits `3, 4, 5`, and `false` into padding bits `6, 7`. -/
theorem encode_carries_spec (t x t_next d : Std.U64) :
    ∃ byte, act.spend.encode_carries t x t_next d = .ok byte ∧
      byte.val.testBit 0 = decide (2 ^ 16 ≤ t.val % 2 ^ 16 + x.val % 2 ^ 16) ∧
      byte.val.testBit 1 = decide (2 ^ 32 ≤ t.val % 2 ^ 32 + x.val % 2 ^ 32) ∧
      byte.val.testBit 2 = decide (2 ^ 48 ≤ t.val % 2 ^ 48 + x.val % 2 ^ 48) ∧
      byte.val.testBit 3 = decide (2 ^ 16 ≤ t_next.val % 2 ^ 16 + d.val % 2 ^ 16) ∧
      byte.val.testBit 4 = decide (2 ^ 32 ≤ t_next.val % 2 ^ 32 + d.val % 2 ^ 32) ∧
      byte.val.testBit 5 = decide (2 ^ 48 ≤ t_next.val % 2 ^ 48 + d.val % 2 ^ 48) ∧
      byte.val.testBit 6 = false ∧
      byte.val.testBit 7 = false := by
  obtain ⟨k1, hk1, hk1b⟩ := carries_spec t x
  obtain ⟨k2, hk2, hk2b⟩ := carries_spec t_next d
  obtain ⟨a0, ha0, ha0v⟩ := u64_shr_i32_ok k1 15#i32 (by decide) (by decide)
  obtain ⟨a1, ha1, ha1v⟩ := u64_shr_i32_ok k1 31#i32 (by decide) (by decide)
  obtain ⟨a1s, ha1s, ha1sv⟩ := u64_shl_i32_ok (a1 &&& 1#u64) 1#i32 (by decide) (by decide)
  obtain ⟨a2, ha2, ha2v⟩ := u64_shr_i32_ok k1 47#i32 (by decide) (by decide)
  obtain ⟨a2s, ha2s, ha2sv⟩ := u64_shl_i32_ok (a2 &&& 1#u64) 2#i32 (by decide) (by decide)
  obtain ⟨b0, hb0, hb0v⟩ := u64_shr_i32_ok k2 15#i32 (by decide) (by decide)
  obtain ⟨b1, hb1, hb1v⟩ := u64_shr_i32_ok k2 31#i32 (by decide) (by decide)
  obtain ⟨b1s, hb1s, hb1sv⟩ := u64_shl_i32_ok (b1 &&& 1#u64) 1#i32 (by decide) (by decide)
  obtain ⟨b2, hb2, hb2v⟩ := u64_shr_i32_ok k2 47#i32 (by decide) (by decide)
  obtain ⟨b2s, hb2s, hb2sv⟩ := u64_shl_i32_ok (b2 &&& 1#u64) 2#i32 (by decide) (by decide)
  set c1 : Std.U8 := UScalar.cast .U8 ((a0 &&& 1#u64) ||| a1s ||| a2s)
  set c2 : Std.U8 := UScalar.cast .U8 ((b0 &&& 1#u64) ||| b1s ||| b2s)
  obtain ⟨c2s, hc2s, hc2sv⟩ := u8_shl_i32_ok c2 3#i32 (by decide) (by decide)
  have hc1_bit : ∀ j < 8, c1.val.testBit j =
      if j = 0 then k1.val.testBit 15 else if j = 1 then k1.val.testBit 31
      else if j = 2 then k1.val.testBit 47 else false := by
    intro j hj
    have hv : c1.val = (((k1.val >>> 15) &&& 1) ||| ((((k1.val >>> 31) &&& 1) <<< 1) % 2 ^ 64) |||
        ((((k1.val >>> 47) &&& 1) <<< 2) % 2 ^ 64)) % 2 ^ 8 := by
      simp only [c1, UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_or, UScalar.val_and,
        ha0v, ha1sv, ha1v, ha2sv, ha2v]
      rfl
    rw [hv]; exact pack3_testBit k1.val j hj
  have hc2_bit : ∀ j < 8, c2.val.testBit j =
      if j = 0 then k2.val.testBit 15 else if j = 1 then k2.val.testBit 31
      else if j = 2 then k2.val.testBit 47 else false := by
    intro j hj
    have hv : c2.val = (((k2.val >>> 15) &&& 1) ||| ((((k2.val >>> 31) &&& 1) <<< 1) % 2 ^ 64) |||
        ((((k2.val >>> 47) &&& 1) <<< 2) % 2 ^ 64)) % 2 ^ 8 := by
      simp only [c2, UScalar.cast_val_eq, UScalarTy.numBits, UScalar.val_or, UScalar.val_and,
        hb0v, hb1sv, hb1v, hb2sv, hb2v]
      rfl
    rw [hv]; exact pack3_testBit k2.val j hj
  have hbit : ∀ j < 8, (c1 ||| c2s).val.testBit j =
      (c1.val.testBit j || (decide (3 ≤ j) && c2.val.testBit (j - 3))) := by
    intro j hj
    rw [UScalar.val_or, Nat.testBit_or, hc2sv, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    simp only [hj, decide_true, Bool.true_and]
    rfl
  refine ⟨c1 ||| c2s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold act.spend.encode_carries
    simp only [hk1, hk2, ha0, ha1, ha1s, ha2, ha2s, hb0, hb1, hb1s, hb2, hb2s, hc2s,
      lift, bind_ok, c1, c2]
  · rw [hbit 0 (by omega), hc1_bit 0 (by omega)]; simp [hk1b 15 (by omega)]
  · rw [hbit 1 (by omega), hc1_bit 1 (by omega)]; simp [hk1b 31 (by omega)]
  · rw [hbit 2 (by omega), hc1_bit 2 (by omega)]; simp [hk1b 47 (by omega)]
  · rw [hbit 3 (by omega), hc1_bit 3 (by omega), hc2_bit (3 - 3) (by omega)]
    simp [hk2b 15 (by omega)]
  · rw [hbit 4 (by omega), hc1_bit 4 (by omega), hc2_bit (4 - 3) (by omega)]
    simp [hk2b 31 (by omega)]
  · rw [hbit 5 (by omega), hc1_bit 5 (by omega), hc2_bit (5 - 3) (by omega)]
    simp [hk2b 47 (by omega)]
  · rw [hbit 6 (by omega), hc1_bit 6 (by omega), hc2_bit (6 - 3) (by omega)]; simp
  · rw [hbit 7 (by omega), hc1_bit 7 (by omega), hc2_bit (7 - 3) (by omega)]; simp

/-! ### 3. `act.spend.carry_step` -/

/-- For any `QsSemantics inst F` over a characteristic-2 commutative ring `F`,
`act.spend.carry_step` succeeds whenever `E = D + 1`, `2 ≤ E`, `D ≤ S.maxDeg`, `bit < 64`, and
`8 * 88 + bit < S.witLen`, emitting the exact sum-bit difference residual and returning both
majority carry-out wires. -/
theorem carry_step_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    {D : Std.Usize} (E : Std.Usize) {q : Q} (bit : Std.Usize) (d_pub : Std.U64)
    (k1 k2 : voleith.qs.QsBit Mac D)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hE2 : 2 ≤ E.val)
    (hdeg : D.val ≤ S.maxDeg) (hbit : bit.val < 64)
    (hwit : 8 * 88 + bit.val < S.witLen) :
    ∃ next1 next2 q',
      act.spend.carry_step E inst q bit d_pub (k1, k2) = .ok ((next1, next2), q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      let tv := S.wit q (8 * 16 + bit.val)
      let xv := S.wit q (8 * 24 + bit.val)
      let tnv := S.wit q (8 * 88 + bit.val)
      let dv := boolToRing F (d_pub.val.testBit bit.val)
      S.constraints q' = S.constraints q ++
        [(tv + xv + S.bitVal k1) + (tnv + dv + S.bitVal k2)] ∧
      S.bitVal next1 = tv * xv + (tv + xv) * S.bitVal k1 ∧
      S.bitVal next2 = tnv * dv + (tnv + dv) * S.bitVal k2 := by
  have humax := usize_max_ge_u32
  have hm1 : 8#usize * 16#usize = Result.ok 128#usize := usize_mul_eq _ _ _ rfl
  have hm2 : 8#usize * 24#usize = Result.ok 192#usize := usize_mul_eq _ _ _ rfl
  have hm3 : 8#usize * 88#usize = Result.ok 704#usize := usize_mul_eq _ _ _ rfl
  obtain ⟨it, hit, hitv⟩ := usize_add_ok 128#usize bit (by change 128 + bit.val ≤ _; omega)
  obtain ⟨ix, hix, hixv⟩ := usize_add_ok 192#usize bit (by change 192 + bit.val ≤ _; omega)
  obtain ⟨itn, hitn, hitnv⟩ := usize_add_ok 704#usize bit (by change 704 + bit.val ≤ _; omega)
  have hitv' : it.val = 8 * 16 + bit.val := hitv
  have hixv' : ix.val = 8 * 24 + bit.val := hixv
  have hitnv' : itn.val = 8 * 88 + bit.val := hitnv
  obtain ⟨tw, htw, htwv⟩ := S.witness_bit_spec (i := it) hq (by omega)
  obtain ⟨xw, hxw, hxwv⟩ := S.witness_bit_spec (i := ix) hq (by omega)
  obtain ⟨tnw, htnw, htnwv⟩ := S.witness_bit_spec (i := itn) hq (by omega)
  obtain ⟨ds, hds, hdsv, _⟩ :=
    of_wp (UScalar.ShiftRight_spec d_pub bit (by simp only [UScalarTy.numBits]; exact hbit))
  have hdec : decide ((ds &&& 1#u64) = 1#u64) = d_pub.val.testBit bit.val := by
    have hv : (ds &&& 1#u64).val = (d_pub.val.testBit bit.val).toNat := by
      simp only [UScalar.val_and, hdsv]; exact shiftRight_and_one_eq_toNat d_pub.val bit.val
    cases hb : d_pub.val.testBit bit.val
    · rw [decide_eq_false_iff_not, uscalar_eq_one_iff_testBit _ _ rfl _ hv, hb]; decide
    · rw [decide_eq_true_eq, uscalar_eq_one_iff_testBit _ _ rfl _ hv, hb]
  obtain ⟨db, hdb, hdbv⟩ :=
    S.bit_const_spec (D := 1#usize) (b := decide ((ds &&& 1#u64) = 1#u64)) hq
  obtain ⟨p1, hp1, hp1v⟩ := S.bit_add_spec tw xw hq
  obtain ⟨p2, hp2, hp2v⟩ := S.bit_add_spec tnw db hq
  obtain ⟨qb, hqb, hqbv⟩ := S.bit_add_spec p1 p2 hq
  obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_lift_spec D qb hq (by change 1 ≤ D.val; omega)
  obtain ⟨qb2, hqb2, hqb2v⟩ := S.bit_add_spec k1 k2 hq
  obtain ⟨sd, hsd, hsdv⟩ := S.bit_add_spec qb1 qb2 hq
  obtain ⟨qv, hqv, hqvv⟩ := S.bit_to_val_spec sd hq
  obtain ⟨q1, hq1, hinv1, hwit1, hc1⟩ := S.add_constraint_spec qv hq hdeg
  obtain ⟨g1, hg1, hg1v⟩ := S.bit_mul_spec 2#usize tw xw hinv1 (by rfl)
  obtain ⟨qb3, hqb3, hqb3v⟩ := S.bit_lift_spec E g1 hinv1 (by change 2 ≤ E.val; exact hE2)
  obtain ⟨qb4, hqb4, hqb4v⟩ := S.bit_mul_spec E p1 k1 hinv1 (by change E.val = 1 + D.val; omega)
  obtain ⟨n1, hn1, hn1v⟩ := S.bit_add_spec qb3 qb4 hinv1
  obtain ⟨g2, hg2, hg2v⟩ := S.bit_mul_spec 2#usize tnw db hinv1 (by rfl)
  obtain ⟨qb5, hqb5, hqb5v⟩ := S.bit_lift_spec E g2 hinv1 (by change 2 ≤ E.val; exact hE2)
  obtain ⟨qb6, hqb6, hqb6v⟩ := S.bit_mul_spec E p2 k2 hinv1 (by change E.val = 1 + D.val; omega)
  obtain ⟨n2, hn2, hn2v⟩ := S.bit_add_spec qb5 qb6 hinv1
  refine ⟨n1, n2, q1, ?_, hinv1, hwit1, ?_, ?_, ?_⟩
  · unfold act.spend.carry_step
    simp only [uncurry_apply_pair, spend_wit_off_t_eq, spend_wit_off_x_eq,
      spend_wit_off_t_next_eq, hm1, hm2, hm3, hit, hix, hitn, htw, hxw, htnw, hds, hdb, hp1, hp2,
      hqb, hqb1, hqb2, hsd, hqv, hq1, hg1, hqb3, hqb4, hn1, hg2, hqb5, hqb6, hn2, lift, bind_ok]
  · rw [hc1, hqvv, hsdv, hqb1v, hqbv, hqb2v, hp1v, hp2v, htwv, hxwv, htnwv, hdbv,
      hitv', hixv', hitnv', hdec]
    congr 2; ring
  · rw [hn1v, hqb3v, hg1v, hqb4v, hp1v, htwv, hxwv, hitv', hixv']
  · rw [hn2v, hqb5v, hg2v, hqb6v, hp2v, htnwv, hdbv, hitnv', hdec]

/-! ### 4. `act.spend.add_balance_constraints` -/

/-- Forward-indexed (snoc) ripple carry over any commutative ring, keeping unrolled 16-step
proof terms `O(1)` in size. -/
private def rCarryAt {F : Type*} [CommRing F] (a b : ℕ → F) (k0 : F) : ℕ → F
  | 0 => k0
  | n + 1 =>
    let k := rCarryAt a b k0 n
    a n * b n + (a n + b n) * k

private def rSumAt {F : Type*} [CommRing F] (a b : ℕ → F) (k0 : F) (n : ℕ) : F :=
  a n + b n + rCarryAt a b k0 n

private lemma map_rCarryAt {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (a b : ℕ → R) (k0 : R) :
    ∀ n, f (rCarryAt a b k0 n) = rCarryAt (f ∘ a) (f ∘ b) (f k0) n
  | 0 => rfl
  | n + 1 => by
    simp only [rCarryAt, map_add, map_mul, map_rCarryAt f a b k0 n, Function.comp_apply]

private lemma map_rSumAt {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (a b : ℕ → R) (k0 : R) (n : ℕ) :
    f (rSumAt a b k0 n) = rSumAt (f ∘ a) (f ∘ b) (f k0) n := by
  simp only [rSumAt, map_add, map_rCarryAt, Function.comp_apply]

private lemma rCarry_rSum_eq (w : ℕ) (a b : ℕ → ZMod 2) (k0 : ZMod 2) :
    bitsToNat w (fun i => a i.val) + bitsToNat w (fun i => b i.val) + k0.val =
      bitsToNat w (fun i => rSumAt a b k0 i.val) + 2 ^ w * (rCarryAt a b k0 w).val := by
  induction w with
  | zero => simp [rCarryAt]
  | succ w ih =>
    rw [bitsToNat_snoc', bitsToNat_snoc', bitsToNat_snoc']
    simp only [Fin.val_castSucc, Fin.val_last, Nat.pow_succ]
    have hsw : rSumAt a b k0 w = a w + b w + rCarryAt a b k0 w := rfl
    have hcw : rCarryAt a b k0 (w + 1) =
        a w * b w + (a w + b w) * rCarryAt a b k0 w := rfl
    rw [hsw, hcw]
    have hfa : ∀ (u v c : ZMod 2),
        u.val + v.val + c.val = (u + v + c).val + 2 * (u * v + (u + v) * c).val := by
      intro u v c; fin_cases u <;> fin_cases v <;> fin_cases c <;> rfl
    have hmul := congrArg (2 ^ w * ·) (hfa (a w) (b w) (rCarryAt a b k0 w))
    simp only [mul_add, ← mul_assoc] at hmul
    omega

private lemma rCarry_rSum_eq_chain (w : ℕ) (a b : ℕ → ZMod 2) (k0 : ZMod 2) :
    rCarryAt a b k0 w = carryChain w (fun i => a i.val) (fun i => b i.val) k0 ∧
    ∀ i : Fin w, rSumAt a b k0 i.val =
      sumChain w (fun j => a j.val) (fun j => b j.val) k0 i := by
  have heq := (rCarry_rSum_eq w a b k0).symm.trans
    (carry_sum_eq w (fun i => a i.val) (fun i => b i.val) k0)
  have hs1 : bitsToNat w (fun i => rSumAt a b k0 i.val) < 2 ^ w := bitsToNat_lt w _
  have hs2 : bitsToNat w (sumChain w (fun j => a j.val) (fun j => b j.val) k0) < 2 ^ w :=
    bitsToNat_lt w _
  have hmod := congrArg (· % 2 ^ w) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at hmod
  have hdiv : (rCarryAt a b k0 w).val =
      (carryChain w (fun i => a i.val) (fun i => b i.val) k0).val := by
    have hmul : 2 ^ w * (rCarryAt a b k0 w).val =
        2 ^ w * (carryChain w (fun i => a i.val) (fun i => b i.val) k0).val := by omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hmul
  exact ⟨ZMod.val_injective 2 hdiv, congrFun (bitsToNat_injective w hmod)⟩

private def chunkDiff {F : Type*} [CommRing F] (w : ℕ → F) (d : Std.U64)
    (base : ℕ) (k10 k20 : F) (j : ℕ) : F :=
  rSumAt (fun n => w (8 * 16 + (base + n))) (fun n => w (8 * 24 + (base + n))) k10 j +
    rSumAt (fun n => w (8 * 88 + (base + n)))
      (fun n => boolToRing F (d.val.testBit (base + n))) k20 j

private def chunkCarry1 {F : Type*} [CommRing F] (w : ℕ → F) (base : ℕ) (k10 : F) (j : ℕ) : F :=
  rCarryAt (fun n => w (8 * 16 + (base + n))) (fun n => w (8 * 24 + (base + n))) k10 j

private def chunkCarry2 {F : Type*} [CommRing F] (w : ℕ → F) (d : Std.U64)
    (base : ℕ) (k20 : F) (j : ℕ) : F :=
  rCarryAt (fun n => w (8 * 88 + (base + n)))
    (fun n => boolToRing F (d.val.testBit (base + n))) k20 j

private structure ChunkStepInv {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (w0 : ℕ → F) (c0 : List F) (d : Std.U64) (base : ℕ) (k10 k20 : F)
    (j : ℕ) {D : Std.Usize}
    (p : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D) (q : Q) : Prop where
  inv : S.inv q
  wit_eq : S.wit q = w0
  c1_eq : S.bitVal p.1 = chunkCarry1 w0 base k10 j
  c2_eq : S.bitVal p.2 = chunkCarry2 w0 d base k20 j
  cons_eq : S.constraints q = c0 ++ (List.range j).map (chunkDiff w0 d base k10 k20)

private lemma chunk_step_bind {Q Mac F α : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F}
    {w0 : ℕ → F} {c0 : List F} {d : Std.U64} {base : ℕ} {k10 k20 : F}
    {j : ℕ} {D E bit : Std.Usize}
    {p : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D} {q : Q}
    {cont : (voleith.qs.QsBit Mac E × voleith.qs.QsBit Mac E) × Q → Result α}
    {P : α → Prop}
    (hinv : ChunkStepInv S w0 c0 d base k10 k20 j p q)
    (hbit_eq : bit.val = base + j) (hE : E.val = D.val + 1) (hE2 : 2 ≤ E.val)
    (hdeg : D.val ≤ S.maxDeg) (hbit_lt : base + j < 64) (hwit : 8 * 88 + 64 ≤ S.witLen)
    (hcont : ∀ p' q', ChunkStepInv S w0 c0 d base k10 k20 (j + 1) p' q' →
      ∃ r, cont (p', q') = .ok r ∧ P r) :
    ∃ r, (do let x ← act.spend.carry_step E inst q bit d p; cont x) = .ok r ∧ P r := by
  rcases p with ⟨k1, k2⟩
  obtain ⟨n1, n2, q', hstep, hq', hw', hc', hn1, hn2⟩ :=
    carry_step_spec S E bit d k1 k2 hinv.inv hE hE2 hdeg (by omega) (by omega)
  simp only [hstep, bind_tc_ok]
  apply hcont (n1, n2) q'
  refine ⟨hq', hw'.trans hinv.wit_eq, ?_, ?_, ?_⟩
  · dsimp only at hn1 ⊢
    rw [hn1, hinv.wit_eq, hbit_eq, hinv.c1_eq]; rfl
  · dsimp only at hn2 ⊢
    rw [hn2, hinv.wit_eq, hbit_eq, hinv.c2_eq]; rfl
  · rw [hc', hinv.cons_eq, hinv.wit_eq, hbit_eq, hinv.c1_eq, hinv.c2_eq,
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private lemma chunk_add_step_bind {Q Mac F α : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F}
    {w0 : ℕ → F} {c0 : List F} {d : Std.U64} {base offJ : Std.Usize} {k10 k20 : F}
    {j : ℕ} {D E : Std.Usize}
    {p : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D} {q : Q}
    {cont : (voleith.qs.QsBit Mac E × voleith.qs.QsBit Mac E) × Q → Result α}
    {P : α → Prop}
    (hinv : ChunkStepInv S w0 c0 d base.val k10 k20 j p q)
    (hoff : offJ.val = j) (hD : D.val = j + 1) (hE : E.val = j + 2)
    (hdeg : 17 ≤ S.maxDeg) (hbase : base.val + 16 ≤ 64) (hj : j < 16)
    (hwit : 8 * 88 + 64 ≤ S.witLen)
    (hcont : ∀ p' q', ChunkStepInv S w0 c0 d base.val k10 k20 (j + 1) p' q' →
      ∃ r, cont (p', q') = .ok r ∧ P r) :
    ∃ r, (do
      let i ← base + offJ
      let x ← act.spend.carry_step E inst q i d p
      cont x) = .ok r ∧ P r := by
  have humax := usize_max_ge_u32
  obtain ⟨i, hi, hiv⟩ := usize_add_ok base offJ (by omega)
  simp only [hi, bind_tc_ok]
  exact chunk_step_bind hinv (by omega) (by omega) (by omega) (by omega) (by omega) hwit hcont

private def chunkInit1 {F : Type*} [Zero F] (w : ℕ → F) (k : ℕ) : F :=
  if k = 0 then 0 else w (8 * 231 + (k - 1))

private def chunkInit2 {F : Type*} [Zero F] (w : ℕ → F) (k : ℕ) : F :=
  if k = 0 then 0 else w (8 * 231 + 2 + k)

private def chunkConstraints {F : Type*} [CommRing F] (w : ℕ → F) (d : Std.U64) (k : ℕ) : List F :=
  let k10 := chunkInit1 w k
  let k20 := chunkInit2 w k
  let sums := (List.range 16).map (chunkDiff w d (16 * k) k10 k20)
  let c1 := chunkCarry1 w (16 * k) k10 16
  let c2 := chunkCarry2 w d (16 * k) k20 16
  if k < 3 then sums ++ [c1 + w (8 * 231 + k), c2 + w (8 * 231 + 3 + k)]
  else sums ++ [c1 + c2]

private lemma loop0_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    {q : Q} (hq : S.inv q) (hdeg : 1 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen) :
    ∃ q', act.spend.add_balance_constraints_loop0 inst
        { start := 6#usize, «end» := 8#usize } q 1848#usize = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ [S.wit q (8 * 231 + 6), S.wit q (8 * 231 + 7)] := by
  have hstep_one : ∀ (r : core.ops.range.Range Std.Usize) (qs : Q),
      r.start.val < r.«end».val → r.start.val < 8 → S.inv qs →
      ∃ r' qs',
        act.spend.add_balance_constraints_loop0.body inst 1848#usize r qs =
          .ok (.cont (r', qs')) ∧
        r'.start.val = r.start.val + 1 ∧ r'.«end» = r.«end» ∧
        S.inv qs' ∧ S.wit qs' = S.wit qs ∧
        S.constraints qs' = S.constraints qs ++ [S.wit qs (8 * 231 + r.start.val)] := by
    intro r qs hlt h8 hqs
    have humax := usize_max_ge_u32
    obtain ⟨r', hnext, hst, hend⟩ := range_next_some r hlt
    obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok 1848#usize r.start
      (by change 1848 + r.start.val ≤ _; omega)
    have hidxv' : idx.val = 8 * 231 + r.start.val := hidxv
    obtain ⟨pad, hpad, hpadv⟩ := S.witness_bit_spec (i := idx) hqs (by omega)
    obtain ⟨qv, hqv, hqvv⟩ := S.bit_to_val_spec pad hqs
    obtain ⟨qs', hqs', hinv', hw', hc'⟩ := S.add_constraint_spec qv hqs hdeg
    refine ⟨r', qs', ?_, hst, hend, hinv', hw', ?_⟩
    · simp only [act.spend.add_balance_constraints_loop0.body, hnext, bind_ok, uncurry_apply_pair,
        hidx, hpad, hqv, hqs']
    · rw [hc', hqvv, hpadv, hidxv']
  obtain ⟨r1, q1, hb1, hst1, hend1, hi1, hw1, hc1⟩ :=
    hstep_one { start := 6#usize, «end» := 8#usize } q (by decide) (by decide) hq
  have hst1' : r1.start.val = 7 := hst1
  have hend1' : r1.«end».val = 8 := by rw [hend1]; rfl
  obtain ⟨r2, q2, hb2, hst2, hend2, hi2, hw2, hc2⟩ :=
    hstep_one r1 q1 (by omega) (by omega) hi1
  have hdone : act.spend.add_balance_constraints_loop0.body inst 1848#usize r2 q2 =
      .ok (.done q2) := by
    simp only [act.spend.add_balance_constraints_loop0.body,
      range_next_none r2 (by rw [hend2]; omega), bind_ok, uncurry_apply_pair]
  refine ⟨q2, ?_, hi2, hw2.trans hw1, ?_⟩
  · unfold act.spend.add_balance_constraints_loop0
    rw [loop.eq_def]; simp only [hb1, bind_ok]
    rw [loop.eq_def]; simp only [hb2, bind_ok]
    rw [loop.eq_def]; simp only [hdone, bind_ok]
  · rw [hc2, hc1, hw1, hst1', List.append_assoc]; rfl

private lemma loop1_body_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (d : Std.U64) (iter : core.ops.range.Range Std.Usize) (q : Q)
    (hlt : iter.start.val < iter.«end».val) (hk4 : iter.start.val < 4)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen) :
    ∃ iter1 q',
      act.spend.add_balance_constraints_loop1.body inst d 1848#usize iter q =
        .ok (.cont (iter1, q')) ∧
      iter1.start.val = iter.start.val + 1 ∧ iter1.«end» = iter.«end» ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ chunkConstraints (S.wit q) d iter.start.val := by
  have humax := usize_max_ge_u32
  have hwit88 : 8 * 88 + 64 ≤ S.witLen := by omega
  obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
  set chunk := iter.start
  obtain ⟨base, hbase, hbasev⟩ := usize_mul_ok 16#usize chunk
    (by change 16 * chunk.val ≤ _; omega)
  have hbasev' : base.val = 16 * chunk.val := hbasev
  have hbase_le : base.val + 16 ≤ 64 := by omega
  -- Initial carry pair for this chunk
  have hinit : ∃ (p0 : voleith.qs.QsBit Mac 1#usize × voleith.qs.QsBit Mac 1#usize),
      (if chunk = 0#usize then do
          let qb2 ← inst.bit_const 1#usize q false; Result.ok (qb2, qb2)
        else do
          let i ← 1848#usize + chunk
          let i1 ← i - 1#usize
          let qb2 ← inst.witness_bit q i1
          let i2 ← 1848#usize + 2#usize
          let i3 ← i2 + chunk
          let qb3 ← inst.witness_bit q i3
          Result.ok (qb2, qb3)) = .ok p0 ∧
      S.bitVal p0.1 = chunkInit1 (S.wit q) chunk.val ∧
      S.bitVal p0.2 = chunkInit2 (S.wit q) chunk.val := by
    by_cases hc0 : chunk = 0#usize
    · obtain ⟨z, hz, hzv⟩ := S.bit_const_spec (D := 1#usize) (b := false) hq
      refine ⟨(z, z), by simp [hc0, hz], ?_, ?_⟩ <;>
        simp [hc0, hzv, boolToRing, chunkInit1, chunkInit2]
    · have hne : chunk.val ≠ 0 := fun hv => hc0 (UScalar.eq_of_val_eq hv)
      obtain ⟨i, hi, hiv⟩ := usize_add_ok 1848#usize chunk (by change 1848 + chunk.val ≤ _; omega)
      have hiv' : i.val = 8 * 231 + chunk.val := hiv
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok i 1#usize (by change 1 ≤ i.val; omega)
      have hi1v' : i1.val = 8 * 231 + (chunk.val - 1) := by
        change i1.val = i.val - 1 at hi1v; omega
      obtain ⟨qb2, hqb2, hqb2v⟩ := S.witness_bit_spec (i := i1) hq (by omega)
      have hi2 : 1848#usize + 2#usize = Result.ok 1850#usize := usize_add_eq _ _ _ rfl
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok 1850#usize chunk
        (by change 1850 + chunk.val ≤ _; omega)
      have hi3v' : i3.val = 8 * 231 + 2 + chunk.val := hi3v
      obtain ⟨qb3, hqb3, hqb3v⟩ := S.witness_bit_spec (i := i3) hq (by omega)
      refine ⟨(qb2, qb3), ?_, ?_, ?_⟩
      · simp only [hc0, ↓reduceIte, hi, hi1, hqb2, hi2, hi3, hqb3, bind_ok]
      · simp only [hqb2v, hi1v', chunkInit1, hne, ↓reduceIte]
      · simp only [hqb3v, hi3v', chunkInit2, hne, ↓reduceIte]
  obtain ⟨⟨qb, qb1⟩, hinit_eq, hinit1, hinit2⟩ := hinit
  -- Prove the body returns a matching `ControlFlow.cont (iter1, q')`
  suffices h : ∃ r,
      act.spend.add_balance_constraints_loop1.body inst d 1848#usize iter q = .ok r ∧
      ∃ q', r = .cont (iter1, q') ∧ S.inv q' ∧ S.wit q' = S.wit q ∧
        S.constraints q' = S.constraints q ++ chunkConstraints (S.wit q) d chunk.val by
    obtain ⟨_, hr, q', rfl, hi, hw, hc⟩ := h
    exact ⟨iter1, q', hr, hst1, hend1, hi, hw, hc⟩
  unfold act.spend.add_balance_constraints_loop1.body
  simp only [hnext, bind_ok, uncurry_apply_pair, hbase]
  rw [show (if chunk = 0#usize then do
          let qb2 ← inst.bit_const 1#usize q false; Result.ok (qb2, qb2)
        else do
          let i ← 1848#usize + chunk
          let i1 ← i - 1#usize
          let qb2 ← inst.witness_bit q i1
          let i2 ← 1848#usize + 2#usize
          let i3 ← i2 + chunk
          let qb3 ← inst.witness_bit q i3
          Result.ok (qb2, qb3)) = Result.ok (qb, qb1) from hinit_eq]
  simp only [bind_ok, uncurry_apply_pair]
  have h0 : ChunkStepInv S (S.wit q) (S.constraints q) d base.val
      (chunkInit1 (S.wit q) chunk.val) (chunkInit2 (S.wit q) chunk.val) 0 (qb, qb1) q :=
    ⟨hq, rfl, hinit1, hinit2, by simp⟩
  apply chunk_step_bind h0 (by omega) (by decide) (by decide) (by change 1 ≤ _; omega)
    (by omega) hwit88; intro p1 q1 h1
  apply chunk_add_step_bind h1 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p2 q2 h2
  apply chunk_add_step_bind h2 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p3 q3 h3
  apply chunk_add_step_bind h3 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p4 q4 h4
  apply chunk_add_step_bind h4 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p5 q5 h5
  apply chunk_add_step_bind h5 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p6 q6 h6
  apply chunk_add_step_bind h6 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p7 q7 h7
  apply chunk_add_step_bind h7 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p8 q8 h8
  apply chunk_add_step_bind h8 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p9 q9 h9
  apply chunk_add_step_bind h9 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p10 q10 h10
  apply chunk_add_step_bind h10 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p11 q11 h11
  apply chunk_add_step_bind h11 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p12 q12 h12
  apply chunk_add_step_bind h12 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p13 q13 h13
  apply chunk_add_step_bind h13 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p14 q14 h14
  apply chunk_add_step_bind h14 rfl rfl rfl hdeg hbase_le (by omega) hwit88; intro p15 q15 h15
  apply chunk_add_step_bind h15 rfl rfl rfl hdeg hbase_le (by omega) hwit88
  rintro ⟨k15, k21⟩ q16 h16
  simp only [uncurry_apply_pair]
  by_cases hc3 : chunk < 3#usize
  · have hc3v : chunk.val < 3 := by simpa [UScalar.lt_equiv] using hc3
    obtain ⟨i15, hi15, hi15v⟩ := usize_add_ok 1848#usize chunk
      (by change 1848 + chunk.val ≤ _; omega)
    have hi15v' : i15.val = 8 * 231 + chunk.val := hi15v
    obtain ⟨c1, hc1, hc1v⟩ := S.witness_bit_spec (i := i15) h16.inv (by omega)
    have hi16 : 1848#usize + 3#usize = Result.ok 1851#usize := usize_add_eq _ _ _ rfl
    obtain ⟨i17, hi17, hi17v⟩ := usize_add_ok 1851#usize chunk
      (by change 1851 + chunk.val ≤ _; omega)
    have hi17v' : i17.val = 8 * 231 + 3 + chunk.val := hi17v
    obtain ⟨c2, hc2, hc2v⟩ := S.witness_bit_spec (i := i17) h16.inv (by omega)
    obtain ⟨l1, hl1, hl1v⟩ := S.bit_lift_spec 17#usize c1 h16.inv (by decide)
    obtain ⟨s1, hs1, hs1v⟩ := S.bit_add_spec k15 l1 h16.inv
    obtain ⟨v1, hv1, hv1v⟩ := S.bit_to_val_spec s1 h16.inv
    obtain ⟨q17, hq17, hi17', hw17, hcon17⟩ := S.add_constraint_spec v1 h16.inv hdeg
    obtain ⟨l2, hl2, hl2v⟩ := S.bit_lift_spec 17#usize c2 hi17' (by decide)
    obtain ⟨s2, hs2, hs2v⟩ := S.bit_add_spec k21 l2 hi17'
    obtain ⟨v2, hv2, hv2v⟩ := S.bit_to_val_spec s2 hi17'
    obtain ⟨q18, hq18, hi18', hw18, hcon18⟩ := S.add_constraint_spec v2 hi17' hdeg
    refine ⟨.cont (iter1, q18), ?_, q18, rfl, hi18',
      hw18.trans (hw17.trans h16.wit_eq), ?_⟩
    · simp only [hc3, ↓reduceIte, hi15, hc1, hi16, hi17, hc2, hl1, hs1, hv1, hq17,
        hl2, hs2, hv2, hq18, bind_ok]
    · rw [hcon18, hcon17, h16.cons_eq, hv1v, hs1v, hl1v, hc1v, hv2v, hs2v, hl2v, hc2v,
        h16.c1_eq, h16.c2_eq, h16.wit_eq, hi15v', hi17v', hbasev']
      simp only [chunkConstraints, hc3v, ↓reduceIte, List.append_assoc, List.singleton_append]
  · have hc3v : ¬ chunk.val < 3 := by
      intro h; exact hc3 (by simpa [UScalar.lt_equiv] using h)
    obtain ⟨s1, hs1, hs1v⟩ := S.bit_add_spec k15 k21 h16.inv
    obtain ⟨v1, hv1, hv1v⟩ := S.bit_to_val_spec s1 h16.inv
    obtain ⟨q17, hq17, hi17', hw17, hcon17⟩ := S.add_constraint_spec v1 h16.inv hdeg
    refine ⟨.cont (iter1, q17), ?_, q17, rfl, hi17', hw17.trans h16.wit_eq, ?_⟩
    · simp only [hc3, ↓reduceIte, hs1, hv1, hq17, bind_ok]
    · rw [hcon17, h16.cons_eq, hv1v, hs1v, h16.c1_eq, h16.c2_eq, hbasev']
      simp only [chunkConstraints, hc3v, ↓reduceIte, List.append_assoc]

private def allBalanceConstraints {F : Type*} [CommRing F] (w : ℕ → F) (d : Std.U64) : List F :=
  [w (8 * 231 + 6), w (8 * 231 + 7)] ++
    chunkConstraints w d 0 ++ chunkConstraints w d 1 ++
    chunkConstraints w d 2 ++ chunkConstraints w d 3

private lemma add_balance_constraints_raw {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (d : Std.U64)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen) :
    ∃ q', act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ allBalanceConstraints (S.wit q) d := by
  have hmul : 8#usize * 231#usize = Result.ok 1848#usize := usize_mul_eq _ _ _ rfl
  obtain ⟨q0, hq0, hi0, hw0, hc0⟩ := loop0_spec S hq (by omega) hwit
  obtain ⟨r1, q1, hb0, hs1, he1, hi1, hw1, hc1⟩ :=
    loop1_body_spec S d { start := 0#usize, «end» := 4#usize } q0 (by decide) (by decide)
      hi0 hdeg hwit
  have hs1' : r1.start.val = 1 := hs1
  have he1' : r1.«end».val = 4 := by rw [he1]; rfl
  obtain ⟨r2, q2, hb1, hs2, he2, hi2, hw2, hc2⟩ :=
    loop1_body_spec S d r1 q1 (by omega) (by omega) hi1 hdeg hwit
  have hs2' : r2.start.val = 2 := by omega
  have he2' : r2.«end».val = 4 := by rw [he2]; exact he1'
  obtain ⟨r3, q3, hb2, hs3, he3, hi3, hw3, hc3⟩ :=
    loop1_body_spec S d r2 q2 (by omega) (by omega) hi2 hdeg hwit
  have hs3' : r3.start.val = 3 := by omega
  have he3' : r3.«end».val = 4 := by rw [he3]; exact he2'
  obtain ⟨r4, q4, hb3, hs4, he4, hi4, hw4, hc4⟩ :=
    loop1_body_spec S d r3 q3 (by omega) (by omega) hi3 hdeg hwit
  have hdone : act.spend.add_balance_constraints_loop1.body inst d 1848#usize r4 q4 =
      .ok (.done q4) := by
    simp only [act.spend.add_balance_constraints_loop1.body,
      range_next_none r4 (by rw [he4]; omega), bind_ok, uncurry_apply_pair]
  refine ⟨q4, ?_, hi4, by rw [hw4, hw3, hw2, hw1, hw0], ?_⟩
  · unfold act.spend.add_balance_constraints
    simp only [spend_wit_off_carries_eq, hmul, hq0, bind_ok]
    unfold act.spend.add_balance_constraints_loop1
    rw [loop.eq_def]; simp only [hb0, bind_ok]
    rw [loop.eq_def]; simp only [hb1, bind_ok]
    rw [loop.eq_def]; simp only [hb2, bind_ok]
    rw [loop.eq_def]; simp only [hb3, bind_ok]
    rw [loop.eq_def]; simp only [hdone, bind_ok]
  · rw [hc4, hc3, hc2, hc1, hc0, hw3, hw2, hw1, hw0, hs1', hs2', hs3']
    simp only [allBalanceConstraints, List.append_assoc]
    rfl

private lemma allBalanceConstraints_zmod2_iff (w : ℕ → ZMod 2) (d : Std.U64) :
    (∀ c ∈ allBalanceConstraints w d, c = 0) ↔
      sparseBalanceConstraints (spendWitT w) (spendWitX w) (spendWitTNext w)
        (u64ToBits d) (spendWitCarries w) := by
  rw [sparseBalanceConstraints_iff_chunks]
  dsimp only
  have hchunk_eq (k : Fin 4) (k10 k20 : ZMod 2) :
      (chunkCarry1 w (16 * k.val) k10 16 =
        carryChain 16 (fun i : Fin 16 => spendWitT w ⟨i.val + 16 * k.val, by omega⟩)
          (fun i : Fin 16 => spendWitX w ⟨i.val + 16 * k.val, by omega⟩) k10) ∧
      (chunkCarry2 w d (16 * k.val) k20 16 =
        carryChain 16 (fun i : Fin 16 => spendWitTNext w ⟨i.val + 16 * k.val, by omega⟩)
          (fun i : Fin 16 => u64ToBits d ⟨i.val + 16 * k.val, by omega⟩) k20) ∧
      ((∀ c ∈ (List.range 16).map (chunkDiff w d (16 * k.val) k10 k20), c = 0) ↔
        ∀ i : Fin 16,
          sumChain 16 (fun j : Fin 16 => spendWitT w ⟨j.val + 16 * k.val, by omega⟩)
            (fun j : Fin 16 => spendWitX w ⟨j.val + 16 * k.val, by omega⟩) k10 i +
          sumChain 16 (fun j : Fin 16 => spendWitTNext w ⟨j.val + 16 * k.val, by omega⟩)
            (fun j : Fin 16 => u64ToBits d ⟨j.val + 16 * k.val, by omega⟩) k20 i = 0) := by
    have h1 := rCarry_rSum_eq_chain 16 (fun n => w (8 * 16 + (16 * k.val + n)))
      (fun n => w (8 * 24 + (16 * k.val + n))) k10
    have h2 := rCarry_rSum_eq_chain 16 (fun n => w (8 * 88 + (16 * k.val + n)))
      (fun n => boolToRing (ZMod 2) (d.val.testBit (16 * k.val + n))) k20
    have ht : (fun i : Fin 16 => w (8 * 16 + (16 * k.val + i.val))) =
        (fun i : Fin 16 => spendWitT w ⟨i.val + 16 * k.val, by omega⟩) := by
      funext i; simp only [spendWitT, Nat.add_comm i.val]
    have hx : (fun i : Fin 16 => w (8 * 24 + (16 * k.val + i.val))) =
        (fun i : Fin 16 => spendWitX w ⟨i.val + 16 * k.val, by omega⟩) := by
      funext i; simp only [spendWitX, Nat.add_comm i.val]
    have htn : (fun i : Fin 16 => w (8 * 88 + (16 * k.val + i.val))) =
        (fun i : Fin 16 => spendWitTNext w ⟨i.val + 16 * k.val, by omega⟩) := by
      funext i; simp only [spendWitTNext, Nat.add_comm i.val]
    have hd : (fun i : Fin 16 => boolToRing (ZMod 2) (d.val.testBit (16 * k.val + i.val))) =
        (fun i : Fin 16 => u64ToBits d ⟨i.val + 16 * k.val, by omega⟩) := by
      funext i; simp only [boolToRing, u64ToBits, Nat.add_comm i.val]
    rw [ht, hx] at h1; rw [htn, hd] at h2
    refine ⟨h1.1, h2.1, ?_⟩
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, chunkDiff]
    exact ⟨fun hf i => by rw [← h1.2 i, ← h2.2 i]; exact hf i.val i.isLt,
      fun hf j hj => by rw [h1.2 ⟨j, hj⟩, h2.2 ⟨j, hj⟩]; exact hf ⟨j, hj⟩⟩
  have hc0 := hchunk_eq 0 0 0
  have hc1 := hchunk_eq 1 (w (8 * 231 + 0)) (w (8 * 231 + 3))
  have hc2 := hchunk_eq 2 (w (8 * 231 + 1)) (w (8 * 231 + 4))
  have hc3 := hchunk_eq 3 (w (8 * 231 + 2)) (w (8 * 231 + 5))
  conv_lhs =>
    simp only [allBalanceConstraints, chunkConstraints, chunkInit1, chunkInit2,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      or_imp, forall_and, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega,
      show (2 : ℕ) < 3 by omega, show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 0 by omega,
      Nat.add_zero, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul,
    Nat.add_zero] at hc0 hc1 hc2 hc3
  constructor
  · rintro ⟨⟨⟨⟨⟨hp6, hp7⟩, hs0, e01, e02⟩, hs1, e11, e12⟩, hs2, e21, e22⟩, hs3, etop⟩
    refine ⟨hp6, hp7, fun k => ?_, fun k => ?_, ?_⟩
    · fin_cases k
      · exact hc0.2.2.mp hs0
      · exact hc1.2.2.mp hs1
      · exact hc2.2.2.mp hs2
      · exact hc3.2.2.mp hs3
    · fin_cases k
      · exact ⟨hc0.1 ▸ e01, hc0.2.1 ▸ e02⟩
      · exact ⟨hc1.1 ▸ e11, hc1.2.1 ▸ e12⟩
      · exact ⟨hc2.1 ▸ e21, hc2.2.1 ▸ e22⟩
    · exact hc3.1 ▸ hc3.2.1 ▸ etop
  · rintro ⟨hp6, hp7, hs, he, etop⟩
    exact ⟨⟨⟨⟨⟨hp6, hp7⟩, hc0.2.2.mpr (hs 0), hc0.1.symm ▸ (he 0).1, hc0.2.1.symm ▸ (he 0).2⟩,
      hc1.2.2.mpr (hs 1), hc1.1.symm ▸ (he 1).1, hc1.2.1.symm ▸ (he 1).2⟩,
      hc2.2.2.mpr (hs 2), hc2.1.symm ▸ (he 2).1, hc2.2.1.symm ▸ (he 2).2⟩,
      hc3.2.2.mpr (hs 3), hc3.1.symm ▸ hc3.2.1.symm ▸ etop⟩

private lemma rCarryAt_congr {F : Type*} [CommRing F] {a1 a2 b1 b2 : ℕ → F} {k1 k2 : F}
    (hk : k1 = k2) (n : ℕ) (ha : ∀ j < n, a1 j = a2 j) (hb : ∀ j < n, b1 j = b2 j) :
    rCarryAt a1 b1 k1 n = rCarryAt a2 b2 k2 n := by
  induction n with
  | zero => exact hk
  | succ n ih =>
    simp only [rCarryAt, ha n (by omega), hb n (by omega),
      ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]

private lemma rSumAt_congr {F : Type*} [CommRing F] {a1 a2 b1 b2 : ℕ → F} {k1 k2 : F}
    (hk : k1 = k2) (n : ℕ) (ha : ∀ j ≤ n, a1 j = a2 j) (hb : ∀ j ≤ n, b1 j = b2 j) :
    rSumAt a1 b1 k1 n = rSumAt a2 b2 k2 n := by
  simp only [rSumAt, ha n le_rfl, hb n le_rfl,
    rCarryAt_congr hk n (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))]

private lemma castHom_zmod2_eq_zero_iff {F : Type*} [Ring F] [CharP F 2] (z : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F z = 0 ↔ z = 0 := by
  have hz : z = 0 ∨ z = 1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hz with rfl | rfl
  · simp [map_zero]
  · rw [map_one]
    refine ⟨fun h => ?_, fun h => (one_ne_zero h).elim⟩
    have hd : (2 : ℕ) ∣ 1 := (CharP.cast_eq_zero_iff F 2 1).mp (by simpa using h)
    omega

private lemma map_boolToRing {F : Type*} [Ring F] [CharP F 2] (b : Bool) :
    ZMod.castHom (dvd_refl 2) F (boolToRing (ZMod 2) b) = boolToRing F b := by
  cases b <;> simp [boolToRing]

private def packSpendWit (t x tNext : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) : ℕ → ZMod 2 :=
  fun i =>
    if ht : 8 * 16 ≤ i ∧ i < 8 * 16 + 64 then t ⟨i - 8 * 16, by omega⟩
    else if hx : 8 * 24 ≤ i ∧ i < 8 * 24 + 64 then x ⟨i - 8 * 24, by omega⟩
    else if htn : 8 * 88 ≤ i ∧ i < 8 * 88 + 64 then tNext ⟨i - 8 * 88, by omega⟩
    else if hcb : 8 * 231 ≤ i ∧ i < 8 * 231 + 8 then cb ⟨i - 8 * 231, by omega⟩
    else 0

private lemma packSpendWit_slices (t x tNext : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) :
    spendWitT (packSpendWit t x tNext cb) = t ∧
    spendWitX (packSpendWit t x tNext cb) = x ∧
    spendWitTNext (packSpendWit t x tNext cb) = tNext ∧
    spendWitCarries (packSpendWit t x tNext cb) = cb := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp only [spendWitT, packSpendWit]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg t (Fin.ext (Nat.add_sub_cancel_left _ _))
  · simp only [spendWitX, packSpendWit]
    rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg x (Fin.ext (Nat.add_sub_cancel_left _ _))
  · simp only [spendWitTNext, packSpendWit]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg tNext (Fin.ext (Nat.add_sub_cancel_left _ _))
  · simp only [spendWitCarries, packSpendWit]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg cb (Fin.ext (Nat.add_sub_cancel_left _ _))

private lemma allBalanceConstraints_map {F : Type*} [CommRing F] [CharP F 2]
    (w : ℕ → F) (w0 : ℕ → ZMod 2) (d : Std.U64)
    (ht : ∀ i < 64, w (8 * 16 + i) = ZMod.castHom (dvd_refl 2) F (w0 (8 * 16 + i)))
    (hx : ∀ i < 64, w (8 * 24 + i) = ZMod.castHom (dvd_refl 2) F (w0 (8 * 24 + i)))
    (htn : ∀ i < 64, w (8 * 88 + i) = ZMod.castHom (dvd_refl 2) F (w0 (8 * 88 + i)))
    (hcb : ∀ i < 8, w (8 * 231 + i) = ZMod.castHom (dvd_refl 2) F (w0 (8 * 231 + i))) :
    allBalanceConstraints w d =
      (allBalanceConstraints w0 d).map (ZMod.castHom (dvd_refl 2) F) := by
  set f : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  have hchunk : ∀ k < 4, chunkConstraints w d k = (chunkConstraints w0 d k).map f := by
    intro k hk
    have hi1 : chunkInit1 w k = f (chunkInit1 w0 k) := by
      simp only [chunkInit1]; by_cases h : k = 0
      · simp [h]
      · simp only [h, ↓reduceIte]; exact hcb (k - 1) (by omega)
    have hi2 : chunkInit2 w k = f (chunkInit2 w0 k) := by
      simp only [chunkInit2]; by_cases h : k = 0
      · simp [h]
      · simp only [h, ↓reduceIte, Nat.add_assoc]; exact hcb (2 + k) (by omega)
    have hcc1 : chunkCarry1 w (16 * k) (chunkInit1 w k) 16 =
        f (chunkCarry1 w0 (16 * k) (chunkInit1 w0 k) 16) := by
      simp only [chunkCarry1, map_rCarryAt]
      exact rCarryAt_congr hi1 16 (fun j hj => ht _ (by omega)) (fun j hj => hx _ (by omega))
    have hcc2 : chunkCarry2 w d (16 * k) (chunkInit2 w k) 16 =
        f (chunkCarry2 w0 d (16 * k) (chunkInit2 w0 k) 16) := by
      simp only [chunkCarry2, map_rCarryAt]
      exact rCarryAt_congr hi2 16 (fun j hj => htn _ (by omega))
        (fun j _ => (map_boolToRing _).symm)
    have hsums : (List.range 16).map (chunkDiff w d (16 * k) (chunkInit1 w k) (chunkInit2 w k)) =
        ((List.range 16).map
          (chunkDiff w0 d (16 * k) (chunkInit1 w0 k) (chunkInit2 w0 k))).map f := by
      rw [List.map_map]
      apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, chunkDiff, map_add, map_rSumAt]
      congr 1
      · exact rSumAt_congr hi1 j (fun m hm => ht _ (by omega)) (fun m hm => hx _ (by omega))
      · exact rSumAt_congr hi2 j (fun m hm => htn _ (by omega))
          (fun m _ => (map_boolToRing _).symm)
    simp only [chunkConstraints]
    by_cases h3 : k < 3
    · simp only [h3, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, map_add,
        hsums, hcc1, hcc2, hcb k (by omega), Nat.add_assoc, hcb (3 + k) (by omega)]
    · simp only [h3, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, map_add,
        hsums, hcc1, hcc2]
  simp only [allBalanceConstraints, List.map_append, List.map_cons, List.map_nil,
    hcb 6 (by omega), hcb 7 (by omega), hchunk 0 (by omega), hchunk 1 (by omega),
    hchunk 2 (by omega), hchunk 3 (by omega)]

/-- Exact specification of `act.spend.add_balance_constraints` over any characteristic-2
commutative ring `F` when the `t`, `x`, `t_next`, and carry-byte witness slots are embedded
`ZMod 2` bits (via `ZMod.castHom (dvd_refl 2) F`). -/
theorem add_balance_constraints_charTwo_iff {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (d : Std.U64)
    (t x tNext : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen)
    (ht : ∀ i, spendWitT (S.wit q) i = ZMod.castHom (dvd_refl 2) F (t i))
    (hx : ∀ i, spendWitX (S.wit q) i = ZMod.castHom (dvd_refl 2) F (x i))
    (htn : ∀ i, spendWitTNext (S.wit q) i = ZMod.castHom (dvd_refl 2) F (tNext i))
    (hcb : ∀ i, spendWitCarries (S.wit q) i = ZMod.castHom (dvd_refl 2) F (cb i)) :
    ∃ q' cs, act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔ sparseBalanceConstraints t x tNext (u64ToBits d) cb) ∧
      ((∀ c ∈ cs, c = 0) ↔
        bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tNext + d.val ∧
          cb = encodeCarries t x tNext (u64ToBits d)) := by
  obtain ⟨q', hq', hinv', hwit', hcons'⟩ := add_balance_constraints_raw S d hq hdeg hwit
  set w0 := packSpendWit t x tNext cb
  obtain ⟨hst, hsx, hstn, hscb⟩ := packSpendWit_slices t x tNext cb
  have hmap : allBalanceConstraints (S.wit q) d =
      (allBalanceConstraints w0 d).map (ZMod.castHom (dvd_refl 2) F) :=
    allBalanceConstraints_map (S.wit q) w0 d
      (fun i hi => by have h := ht ⟨i, hi⟩; rw [← hst] at h; exact h)
      (fun i hi => by have h := hx ⟨i, hi⟩; rw [← hsx] at h; exact h)
      (fun i hi => by have h := htn ⟨i, hi⟩; rw [← hstn] at h; exact h)
      (fun i hi => by have h := hcb ⟨i, hi⟩; rw [← hscb] at h; exact h)
  have hiff1 : (∀ c ∈ allBalanceConstraints (S.wit q) d, c = 0) ↔
      sparseBalanceConstraints t x tNext (u64ToBits d) cb := by
    rw [hmap]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      castHom_zmod2_eq_zero_iff]
    rw [allBalanceConstraints_zmod2_iff, hst, hsx, hstn, hscb]
  have hiff2 : (∀ c ∈ allBalanceConstraints (S.wit q) d, c = 0) ↔
      bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tNext + d.val ∧
        cb = encodeCarries t x tNext (u64ToBits d) := by
    rw [hiff1, sparseBalanceConstraints_iff, bitsToNat_u64ToBits]
  exact ⟨q', allBalanceConstraints (S.wit q) d, hq', hinv', hwit', hcons', hiff1, hiff2⟩

/-- Over any characteristic-2 field `F`, once the `t`, `x`, `t_next`, and carry-byte witness bits
satisfy `bitConstraint`, `act.spend.add_balance_constraints` succeeds and its emitted constraints
vanish iff the decoded `ZMod 2` bit vectors satisfy `sparseBalanceConstraints` (equivalently, exact
65-bit `ℕ` balance conservation and `cb = encodeCarries`). -/
theorem add_balance_constraints_of_bitConstraint {Q Mac F : Type} [Field F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (d : Std.U64)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen)
    (ht : ∀ i, bitConstraint (spendWitT (S.wit q) i))
    (hx : ∀ i, bitConstraint (spendWitX (S.wit q) i))
    (htn : ∀ i, bitConstraint (spendWitTNext (S.wit q) i))
    (hcb : ∀ i, bitConstraint (spendWitCarries (S.wit q) i)) :
    ∃ (t x tNext : Fin 64 → ZMod 2) (cb : Fin 8 → ZMod 2) (q' : Q) (cs : List F),
      (∀ i, spendWitT (S.wit q) i = ZMod.castHom (dvd_refl 2) F (t i)) ∧
      (∀ i, spendWitX (S.wit q) i = ZMod.castHom (dvd_refl 2) F (x i)) ∧
      (∀ i, spendWitTNext (S.wit q) i = ZMod.castHom (dvd_refl 2) F (tNext i)) ∧
      (∀ i, spendWitCarries (S.wit q) i = ZMod.castHom (dvd_refl 2) F (cb i)) ∧
      act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔
        bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 tNext + d.val ∧
          cb = encodeCarries t x tNext (u64ToBits d)) := by
  have liftBit : ∀ {v : F}, bitConstraint v → ∃ z : ZMod 2, v = ZMod.castHom (dvd_refl 2) F z := by
    intro v hv
    rcases (bitConstraint_iff v).mp hv with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  choose t ht' using fun i => liftBit (ht i)
  choose x hx' using fun i => liftBit (hx i)
  choose tNext htn' using fun i => liftBit (htn i)
  choose cb hcb' using fun i => liftBit (hcb i)
  obtain ⟨q', cs, hq', hi', hw', hc', _, hiff⟩ :=
    add_balance_constraints_charTwo_iff S d t x tNext cb hq hdeg hwit ht' hx' htn' hcb'
  exact ⟨t, x, tNext, cb, q', cs, ht', hx', htn', hcb', hq', hi', hw', hc', hiff⟩

/-- `act.spend.add_balance_constraints` over `ZMod 2` succeeds (for `17 ≤ S.maxDeg` and
`8 * (231 + 1) ≤ S.witLen`), preserves `S.inv` and `S.wit`, and appends constraints `cs` that are
all zero iff `sparseBalanceConstraints` holds on the witness slices. -/
theorem add_balance_constraints_spec {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q} (d : Std.U64)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen) :
    ∃ q' cs, act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔
        sparseBalanceConstraints (spendWitT (S.wit q)) (spendWitX (S.wit q))
          (spendWitTNext (S.wit q)) (u64ToBits d) (spendWitCarries (S.wit q))) := by
  obtain ⟨q', hq', hi', hw', hc'⟩ := add_balance_constraints_raw S d hq hdeg hwit
  exact ⟨q', allBalanceConstraints (S.wit q) d, hq', hi', hw', hc',
    allBalanceConstraints_zmod2_iff (S.wit q) d⟩

/-- Exact 65-bit `ℕ` balance equivalence for `act.spend.add_balance_constraints` over `ZMod 2`:
the appended constraints are all zero iff `sparseBalanceConstraints` holds, equivalently iff
`bitsToNat 64 t + bitsToNat 64 x = bitsToNat 64 t_next + d.val` in `ℕ` and the carry byte equals
`encodeCarries`. -/
theorem add_balance_constraints_iff {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q} (d : Std.U64)
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen) :
    ∃ q' cs, act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔
        bitsToNat 64 (spendWitT (S.wit q)) + bitsToNat 64 (spendWitX (S.wit q)) =
          bitsToNat 64 (spendWitTNext (S.wit q)) + d.val ∧
        spendWitCarries (S.wit q) =
          encodeCarries (spendWitT (S.wit q)) (spendWitX (S.wit q))
            (spendWitTNext (S.wit q)) (u64ToBits d)) := by
  obtain ⟨q', cs, hq', hi', hw', hc', hiff⟩ :=
    add_balance_constraints_spec S d hq hdeg hwit
  exact ⟨q', cs, hq', hi', hw', hc',
    hiff.trans (by rw [sparseBalanceConstraints_iff, bitsToNat_u64ToBits])⟩

private lemma u64_chunk_carry_sum (a b : Std.U64) (m : ℕ) (hm : m + 16 ≤ 64) :
    let sa : Fin 16 → ZMod 2 := fun i => u64ToBits a ⟨i.val + m, by omega⟩
    let sb : Fin 16 → ZMod 2 := fun i => u64ToBits b ⟨i.val + m, by omega⟩
    let cin : ZMod 2 := boolToRing (ZMod 2) (decide (2 ^ m ≤ a.val % 2 ^ m + b.val % 2 ^ m))
    carryChain 16 sa sb cin =
      boolToRing (ZMod 2) (decide (2 ^ (m + 16) ≤ a.val % 2 ^ (m + 16) + b.val % 2 ^ (m + 16))) ∧
    bitsToNat 16 (sumChain 16 sa sb cin) = (a.val + b.val) / 2 ^ m % 2 ^ 16 := by
  intro sa sb cin
  have hsa : bitsToNat 16 sa = a.val / 2 ^ m % 2 ^ 16 := bitsToNat_testBit_slice 16 m a.val
  have hsb : bitsToNat 16 sb = b.val / 2 ^ m % 2 ^ 16 := bitsToNat_testBit_slice 16 m b.val
  have hcin : cin.val = (a.val % 2 ^ m + b.val % 2 ^ m) / 2 ^ m := by
    have ha := Nat.mod_lt a.val (Nat.two_pow_pos m)
    have hb := Nat.mod_lt b.val (Nat.two_pow_pos m)
    by_cases h : 2 ^ m ≤ a.val % 2 ^ m + b.val % 2 ^ m
    · simp only [cin, boolToRing, h, decide_true, ↓reduceIte]
      change (1 : ℕ) = (a.val % 2 ^ m + b.val % 2 ^ m) / 2 ^ m
      exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · simp only [cin, boolToRing, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.div_eq_of_lt (by omega)).symm
  have hsplit : ∀ v : ℕ, v % 2 ^ (m + 16) = v % 2 ^ m + 2 ^ m * (v / 2 ^ m % 2 ^ 16) := by
    intro v
    rw [Nat.pow_add]
    have h1 := Nat.div_add_mod v (2 ^ m)
    have h2 := Nat.div_add_mod (v / 2 ^ m) (2 ^ 16)
    have hv : v = (v % 2 ^ m + 2 ^ m * (v / 2 ^ m % 2 ^ 16)) +
        2 ^ m * 2 ^ 16 * (v / 2 ^ m / 2 ^ 16) := by
      calc v = 2 ^ m * (v / 2 ^ m) + v % 2 ^ m := h1.symm
        _ = 2 ^ m * (2 ^ 16 * (v / 2 ^ m / 2 ^ 16) + v / 2 ^ m % 2 ^ 16) + v % 2 ^ m := by rw [h2]
        _ = _ := by ring
    have hlt : v % 2 ^ m + 2 ^ m * (v / 2 ^ m % 2 ^ 16) < 2 ^ m * 2 ^ 16 := by
      have hm1 : v % 2 ^ m < 2 ^ m := Nat.mod_lt v (Nat.two_pow_pos m)
      have hm2 : v / 2 ^ m % 2 ^ 16 + 1 ≤ 2 ^ 16 := Nat.mod_lt _ (by omega)
      have hmul : 2 ^ m * (v / 2 ^ m % 2 ^ 16 + 1) ≤ 2 ^ m * 2 ^ 16 :=
        Nat.mul_le_mul_left (2 ^ m) hm2
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    conv_lhs => rw [hv]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have htot : (a.val % 2 ^ (m + 16) + b.val % 2 ^ (m + 16)) / 2 ^ m =
      bitsToNat 16 sa + bitsToNat 16 sb + cin.val := by
    rw [hsplit a.val, hsplit b.val, hsa, hsb, hcin]
    have : a.val % 2 ^ m + 2 ^ m * (a.val / 2 ^ m % 2 ^ 16) +
        (b.val % 2 ^ m + 2 ^ m * (b.val / 2 ^ m % 2 ^ 16)) =
        (a.val % 2 ^ m + b.val % 2 ^ m) +
          2 ^ m * (a.val / 2 ^ m % 2 ^ 16 + b.val / 2 ^ m % 2 ^ 16) := by ring
    rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]; omega
  constructor
  · rw [carryChain_eq_decide, ← htot]
    refine congrArg (boolToRing (ZMod 2)) (decide_eq_decide.mpr ?_)
    rw [Nat.pow_add, Nat.le_div_iff_mul_le (Nat.two_pow_pos m), mul_comm]
  · have hcs := carry_sum_eq 16 sa sb cin
    have hs_lt : bitsToNat 16 (sumChain 16 sa sb cin) < 2 ^ 16 := bitsToNat_lt 16 _
    have hmod_cs : bitsToNat 16 (sumChain 16 sa sb cin) =
        (bitsToNat 16 sa + bitsToNat 16 sb + cin.val) % 2 ^ 16 := by
      rw [hcs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
    rw [hmod_cs, hsa, hsb, hcin]
    have hab : (a.val + b.val) / 2 ^ m =
        (a.val % 2 ^ m + b.val % 2 ^ m) / 2 ^ m + (a.val / 2 ^ m + b.val / 2 ^ m) := by
      have h1 := Nat.div_add_mod a.val (2 ^ m)
      have h2 := Nat.div_add_mod b.val (2 ^ m)
      have : a.val + b.val = (a.val % 2 ^ m + b.val % 2 ^ m) +
          2 ^ m * (a.val / 2 ^ m + b.val / 2 ^ m) := by rw [Nat.mul_add]; omega
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m)]
    rw [hab]; omega

/-- Honest completeness of `act.spend.encode_carries` with respect to `sparseBalanceConstraints`:
whenever `t.val + x.val = t_next.val + d.val` in `ℕ`, the byte returned by
`act.spend.encode_carries t x t_next d` satisfies `sparseBalanceConstraints` (and therefore equals
`encodeCarries`). -/
theorem encode_carries_satisfies_sparseBalance (t x t_next d : Std.U64) {byte : Std.U8}
    (hbal : t.val + x.val = t_next.val + d.val)
    (henc : act.spend.encode_carries t x t_next d = .ok byte) :
    sparseBalanceConstraints (u64ToBits t) (u64ToBits x) (u64ToBits t_next) (u64ToBits d)
      (u8ToBits byte) := by
  obtain ⟨b', hb', hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := encode_carries_spec t x t_next d
  have : byte = b' := result_ok_inj (henc.symm.trans hb')
  subst this
  have hzero (a b : Std.U64) :
      boolToRing (ZMod 2) (decide (2 ^ 0 ≤ a.val % 2 ^ 0 + b.val % 2 ^ 0)) = 0 := by
    simp [boolToRing, Nat.mod_one]
  have hl0 := u64_chunk_carry_sum t x 0 (by omega)
  have hl1 := u64_chunk_carry_sum t x 16 (by omega)
  have hl2 := u64_chunk_carry_sum t x 32 (by omega)
  have hl3 := u64_chunk_carry_sum t x 48 (by omega)
  have hr0 := u64_chunk_carry_sum t_next d 0 (by omega)
  have hr1 := u64_chunk_carry_sum t_next d 16 (by omega)
  have hr2 := u64_chunk_carry_sum t_next d 32 (by omega)
  have hr3 := u64_chunk_carry_sum t_next d 48 (by omega)
  dsimp only at hl0 hl1 hl2 hl3 hr0 hr1 hr2 hr3
  rw [hzero] at hl0 hr0
  have u8b : ∀ (j : Fin 8), u8ToBits byte j = boolToRing (ZMod 2) (byte.val.testBit j.val) :=
    fun _ => rfl
  have hc0 : u8ToBits byte 0 =
      boolToRing (ZMod 2) (decide (2 ^ 16 ≤ t.val % 2 ^ 16 + x.val % 2 ^ 16)) := by
    rw [u8b]; exact congrArg _ hb0
  have hc1 : u8ToBits byte 1 =
      boolToRing (ZMod 2) (decide (2 ^ 32 ≤ t.val % 2 ^ 32 + x.val % 2 ^ 32)) := by
    rw [u8b]; exact congrArg _ hb1
  have hc2 : u8ToBits byte 2 =
      boolToRing (ZMod 2) (decide (2 ^ 48 ≤ t.val % 2 ^ 48 + x.val % 2 ^ 48)) := by
    rw [u8b]; exact congrArg _ hb2
  have hc3 : u8ToBits byte 3 =
      boolToRing (ZMod 2) (decide (2 ^ 16 ≤ t_next.val % 2 ^ 16 + d.val % 2 ^ 16)) := by
    rw [u8b]; exact congrArg _ hb3
  have hc4 : u8ToBits byte 4 =
      boolToRing (ZMod 2) (decide (2 ^ 32 ≤ t_next.val % 2 ^ 32 + d.val % 2 ^ 32)) := by
    rw [u8b]; exact congrArg _ hb4
  have hc5 : u8ToBits byte 5 =
      boolToRing (ZMod 2) (decide (2 ^ 48 ≤ t_next.val % 2 ^ 48 + d.val % 2 ^ 48)) := by
    rw [u8b]; exact congrArg _ hb5
  rw [sparseBalanceConstraints_iff_chunks]
  dsimp only
  refine ⟨by simp [u8ToBits, hb6], by simp [u8ToBits, hb7], fun k i => ?_, fun k => ?_, ?_⟩
  · rw [CharTwo.add_eq_zero]
    fin_cases k
    · exact congrFun (bitsToNat_injective 16 (by
        change bitsToNat 16 (sumChain 16 (fun i => u64ToBits t ⟨i.val + 0, _⟩)
          (fun i => u64ToBits x ⟨i.val + 0, _⟩) 0) =
          bitsToNat 16 (sumChain 16 (fun i => u64ToBits t_next ⟨i.val + 0, _⟩)
          (fun i => u64ToBits d ⟨i.val + 0, _⟩) 0)
        rw [hl0.2, hr0.2, hbal])) i
    · exact congrFun (bitsToNat_injective 16 (by
        change bitsToNat 16 (sumChain 16 (fun i => u64ToBits t ⟨i.val + 16, _⟩)
          (fun i => u64ToBits x ⟨i.val + 16, _⟩) (u8ToBits byte 0)) =
          bitsToNat 16 (sumChain 16 (fun i => u64ToBits t_next ⟨i.val + 16, _⟩)
          (fun i => u64ToBits d ⟨i.val + 16, _⟩) (u8ToBits byte 3))
        rw [hc0, hc3, hl1.2, hr1.2, hbal])) i
    · exact congrFun (bitsToNat_injective 16 (by
        change bitsToNat 16 (sumChain 16 (fun i => u64ToBits t ⟨i.val + 32, _⟩)
          (fun i => u64ToBits x ⟨i.val + 32, _⟩) (u8ToBits byte 1)) =
          bitsToNat 16 (sumChain 16 (fun i => u64ToBits t_next ⟨i.val + 32, _⟩)
          (fun i => u64ToBits d ⟨i.val + 32, _⟩) (u8ToBits byte 4))
        rw [hc1, hc4, hl2.2, hr2.2, hbal])) i
    · exact congrFun (bitsToNat_injective 16 (by
        change bitsToNat 16 (sumChain 16 (fun i => u64ToBits t ⟨i.val + 48, _⟩)
          (fun i => u64ToBits x ⟨i.val + 48, _⟩) (u8ToBits byte 2)) =
          bitsToNat 16 (sumChain 16 (fun i => u64ToBits t_next ⟨i.val + 48, _⟩)
          (fun i => u64ToBits d ⟨i.val + 48, _⟩) (u8ToBits byte 5))
        rw [hc2, hc5, hl3.2, hr3.2, hbal])) i
  · fin_cases k <;> simp only [CharTwo.add_eq_zero]
    · exact ⟨hl0.1.trans hc0.symm, hr0.1.trans hc3.symm⟩
    · exact ⟨(hc0 ▸ hl1.1).trans hc1.symm, (hc3 ▸ hr1.1).trans hc4.symm⟩
    · exact ⟨(hc1 ▸ hl2.1).trans hc2.symm, (hc4 ▸ hr2.1).trans hc5.symm⟩
  · rw [CharTwo.add_eq_zero]
    have hlt : carryChain 16 (fun i : Fin 16 => u64ToBits t ⟨i.val + 48, by omega⟩)
        (fun i => u64ToBits x ⟨i.val + 48, by omega⟩) (u8ToBits byte 2) =
        boolToRing (ZMod 2) (decide (2 ^ 64 ≤ t.val + x.val)) := by
      rw [hc2, hl3.1]
      have ht64 : t.val < 2 ^ 64 := t.hmax
      have hx64 : x.val < 2 ^ 64 := x.hmax
      simp only [Nat.reduceAdd, Nat.mod_eq_of_lt ht64, Nat.mod_eq_of_lt hx64]
    have hrt : carryChain 16 (fun i : Fin 16 => u64ToBits t_next ⟨i.val + 48, by omega⟩)
        (fun i => u64ToBits d ⟨i.val + 48, by omega⟩) (u8ToBits byte 5) =
        boolToRing (ZMod 2) (decide (2 ^ 64 ≤ t_next.val + d.val)) := by
      rw [hc5, hr3.1]
      have htn64 : t_next.val < 2 ^ 64 := t_next.hmax
      have hd64 : d.val < 2 ^ 64 := d.hmax
      simp only [Nat.reduceAdd, Nat.mod_eq_of_lt htn64, Nat.mod_eq_of_lt hd64]
    exact (hlt.trans (by rw [hbal])).trans hrt.symm

/-- Completeness corollary for `act.spend.add_balance_constraints`: if `t.val + x.val =
t_next.val + d.val` in `ℕ` and the witness carries the LSB-first bits of `t`, `x`, `t_next`, and
`encode_carries t x t_next d`, then every constraint appended by `add_balance_constraints` is
`0`. -/
theorem add_balance_constraints_complete {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q}
    (t x t_next d : Std.U64) {byte : Std.U8}
    (hq : S.inv q) (hdeg : 17 ≤ S.maxDeg) (hwit : 8 * (231 + 1) ≤ S.witLen)
    (hbal : t.val + x.val = t_next.val + d.val)
    (henc : act.spend.encode_carries t x t_next d = .ok byte)
    (ht : spendWitT (S.wit q) = u64ToBits t)
    (hx : spendWitX (S.wit q) = u64ToBits x)
    (htn : spendWitTNext (S.wit q) = u64ToBits t_next)
    (hcb : spendWitCarries (S.wit q) = u8ToBits byte) :
    ∃ q' cs, act.spend.add_balance_constraints inst q d = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ∀ c ∈ cs, c = 0 := by
  obtain ⟨q', cs, hq', hi', hw', hc', hiff⟩ :=
    add_balance_constraints_spec S d hq hdeg hwit
  refine ⟨q', cs, hq', hi', hw', hc', hiff.mpr ?_⟩
  rw [ht, hx, htn, hcb]
  exact encode_carries_satisfies_sparseBalance t x t_next d hbal henc

/-! ### 5. `circuit.add_bit_constraints` -/

private lemma add_bit_constraints_loop_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) (w0 : ℕ → F) (c0 : List F)
    (hdeg : 2 ≤ S.maxDeg) :
    ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (q : Q),
      iter.start.val + rem = iter.«end».val →
      iter.«end».val ≤ S.witLen →
      S.inv q → S.wit q = w0 →
      S.constraints q = c0 ++ (List.range iter.start.val).map (fun i => w0 i * (w0 i + 1)) →
      ∃ q', circuit.add_bit_constraints_loop inst iter q = .ok q' ∧
        S.inv q' ∧ S.wit q' = w0 ∧
        S.constraints q' = c0 ++ (List.range iter.«end».val).map (fun i => w0 i * (w0 i + 1))
  | 0, iter, q, hrem, _, hq, hw, hc => by
    unfold circuit.add_bit_constraints_loop
    rw [loop.eq_def]
    simp only [circuit.add_bit_constraints_loop.body, range_next_none iter (by omega),
      bind_ok, uncurry_apply_pair]
    exact ⟨q, rfl, hq, hw, by rwa [show iter.«end».val = iter.start.val by omega]⟩
  | rem + 1, iter, q, hrem, hwit, hq, hw, hc => by
    obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter (by omega)
    obtain ⟨b, hb, hbv⟩ := S.witness_bit_spec (i := iter.start) hq (by omega)
    obtain ⟨q1, hq1, hi1, hw1, hc1⟩ := S.add_bit_constraint_spec b hq hdeg
    have hbody : circuit.add_bit_constraints_loop.body inst iter q = .ok (.cont (iter1, q1)) := by
      simp only [circuit.add_bit_constraints_loop.body, hnext, bind_ok, uncurry_apply_pair, hb, hq1]
    have hstep : circuit.add_bit_constraints_loop inst iter q =
        circuit.add_bit_constraints_loop inst iter1 q1 := by
      unfold circuit.add_bit_constraints_loop
      conv_lhs => rw [loop.eq_def]
      simp only [hbody, bind_ok]
    rw [hstep, ← hend1]
    apply add_bit_constraints_loop_spec S w0 c0 hdeg rem iter1 q1
      (by rw [hend1]; omega) (by rw [hend1]; exact hwit) hi1 (hw1.trans hw)
    rw [hc1, hc, hbv, hw, hst1, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc]

/-- `circuit.add_bit_constraints inst q n` succeeds whenever `2 ≤ S.maxDeg` and `n.val ≤ S.witLen`,
appending `w_i * (w_i + 1)` for every `0 ≤ i < n.val`; all appended constraints vanish iff every
`S.wit q i` (`i < n.val`) satisfies `bitConstraint`. -/
theorem add_bit_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (n : Std.Usize)
    (hq : S.inv q) (hdeg : 2 ≤ S.maxDeg) (hwit : n.val ≤ S.witLen) :
    ∃ q', circuit.add_bit_constraints inst q n = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      let cs := (List.range n.val).map (fun i => S.wit q i * (S.wit q i + 1))
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔ ∀ i < n.val, bitConstraint (S.wit q i)) := by
  obtain ⟨q', hq', hi', hw', hc'⟩ :=
    add_bit_constraints_loop_spec S (S.wit q) (S.constraints q) hdeg n.val
      { start := 0#usize, «end» := n } q (by simp) hwit hq rfl (by simp)
  refine ⟨q', hq', hi', hw', hc', ?_⟩
  simp [bitConstraint]

/-! ### 6. `circuit.add_output_constraints` -/

private def outResidual {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (out : Slice (voleith.qs.QsBit Mac 32#usize)) (bytes : Slice Std.U8)
    (hlen : 8 * bytes.val.length ≤ out.val.length) (i : ℕ) : F :=
  if hi : i < 8 * bytes.val.length then
    S.bitVal (out.val[i]'(by omega)) +
      boolToRing F ((bytes.val[i / 8]'(by omega)).val.testBit (i % 8))
  else 0

private lemma add_output_constraints_loop_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (out : Slice (voleith.qs.QsBit Mac 32#usize)) (bytes : Slice Std.U8)
    (hlen : 8 * bytes.val.length ≤ out.val.length)
    (w0 : ℕ → F) (c0 : List F) (hdeg : 32 ≤ S.maxDeg) :
    ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (q : Q),
      iter.«end».val = 8 * bytes.val.length →
      iter.start.val + rem = iter.«end».val →
      S.inv q → S.wit q = w0 →
      S.constraints q = c0 ++ (List.range iter.start.val).map (outResidual S out bytes hlen) →
      ∃ q', circuit.add_output_constraints_loop inst iter q out bytes = .ok q' ∧
        S.inv q' ∧ S.wit q' = w0 ∧
        S.constraints q' =
          c0 ++ (List.range (8 * bytes.val.length)).map (outResidual S out bytes hlen)
  | 0, iter, q, hend, hrem, hq, hw, hc => by
    unfold circuit.add_output_constraints_loop
    rw [loop.eq_def]
    simp only [circuit.add_output_constraints_loop.body, range_next_none iter (by omega),
      bind_ok, uncurry_apply_pair]
    exact ⟨q, rfl, hq, hw, by rwa [show 8 * bytes.val.length = iter.start.val by omega]⟩
  | rem + 1, iter, q, hend, hrem, hq, hw, hc => by
    have hi_lt : iter.start.val < 8 * bytes.val.length := by omega
    obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := UScalar.div_spec iter.start (y := 8#usize) (by decide)
    have hi1v' : i1.val = iter.start.val / 8 := hi1v
    obtain ⟨i2, hi2, hi2v⟩ := of_wp (Slice.index_usize_spec bytes i1 (by
      change i1.val < bytes.val.length; omega))
    obtain ⟨i3, hi3, hi3v⟩ := of_wp (UScalar.rem_spec iter.start (y := 8#usize) (by decide))
    have hi3v' : i3.val = iter.start.val % 8 := hi3v
    obtain ⟨i4, hi4, hi4v, _⟩ := of_wp (UScalar.ShiftRight_spec i2 i3 (by
      simp only [UScalarTy.numBits]; omega))
    obtain ⟨qb, hqb, hqbv⟩ := of_wp (Slice.index_usize_spec out iter.start (by
      change iter.start.val < out.val.length; omega))
    have hbit_val : (i4 &&& 1#u8).val = (i2.val.testBit (iter.start.val % 8)).toNat := by
      simp only [UScalar.val_and, hi4v, hi3v']
      exact shiftRight_and_one_eq_toNat i2.val (iter.start.val % 8)
    have hiff_one : (i4 &&& 1#u8) = 1#u8 ↔ i2.val.testBit (iter.start.val % 8) = true :=
      uscalar_eq_one_iff_testBit _ _ rfl _ hbit_val
    have hx_spec : ∃ x,
        (if (i4 &&& 1#u8) = 1#u8 then do
            let qb' ← Slice.index_usize out iter.start; inst.bit_add_one q qb'
          else Slice.index_usize out iter.start) = .ok x ∧
        S.bitVal x = outResidual S out bytes hlen iter.start.val := by
      have hi2_eq : i2 = bytes.val[iter.start.val / 8]'(by omega) := by
        rw [hi2v]; congr 1
      by_cases h1 : (i4 &&& 1#u8) = 1#u8
      · obtain ⟨x, hx, hxv⟩ := S.bit_add_one_spec qb hq
        refine ⟨x, by simp only [h1, ↓reduceIte, hqb, bind_ok, hx], ?_⟩
        have ht : (bytes.val[iter.start.val / 8]'(by omega)).val.testBit
            (iter.start.val % 8) = true := by rw [← hi2_eq]; exact hiff_one.mp h1
        simp only [outResidual, hi_lt, ↓reduceDIte, ht, boolToRing, ↓reduceIte, hxv, hqbv]
      · refine ⟨qb, by simp only [h1, ↓reduceIte, hqb], ?_⟩
        have hf : (bytes.val[iter.start.val / 8]'(by omega)).val.testBit
            (iter.start.val % 8) = false := by
          rw [← hi2_eq]; exact Bool.eq_false_iff.mpr (mt hiff_one.mpr h1)
        simp only [outResidual, hi_lt, ↓reduceDIte, hf, boolToRing, Bool.false_eq_true,
          ↓reduceIte, add_zero, hqbv]
    obtain ⟨x, hx, hxv⟩ := hx_spec
    obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec x hq
    obtain ⟨q1, hq1, hi1', hw1, hc1⟩ := S.add_constraint_spec v hq hdeg
    have hbody : circuit.add_output_constraints_loop.body inst out bytes iter q =
        .ok (.cont (iter1, q1)) := by
      simp only [circuit.add_output_constraints_loop.body, hnext, bind_ok, uncurry_apply_pair,
        hi1, hi2, hi3, hi4, lift, hx, hv, hq1]
    have hstep : circuit.add_output_constraints_loop inst iter q out bytes =
        circuit.add_output_constraints_loop inst iter1 q1 out bytes := by
      unfold circuit.add_output_constraints_loop
      conv_lhs => rw [loop.eq_def]
      simp only [hbody, bind_ok]
    rw [hstep]
    apply add_output_constraints_loop_spec S out bytes hlen w0 c0 hdeg rem iter1 q1
      (by rw [hend1]; exact hend) (by rw [hend1]; omega) hi1' (hw1.trans hw)
    rw [hc1, hc, hvv, hxv, hst1, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc]

/-- `circuit.add_output_constraints inst q out bytes` succeeds whenever `32 ≤ S.maxDeg` and
`8 * bytes.val.length ≤ out.val.length`, preserving `S.inv` and `S.wit`, and appends constraints
`cs` that are all zero iff every bit `i < 8 * bytes.val.length` of `out` equals the corresponding
LSB-first bit of `bytes`. -/
theorem add_output_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (out : Slice (voleith.qs.QsBit Mac 32#usize)) (bytes : Slice Std.U8)
    (hq : S.inv q) (hdeg : 32 ≤ S.maxDeg)
    (hlen : 8 * bytes.val.length ≤ out.val.length) :
    ∃ q' cs, circuit.add_output_constraints inst q out bytes = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ cs ∧
      ((∀ c ∈ cs, c = 0) ↔
        ∀ (i : ℕ) (hi : i < 8 * bytes.val.length),
          S.bitVal (out.val[i]'(by omega)) =
            boolToRing F ((bytes.val[i / 8]'(by omega)).val.testBit (i % 8))) := by
  have hbl : (Slice.len bytes).val = bytes.val.length := UScalar.ofNatCore_val_eq _
  have hmul_le : (8#usize).val * (Slice.len bytes).val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq]
    have hout_le : out.val.length ≤ Usize.max := out.property
    change 8 * (Slice.len bytes).val ≤ Usize.max
    omega
  obtain ⟨nBits, hmul, hnBits⟩ := usize_mul_ok 8#usize (Slice.len bytes) hmul_le
  have hnBits' : nBits.val = 8 * bytes.val.length := by
    rw [hnBits]; change 8 * (Slice.len bytes).val = _; rw [hbl]
  obtain ⟨q', hq', hi', hw', hc'⟩ :=
    add_output_constraints_loop_spec S out bytes hlen (S.wit q) (S.constraints q) hdeg
      (8 * bytes.val.length) { start := 0#usize, «end» := nBits } q
      hnBits' (by change 0 + 8 * bytes.val.length = nBits.val; omega) hq rfl (by simp)
  refine ⟨q', (List.range (8 * bytes.val.length)).map (outResidual S out bytes hlen),
    ?_, hi', hw', hc', ?_⟩
  · unfold circuit.add_output_constraints
    simp only [hmul, bind_ok, hq']
  · simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall_congr' fun i => forall_congr' fun hi => by
      simp only [outResidual, hi, ↓reduceDIte, CharTwo.add_eq_zero]

/-! ### Non-vacuity and boundary checks -/

private example :
    let maxU : Std.U64 := 18446744073709551615#u64
    -- Holding case 1: cross-checkpoint carry (65535 + 1 = 65536 + 0)
    (∃ byte, act.spend.encode_carries 65535#u64 1#u64 65536#u64 0#u64 = .ok byte ∧
      byte.val.testBit 0 = true ∧ byte.val.testBit 3 = false ∧
      byte.val.testBit 6 = false ∧ byte.val.testBit 7 = false ∧
      sparseBalanceConstraints (u64ToBits 65535#u64) (u64ToBits 1#u64)
        (u64ToBits 65536#u64) (u64ToBits 0#u64) (u8ToBits byte)) ∧
    -- Holding case 2: 65-bit sum (U64.MAX + 1 = U64.MAX + 1)
    (∃ byte, act.spend.encode_carries maxU 1#u64 maxU 1#u64 = .ok byte ∧
      byte.val.testBit 0 = true ∧ byte.val.testBit 1 = true ∧ byte.val.testBit 2 = true ∧
      sparseBalanceConstraints (u64ToBits maxU) (u64ToBits 1#u64)
        (u64ToBits maxU) (u64ToBits 1#u64) (u8ToBits byte)) ∧
    -- Failing boundary case: 64-bit wraparound (U64.MAX + 1 ≠ 0 + 0) is rejected
    (∀ cb : Fin 8 → ZMod 2,
      ¬ sparseBalanceConstraints (u64ToBits maxU) (u64ToBits 1#u64)
          (u64ToBits 0#u64) (u64ToBits 0#u64) cb) ∧
    -- Concrete `QsSemantics` witness is inhabited
    Nonempty (QsSemantics zmod2EvalQs (ZMod 2)) := by
  intro maxU
  refine ⟨?_, ?_, ?_, ⟨zmod2EvalQsSemantics (8 * 232) 32⟩⟩
  · obtain ⟨byte, henc, hb0, _, _, hb3, _, _, hb6, hb7⟩ :=
      encode_carries_spec 65535#u64 1#u64 65536#u64 0#u64
    exact ⟨byte, henc, by rw [hb0]; decide, by rw [hb3]; decide, hb6, hb7,
      encode_carries_satisfies_sparseBalance _ _ _ _ (by decide) henc⟩
  · obtain ⟨byte, henc, hb0, hb1, hb2, _⟩ := encode_carries_spec maxU 1#u64 maxU 1#u64
    exact ⟨byte, henc, by rw [hb0]; decide, by rw [hb1]; decide, by rw [hb2]; decide,
      encode_carries_satisfies_sparseBalance _ _ _ _ rfl henc⟩
  · intro cb h
    have hbal := ((sparseBalanceConstraints_iff _ _ _ _ cb).mp h).1
    simp only [bitsToNat_u64ToBits] at hbal
    exact absurd hbal (by decide)

end VoleMoleRefinement
