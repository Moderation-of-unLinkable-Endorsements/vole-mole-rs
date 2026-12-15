/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import CslibFrontier.Crypto.Protocols.FAEST.ExtendedGrinding

/-!
# Refinement proofs for VOLEitH challenge grinding (`vole_mole::voleith`)

Proves exact equivalence between the Aeneas-extracted Rust grinding functions in `VoleMoleRust` and
the `CslibFrontier` (`Cslib.Crypto.FAEST`) specifications:

* `extra_grinding_ok_eq` and `extra_grinding_ok_fail_of_gt`: `vole_mole.voleith.extra_grinding_ok`
  equals `.ok (extraGrindingOk bits.val (array4ToBitString32 extra))` for all `bits.val ≤ 32`, and
  fails with `.assertionFailure` for all `32 < bits.val`.
* `extra_grind_bits_for_degree_spec`, `extra_grind_bits_for_degree_spec_le_pow30`,
  `extra_grind_bits_for_degree_9`, `extra_grind_bits_for_degree_32`: exact termination, upper bound
  `d ≤ 9 * 2 ^ w`, and minimality of `vole_mole.voleith.params.extra_grind_bits_for_degree` on its
  full non-overflow domain `d.val ≤ 9 * 2 ^ (System.Platform.numBits - 4)` (which contains `2 ^ 30`
  on both 32-bit and 64-bit platforms), plus concrete values `9 ↦ 0` and `32 ↦ 2`.
* `grinding_ok_spec`, `grinding_ok_em128f_eq`, `grinding_ok_em128s_eq`,
  `grinding_ok_em128f_eq_grindingAccepted`, `grinding_ok_em128s_eq_grindingAccepted`: exact
  characterization of `vole_mole.voleith.grinding_ok` for general `ParamSet`s and for `Em128f`
  (`DELTA_BITS = 120`) and `Em128s` (`DELTA_BITS = 121`).
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.FAEST
open vole_mole

/-! ### Little-endian `from_le_bytes` bit lemmas -/

/-- LSB-first `BitString 128` of a 16-byte little-endian Aeneas array `[u8; 16]`. -/
@[expose] def array16ToBitString128 (a : Aeneas.Std.Array Std.U8 16#usize) : BitString 128 :=
  fun i =>
    let b := a.val[i.val / 8]'(by
      have h := a.property; change a.val.length = 16 at h; omega)
    b.val.testBit (i.val % 8)

private lemma of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma u32_from_le_bytes_testBit (extra : Aeneas.Std.Array Std.U8 4#usize) (i : Fin 32) :
    (core.num.U32.from_le_bytes extra).val.testBit i.val = array4ToBitString32 extra i := by
  have hlen : extra.val.length = 4 := extra.property
  have hmlen : (extra.val.map U8.bv).length = 4 := by simp only [List.length_map, hlen]
  have hi : i.val < UScalarTy.U32.numBits := i.isLt
  have hbv : (core.num.U32.from_le_bytes extra).val.testBit i.val =
      (core.num.U32.from_le_bytes extra).bv[i.val]'hi :=
    (BitVec.getElem_eq_testBit_toNat _ _ hi).symm
  rw [hbv]
  dsimp only [core.num.U32.from_le_bytes]
  rw [BitVec.getElem_cast, BitVec.fromLEBytes_getElem (extra.val.map U8.bv) i.val (by omega)]
  simp only [List.getElem_map, array4ToBitString32, UScalar.val]

private lemma u128_from_le_bytes_testBit (delta : Aeneas.Std.Array Std.U8 16#usize) (i : Fin 128) :
    (core.num.U128.from_le_bytes delta).val.testBit i.val = array16ToBitString128 delta i := by
  have hlen : delta.val.length = 16 := delta.property
  have hmlen : (delta.val.map U8.bv).length = 16 := by simp only [List.length_map, hlen]
  have hi : i.val < UScalarTy.U128.numBits := i.isLt
  have hbv : (core.num.U128.from_le_bytes delta).val.testBit i.val =
      (core.num.U128.from_le_bytes delta).bv[i.val]'hi :=
    (BitVec.getElem_eq_testBit_toNat _ _ hi).symm
  rw [hbv]
  dsimp only [core.num.U128.from_le_bytes]
  rw [BitVec.getElem_cast, BitVec.fromLEBytes_getElem (delta.val.map U8.bv) i.val (by omega)]
  simp only [List.getElem_map, array16ToBitString128, UScalar.val]

private lemma nat_and_two_pow_sub_one_eq_zero_iff (x w : ℕ) :
    x &&& (2 ^ w - 1) = 0 ↔ ∀ k : ℕ, k < w → x.testBit k = false := by
  constructor
  · intro h k hk
    have hb := congrArg (fun n : ℕ => n.testBit k) h
    simpa only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hk, Bool.and_true,
      Nat.zero_testBit] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hk : k < w
    · simp only [h k hk, Bool.false_and]
    · simp only [decide_eq_false hk, Bool.and_false]

private lemma uscalar_shiftLeft_eq_ofNatCore {ty tys : UScalarTy}
    (x : UScalar ty) (s : UScalar tys) (hs : s.val < ty.numBits)
    (hfit : x.val * 2 ^ s.val < 2 ^ ty.numBits) :
    x <<< s = .ok (UScalar.ofNatCore (ty := ty) (x.val * 2 ^ s.val) hfit) := by
  change UScalar.shiftLeft x s.val = _
  simp only [UScalar.shiftLeft, hs, ↓reduceIte, Result.ok.injEq]
  apply UScalar.eq_of_val_eq
  change (x.bv.shiftLeft s.val).toNat =
    (UScalar.ofNatCore (ty := ty) (x.val * 2 ^ s.val) hfit).val
  rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (x.val * 2 ^ s.val) % 2 ^ ty.numBits = x.val * 2 ^ s.val
  exact Nat.mod_eq_of_lt hfit

/-! ### `extra_grinding_ok` refinement -/

/-- For all `bits.val ≤ 32`, `vole_mole.voleith.extra_grinding_ok` succeeds and agrees with
`Cslib.Crypto.FAEST.extraGrindingOk` on the LSB-first 32-bit view of `extra`. -/
theorem extra_grinding_ok_eq (extra : Aeneas.Std.Array Std.U8 4#usize) (bits : Std.Usize)
    (hbits : bits.val ≤ 32) :
    voleith.extra_grinding_ok extra bits =
      .ok (extraGrindingOk bits.val (array4ToBitString32 extra)) := by
  have hle : bits ≤ 32#usize := hbits
  unfold voleith.extra_grinding_ok
  simp only [massert, hle, ↓reduceIte, bind_ok]
  by_cases h0 : bits = 0#usize
  · subst h0
    simp only [↓reduceIte, Result.ok.injEq]
    symm
    rw [extraGrindingOk_eq_true_iff]
    intro i hi
    change i.val < 0 at hi
    omega
  · simp only [h0, ↓reduceIte]
    have hmask_lt : 2 ^ bits.val - 1 < 2 ^ UScalarTy.U32.numBits := by
      have hpow : 2 ^ bits.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hbits
      have hpos : 0 < 2 ^ bits.val := Nat.two_pow_pos _
      change 2 ^ bits.val - 1 < 2 ^ 32; omega
    have hmask :
        (if bits = 32#usize then Result.ok core.num.U32.MAX
         else do let i ← 1#u32 <<< bits; i - 1#u32) =
        Result.ok (UScalar.ofNatCore (ty := .U32) (2 ^ bits.val - 1) hmask_lt) := by
      by_cases h32 : bits = 32#usize
      · subst h32
        simp only [↓reduceIte, Result.ok.injEq]
        apply UScalar.eq_of_val_eq
        rfl
      · have hne32 : bits.val ≠ 32 := fun hv => h32 (UScalar.eq_of_val_eq hv)
        have hlt32 : bits.val < 32 := by omega
        have hpow : (1#u32).val * 2 ^ bits.val < 2 ^ UScalarTy.U32.numBits := by
          change 1 * 2 ^ bits.val < 2 ^ 32
          rw [one_mul]
          exact Nat.pow_lt_pow_right (by omega) hlt32
        simp only [h32, ↓reduceIte]
        rw [uscalar_shiftLeft_eq_ofNatCore 1#u32 bits hlt32 hpow]
        simp only [bind_ok]
        have hsub_le : (1#u32).val ≤
            (UScalar.ofNatCore (ty := .U32) ((1#u32).val * 2 ^ bits.val) hpow).val := by
          change 1 ≤ 1 * 2 ^ bits.val
          rw [one_mul]; exact Nat.one_le_two_pow
        obtain ⟨m, hm_eq, hm_val, _⟩ := of_spec (UScalar.sub_spec hsub_le)
        rw [hm_eq, Result.ok.injEq]
        apply UScalar.eq_of_val_eq
        rw [hm_val]
        change 1 * 2 ^ bits.val - 1 = 2 ^ bits.val - 1
        rw [one_mul]
    rw [hmask]
    simp only [lift, bind_ok, Result.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, extraGrindingOk_eq_true_iff]
    let m : Std.U32 := UScalar.ofNatCore (ty := .U32) (2 ^ bits.val - 1) hmask_lt
    have hand_val : (core.num.U32.from_le_bytes extra &&& m).val =
        (core.num.U32.from_le_bytes extra).val &&& (2 ^ bits.val - 1) := by
      change ((core.num.U32.from_le_bytes extra).bv &&& m.bv).toNat = _
      rw [BitVec.toNat_and]
      rfl
    have heq_val : core.num.U32.from_le_bytes extra &&& m = 0#u32 ↔
        (core.num.U32.from_le_bytes extra).val &&& (2 ^ bits.val - 1) = 0 := by
      constructor
      · intro h; rw [← hand_val, h]; rfl
      · intro h; apply UScalar.eq_of_val_eq; rw [hand_val, h]; rfl
    rw [heq_val, nat_and_two_pow_sub_one_eq_zero_iff]
    constructor
    · intro h i hi
      rw [← u32_from_le_bytes_testBit extra i]
      exact h i.val hi
    · intro h k hk
      exact (u32_from_le_bytes_testBit extra ⟨k, by omega⟩).trans (h ⟨k, by omega⟩ hk)

/-- For all `bits.val > 32`, `vole_mole.voleith.extra_grinding_ok` fails its assertion guard. -/
theorem extra_grinding_ok_fail_of_gt (extra : Aeneas.Std.Array Std.U8 4#usize) (bits : Std.Usize)
    (hbits : 32 < bits.val) :
    voleith.extra_grinding_ok extra bits = .fail .assertionFailure := by
  have hnle : ¬ (bits ≤ 32#usize) := by
    change ¬ bits.val ≤ 32; omega
  unfold voleith.extra_grinding_ok
  simp only [massert, hnle, ↓reduceIte, bind_fail]

/-! ### `extra_grind_bits_for_degree` refinement -/

private lemma numBits_ge_32 : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

private lemma usize_max_eq_pow_sub_one :
    UScalar.max .Usize = 2 ^ System.Platform.numBits - 1 := by
  rw [UScalar.max_USize_eq, Usize.max, Usize.numBits]
  rfl

private lemma nine_mul_pow_lt_numBits {e : ℕ} (he : e ≤ System.Platform.numBits - 4) :
    9 * 2 ^ e < 2 ^ System.Platform.numBits := by
  have hnb := numBits_ge_32
  have h1 : 2 ^ e ≤ 2 ^ (System.Platform.numBits - 4) := Nat.pow_le_pow_right (by omega) he
  have h3 : 2 ^ System.Platform.numBits = 16 * 2 ^ (System.Platform.numBits - 4) := by
    calc 2 ^ System.Platform.numBits
        = 2 ^ (4 + (System.Platform.numBits - 4)) := by
          congr 1; omega
      _ = 2 ^ 4 * 2 ^ (System.Platform.numBits - 4) := Nat.pow_add _ _ _
      _ = 16 * 2 ^ (System.Platform.numBits - 4) := rfl
  have hpos : 0 < 2 ^ (System.Platform.numBits - 4) := Nat.two_pow_pos _
  omega

private lemma extra_grind_bits_loop_spec (d e : Std.Usize)
    (hd : d.val ≤ 9 * 2 ^ (System.Platform.numBits - 4))
    (he : e.val ≤ System.Platform.numBits - 4)
    (hmin : ∀ k : ℕ, k < e.val → 9 * 2 ^ k < d.val) :
    ∃ w : Std.Usize,
      voleith.params.extra_grind_bits_for_degree_loop d e = .ok w ∧
      d.val ≤ 9 * 2 ^ w.val ∧
      (∀ k : ℕ, k < w.val → 9 * 2 ^ k < d.val) := by
  have hnb := numBits_ge_32
  have helt : e.val < UScalarTy.Usize.numBits := by
    change e.val < System.Platform.numBits; omega
  have hpow_lt : (9#usize).val * 2 ^ e.val < 2 ^ UScalarTy.Usize.numBits :=
    nine_mul_pow_lt_numBits he
  by_cases hgt : d.val > 9 * 2 ^ e.val
  · have hgt' : d > UScalar.ofNatCore (ty := .Usize) ((9#usize).val * 2 ^ e.val) hpow_lt := hgt
    have he_lt_top : e.val < System.Platform.numBits - 4 := by
      by_contra hge
      have heq : e.val = System.Platform.numBits - 4 := by omega
      rw [heq] at hgt
      omega
    have hadd_le : e.val + (1#usize).val ≤ UScalar.max .Usize := by
      rw [usize_max_eq_pow_sub_one]
      have h1 : (1#usize).val = 1 := rfl
      rcases System.Platform.numBits_eq with h | h <;>
        (rw [h] at he_lt_top ⊢; omega)
    obtain ⟨e1, he1_eq, he1_val⟩ := of_spec (UScalar.add_spec hadd_le)
    have hbody : voleith.params.extra_grind_bits_for_degree_loop.body d e =
        .ok (.cont e1) := by
      unfold voleith.params.extra_grind_bits_for_degree_loop.body
      rw [voleith.params.DEFAULT_QS_DEGREE, uscalar_shiftLeft_eq_ofNatCore 9#usize e helt hpow_lt]
      simp only [bind_ok, hgt', ↓reduceIte, he1_eq]
    have hstep : voleith.params.extra_grind_bits_for_degree_loop d e =
        voleith.params.extra_grind_bits_for_degree_loop d e1 := by
      unfold voleith.params.extra_grind_bits_for_degree_loop
      rw [loop.eq_def, hbody, bind_ok]
    have he1_val' : e1.val = e.val + 1 := he1_val
    have hmin' : ∀ k : ℕ, k < e1.val → 9 * 2 ^ k < d.val := by
      intro k hk
      by_cases hke : k < e.val
      · exact hmin k hke
      · have : k = e.val := by omega
        subst this; exact hgt
    rw [hstep]
    exact extra_grind_bits_loop_spec d e1 hd (by omega) hmin'
  · have hngt : ¬ (d > UScalar.ofNatCore (ty := .Usize) ((9#usize).val * 2 ^ e.val) hpow_lt) := hgt
    have hbody : voleith.params.extra_grind_bits_for_degree_loop.body d e =
        .ok (.done e) := by
      unfold voleith.params.extra_grind_bits_for_degree_loop.body
      rw [voleith.params.DEFAULT_QS_DEGREE, uscalar_shiftLeft_eq_ofNatCore 9#usize e helt hpow_lt]
      simp only [bind_ok, hngt, ↓reduceIte]
    refine ⟨e, ?_, by omega, hmin⟩
    unfold voleith.params.extra_grind_bits_for_degree_loop
    rw [loop.eq_def, hbody, bind_ok]
termination_by System.Platform.numBits - 4 - e.val
decreasing_by omega

/-- Full non-overflow specification of `vole_mole.voleith.params.extra_grind_bits_for_degree`:
for every `d : Std.Usize` with `d.val ≤ 9 * 2 ^ (System.Platform.numBits - 4)`, it returns the
least `w` such that `d.val ≤ 9 * 2 ^ w.val`. -/
theorem extra_grind_bits_for_degree_spec (d : Std.Usize)
    (hd : d.val ≤ 9 * 2 ^ (System.Platform.numBits - 4)) :
    ∃ w : Std.Usize,
      voleith.params.extra_grind_bits_for_degree d = .ok w ∧
      d.val ≤ 9 * 2 ^ w.val ∧
      (∀ k : ℕ, k < w.val → 9 * 2 ^ k < d.val) :=
  extra_grind_bits_loop_spec d 0#usize hd (Nat.zero_le _) (fun _ hk => by
    change _ < 0 at hk; omega)

/-- Platform-independent specialization for `d.val ≤ 2 ^ 30` (valid on both 32-bit and 64-bit
targets, since `2 ^ 30 < 9 * 2 ^ 27 < 9 * 2 ^ 28`). -/
theorem extra_grind_bits_for_degree_spec_le_pow30 (d : Std.Usize) (hd : d.val ≤ 2 ^ 30) :
    ∃ w : Std.Usize,
      voleith.params.extra_grind_bits_for_degree d = .ok w ∧
      d.val ≤ 9 * 2 ^ w.val ∧
      (∀ k : ℕ, k < w.val → 9 * 2 ^ k < d.val) ∧
      w.val ≤ 27 := by
  have hbound : d.val ≤ 9 * 2 ^ (System.Platform.numBits - 4) := by
    have h28 : 2 ^ 28 ≤ 2 ^ (System.Platform.numBits - 4) :=
      Nat.pow_le_pow_right (by omega) (by have := numBits_ge_32; omega)
    omega
  obtain ⟨w, hw, hle, hmin⟩ := extra_grind_bits_for_degree_spec d hbound
  refine ⟨w, hw, hle, hmin, ?_⟩
  by_contra hgt
  have h27 := hmin 27 (by omega)
  omega

/-- At the baseline QuickSilver degree `9`, zero extra grinding bits are required. -/
theorem extra_grind_bits_for_degree_9 :
    voleith.params.extra_grind_bits_for_degree 9#usize = .ok 0#usize := by
  obtain ⟨w, hw, _, hmin, _⟩ :=
    extra_grind_bits_for_degree_spec_le_pow30 9#usize (by change 9 ≤ 2 ^ 30; omega)
  have hw0 : w.val = 0 := by
    by_contra hne
    have h0 := hmin 0 (by omega)
    change 9 * 2 ^ 0 < 9 at h0; omega
  rw [hw]
  exact congrArg Result.ok (UScalar.eq_of_val_eq hw0)

/-- At QuickSilver degree `32`, exactly `2` extra grinding bits are required (`9 * 2 < 32 ≤ 36`). -/
theorem extra_grind_bits_for_degree_32 :
    voleith.params.extra_grind_bits_for_degree 32#usize = .ok 2#usize := by
  obtain ⟨w, hw, hle, hmin, _⟩ :=
    extra_grind_bits_for_degree_spec_le_pow30 32#usize (by change 32 ≤ 2 ^ 30; omega)
  have hge2 : 2 ≤ w.val := by
    by_contra hlt
    have : w.val = 0 ∨ w.val = 1 := by omega
    rcases this with h | h <;> (rw [h] at hle; change 32 ≤ _ at hle; omega)
  have hle2 : w.val ≤ 2 := by
    by_contra hgt
    have h2 := hmin 2 (by omega)
    change 9 * 2 ^ 2 < 32 at h2; omega
  rw [hw]
  exact congrArg Result.ok (UScalar.eq_of_val_eq (by change w.val = 2; omega))

/-! ### `grinding_ok` refinement -/

/-- Exact characterization of `vole_mole.voleith.grinding_ok` for any `ParamSet` whose `DELTA_BITS`
evaluates to `.ok db` with `db.val < 128`: it accepts iff all trailing bits `db..127` of the
128-bit little-endian challenge `delta` are `false`. -/
theorem grinding_ok_spec {P : Type*} (inst : voleith.params.ParamSet P)
    (db : Std.Usize) (hdb : inst.DELTA_BITS = .ok db) (hlt : db.val < 128)
    (delta : Aeneas.Std.Array Std.U8 16#usize) :
    voleith.grinding_ok inst delta =
      .ok (decide (∀ i : Fin 128, db.val ≤ i.val → array16ToBitString128 delta i = false)) := by
  unfold voleith.grinding_ok
  rw [hdb]
  simp only [lift, bind_ok]
  have hshr : (core.num.U128.from_le_bytes delta) >>> db =
      .ok (UScalar.mk ((core.num.U128.from_le_bytes delta).bv.ushiftRight db.val)) := by
    change UScalar.shiftRight (core.num.U128.from_le_bytes delta) db.val = _
    have hlt' : db.val < UScalarTy.U128.numBits := hlt
    simp only [UScalar.shiftRight, hlt', ↓reduceIte]
  rw [hshr]
  simp only [bind_ok, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  let x := core.num.U128.from_le_bytes delta
  have hshr_val :
      (UScalar.mk (x.bv.ushiftRight db.val) : Std.U128).val = x.val / 2 ^ db.val := by
    change (x.bv.ushiftRight db.val).toNat = x.bv.toNat / 2 ^ db.val
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdiv_iff : (UScalar.mk (x.bv.ushiftRight db.val) : Std.U128) = 0#u128 ↔
      x.val / 2 ^ db.val = 0 := by
    constructor
    · intro h; rw [← hshr_val, h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [hshr_val, h]; rfl
  rw [hdiv_iff]
  constructor
  · intro hzero i hi
    rw [← u128_from_le_bytes_testBit delta i]
    have hbit := congrArg (fun n : ℕ => n.testBit (i.val - db.val)) hzero
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi, Nat.zero_testBit] at hbit
    exact hbit
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases hk : k + db.val < 128
    · exact (u128_from_le_bytes_testBit delta ⟨k + db.val, hk⟩).trans
        (hbits ⟨k + db.val, hk⟩ (Nat.le_add_left _ _))
    · have hxlt : x.val < 2 ^ 128 := x.hmax
      have hpow : 2 ^ 128 ≤ 2 ^ (k + db.val) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hxlt hpow)

/-- `FAEST-EM-128f` challenge parameters (`λ = 128`, `τ = 17`, `w_grind = 8`). -/
@[expose] def em128fChallengeParams : ChallengeParams :=
  ⟨128, 17, 8, by decide, by decide, by decide⟩

/-- `FAEST-EM-128s` challenge parameters (`λ = 128`, `τ = 11`, `w_grind = 7`). -/
@[expose] def em128sChallengeParams : ChallengeParams :=
  ⟨128, 11, 7, by decide, by decide, by decide⟩

/-- Exact characterization of `vole_mole.voleith.grinding_ok` for `Em128f` (`DELTA_BITS = 120`):
accepts iff bits `120..127` of `delta` are all zero. -/
theorem grinding_ok_em128f_eq (delta : Aeneas.Std.Array Std.U8 16#usize) :
    voleith.grinding_ok voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet delta =
      .ok (decide (∀ i : Fin 128, 120 ≤ i.val → array16ToBitString128 delta i = false)) := by
  have hdb : (voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet :
      voleith.params.ParamSet _).DELTA_BITS = .ok 120#usize := by
    change Result.ok voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS = _
    rw [voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS]
  rw [grinding_ok_spec _ 120#usize hdb (by change 120 < 128; omega) delta, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact Iff.rfl

/-- `Em128f` `grinding_ok` matches `Cslib.Crypto.FAEST.grindingAccepted em128fChallengeParams`. -/
theorem grinding_ok_em128f_eq_grindingAccepted (delta : Aeneas.Std.Array Std.U8 16#usize) :
    voleith.grinding_ok voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet delta =
      .ok (grindingAccepted em128fChallengeParams (array16ToBitString128 delta)) := by
  rw [grinding_ok_em128f_eq, Result.ok.injEq]
  unfold grindingAccepted
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h j
    have hj : j.val < 8 := j.isLt
    exact h ⟨120 + j.val, by omega⟩ (Nat.le_add_right _ _)
  · intro h i hi
    have hj := h ⟨i.val - 120, by change i.val - 120 < 8; omega⟩
    have hidx : (⟨em128fChallengeParams.nonGrindingBits + (i.val - 120), by
        change 120 + (i.val - 120) < 128; omega⟩ : Fin 128) = i :=
      Fin.ext (by change 120 + (i.val - 120) = i.val; omega)
    exact (congrArg (array16ToBitString128 delta) hidx).symm.trans hj

/-- Exact characterization of `vole_mole.voleith.grinding_ok` for `Em128s` (`DELTA_BITS = 121`):
accepts iff bits `121..127` of `delta` are all zero. -/
theorem grinding_ok_em128s_eq (delta : Aeneas.Std.Array Std.U8 16#usize) :
    voleith.grinding_ok voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet delta =
      .ok (decide (∀ i : Fin 128, 121 ≤ i.val → array16ToBitString128 delta i = false)) := by
  have hdb : (voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet :
      voleith.params.ParamSet _).DELTA_BITS = .ok 121#usize := by
    change Result.ok voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS = _
    rw [voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS]
  rw [grinding_ok_spec _ 121#usize hdb (by change 121 < 128; omega) delta, Result.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact Iff.rfl

/-- `Em128s` `grinding_ok` matches `Cslib.Crypto.FAEST.grindingAccepted em128sChallengeParams`. -/
theorem grinding_ok_em128s_eq_grindingAccepted (delta : Aeneas.Std.Array Std.U8 16#usize) :
    voleith.grinding_ok voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet delta =
      .ok (grindingAccepted em128sChallengeParams (array16ToBitString128 delta)) := by
  rw [grinding_ok_em128s_eq, Result.ok.injEq]
  unfold grindingAccepted
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h j
    have hj : j.val < 7 := j.isLt
    exact h ⟨121 + j.val, by omega⟩ (Nat.le_add_right _ _)
  · intro h i hi
    have hj := h ⟨i.val - 121, by change i.val - 121 < 7; omega⟩
    have hidx : (⟨em128sChallengeParams.nonGrindingBits + (i.val - 121), by
        change 121 + (i.val - 121) < 128; omega⟩ : Fin 128) = i :=
      Fin.ext (by change 121 + (i.val - 121) = i.val; omega)
    exact (congrArg (array16ToBitString128 delta) hidx).symm.trans hj

end VoleMoleRefinement
