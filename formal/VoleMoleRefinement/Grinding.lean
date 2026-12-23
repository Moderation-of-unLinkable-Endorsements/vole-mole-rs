/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import CslibFrontier.Crypto.Protocols.FAEST.ExtendedGrinding

/-!
# Refinement proofs for VOLEitH challenge grinding (`vole_mole::voleith::grinding_ok`)

Proves exact equivalence between the Aeneas-extracted Rust grinding predicate
`vole_mole.voleith.grinding_ok` and the `CslibFrontier` (`Cslib.Crypto.FAEST`) specification:

* `grinding_ok_spec`: for any `ParamSet` with `DELTA_BITS < 128`, `grinding_ok` succeeds and
  accepts iff bits `DELTA_BITS..127` of the 128-bit little-endian challenge `delta` are zero.
* `grinding_ok_em128f_eq`, `grinding_ok_em128f_eq_grindingAccepted`: exact match for `Em128f`
  (`TAU = 17`, `DELTA_BITS = 120`, `w_grind = 8`).
* `grinding_ok_em128s_eq`, `grinding_ok_em128s_eq_grindingAccepted`: exact match for `Em128s`
  (`TAU = 11`, `DELTA_BITS = 121`, `w_grind = 7`).
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.FAEST
open vole_mole

/-- LSB-first `BitString 128` of a 16-byte little-endian Aeneas array `[u8; 16]`. -/
@[expose] def array16ToBitString128 (a : Aeneas.Std.Array Std.U8 16#usize) : BitString 128 :=
  fun i =>
    let b := a.val[i.val / 8]'(by
      have h := a.property; change a.val.length = 16 at h; omega)
    b.val.testBit (i.val % 8)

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
