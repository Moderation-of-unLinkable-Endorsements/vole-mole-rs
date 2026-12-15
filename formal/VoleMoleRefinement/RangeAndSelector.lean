/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge

/-!
# Aeneas refinement for IHAT degree-16 range check and `O(log n)` binary anchor selector

Proves that the Aeneas-extracted Rust circuit builders in `vole_mole.ihat` and
`vole_mole.ihat.redeem` terminate without panic or integer overflow, respect every QuickSilver
degree invariant, and refine the algebraic specifications in
`CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.SparseCarryAndRange` over any `QsSemantics`
backend:

* `cmp_pair_spec`: exact `(lt, eq)` pair refinement for `ihat.redeem.cmp_pair`.
* `add_range_constraints_spec`, `add_range_constraints_bool_iff`, `add_range_constraints_iff`:
  `ihat.redeem.add_range_constraints` appends `[rangeCheck16 c (u16ToBitString max_shows)]`, which
  vanishes on boolean / `ZMod 2` witness bits iff `bitsToNat 16 c < max_shows.val` (for all
  `max_shows : U16`, including `0` and `65535`).
* `max_selector_bits_eq`, `selector_bits_spec`, `selector_bytes_spec`, `encode_selector_spec`:
  exact refinement of `MAX_SELECTOR_BITS`, `selector_bits`, `selector_bytes`, and `encode_selector`.
* `lt_step_spec`, `lt_advance_spec`, `constrain_index_lt_spec`, `constrain_index_lt_iff`:
  exact refinement of the 30-bit `lt_chunk_*` chain against `ltChain` and `constrainIndexLt`.
* `add_selector_constraints_spec`, `add_selector_constraints_field_iff`,
  `add_selector_constraints_zmod2_iff`: booleanity, zero-padding, and `< num_anchors` equivalence.
* `mux_level_spec`, `mux_advance_spec`, `mux_select_spec`, `mux_select_bool_spec`:
  exact refinement of the 30-level binary multiplexer against `muxSelect` and direct indexing.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.SparseCarryAndRange
open vole_mole

/-! ### Private scalar, bit-extraction, and `Result` helpers -/

private lemma spec_to_exists {α : Type*} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ x, m = Result.ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

private lemma usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) usize_numBits_ge) 1

private lemma usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val :=
  spec_to_exists (Usize.add_spec h)

private lemma usize_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, x - y = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := spec_to_exists (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

private lemma usize_mul_ok {x y : Std.Usize} (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x * y = Result.ok z ∧ z.val = x.val * y.val :=
  spec_to_exists (Usize.mul_spec h)

private lemma nat_shr_and_one_eq_one (n k : ℕ) :
    (n >>> k &&& 1 = 1) ↔ n.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod]

private lemma uscalar_and_one_eq_one_iff {ty : UScalarTy} (x : UScalar ty) (one : UScalar ty)
    (hone : one.val = 1) : (x &&& one) = one ↔ x.val &&& 1 = 1 := by
  constructor
  · intro h
    have hv := congrArg UScalar.val h
    rwa [UScalar.val_and, hone] at hv
  · intro h
    apply UScalar.eq_of_val_eq
    rwa [UScalar.val_and, hone]

private lemma slice_index_usize_eq {α : Type*} (s : Slice α) (i : Std.Usize)
    (hi : i.val < s.val.length) : Slice.index_usize s i = .ok s.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_to_exists (Slice.index_usize_spec s i hi)
  exact hx

private lemma array_index_usize_eq {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (hi : i.val < a.val.length) :
    Array.index_usize a i = .ok a.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_to_exists (Array.index_usize_spec a i hi)
  exact hx

private lemma vec_index_usize_eq {α : Type*} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  unfold alloc.vec.Vec.index
  exact slice_index_usize_eq v.slice i hi

private lemma vec_deref_val {α : Type*} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp only [alloc.vec.Vec.deref, Slice.from_val]

private lemma equivFin_u16ToBitString (x : Std.U16) :
    (BitString.equivFin 16 (u16ToBitString x) : ℕ) = x.val := by
  have hx : x.val < 2 ^ 16 := x.hmax
  have heq : u16ToBitString x = (BitString.equivFin 16).symm ⟨x.val, hx⟩ := by
    funext i
    simp only [u16ToBitString, BitString.equivFin_symm_apply]
  rw [heq, Equiv.apply_symm_apply]

private lemma isPowerOfTwo_iff_eq_two_pow_clog (n : ℕ) :
    n.isPowerOfTwo ↔ n = 2 ^ Nat.clog 2 n := by
  rw [← Nat.isPowerOfTwo'_iff, Nat.isPowerOfTwo', decide_eq_true_eq]
  constructor
  · intro h
    rw [← h, Nat.clog_pow 2 _ (by decide)]
  · intro h
    rw [h, Nat.log2_two_pow]

private lemma zm2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma castHom_zmod2_eq_zero_iff {F : Type*} [CommRing F] [CharP F 2] (x : ZMod 2) :
    ZMod.castHom (dvd_refl 2) F x = 0 ↔ x = 0 := by
  have : Nontrivial F := CharP.nontrivial_of_char_ne_one (by decide : (2 : ℕ) ≠ 1)
  rcases zm2_cases x with rfl | rfl
  · simp only [map_zero]
  · simp only [map_one, one_ne_zero]

private lemma castHom_zmod2_self (x : ZMod 2) :
    ZMod.castHom (dvd_refl 2) (ZMod 2) x = x := by
  rcases zm2_cases x with rfl | rfl
  · exact map_zero _
  · exact map_one _

private lemma ltChain_congr {R : Type*} [CommRing R] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f₁ : Fin k₁ → R) (f₂ : Fin k₂ → R)
    (hf : ∀ (i : ℕ) (h₁ : i < k₁) (h₂ : i < k₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) (bound : ℕ) :
    ltChain k₁ f₁ bound = ltChain k₂ f₂ bound := by
  subst hk
  congr 1
  funext ⟨i, hi⟩
  exact hf i hi hi

private lemma muxSelect_congr {R : Type*} [CommRing R] {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {vals : List R} (f₁ : Fin k₁ → R) (f₂ : Fin k₂ → R)
    (hf : ∀ (i : ℕ) (h₁ : i < k₁) (h₂ : i < k₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩) :
    muxSelect k₁ vals f₁ = muxSelect k₂ vals f₂ := by
  subst hk
  congr 1
  funext ⟨i, hi⟩
  exact hf i hi hi

/-! ### Degree-16 range check (`cmp_pair`, `add_range_constraints`) -/

/-- `ihat.redeem.cmp_pair` computes the exact `(hi.lt + hi.eq * lo.lt, hi.eq * lo.eq)` comparison
pair from `SparseCarryAndRange` whenever `E.val = D.val + D.val` (which implies `D.val ≤ E.val`). -/
theorem cmp_pair_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize)
    (hi lo : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D)
    (hq : S.inv q) (hE : E.val = D.val + D.val) :
    ∃ r, ihat.redeem.cmp_pair E inst q hi lo = .ok r ∧
      S.bitVal r.1 = S.bitVal hi.1 + S.bitVal hi.2 * S.bitVal lo.1 ∧
      S.bitVal r.2 = S.bitVal hi.2 * S.bitVal lo.2 := by
  rcases hi with ⟨hi_lt, hi_eq⟩
  rcases lo with ⟨lo_lt, lo_eq⟩
  unfold ihat.redeem.cmp_pair
  obtain ⟨eqw, heq, heqv⟩ := S.bit_mul_spec E hi_eq lo_eq hq hE
  obtain ⟨qb, hqb, hqbv⟩ := S.bit_lift_spec E hi_lt hq (by omega)
  obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_mul_spec E hi_eq lo_lt hq hE
  obtain ⟨ltw, hlt, hltv⟩ := S.bit_add_spec qb qb1 hq
  refine ⟨(ltw, eqw), ?_, ?_, heqv⟩
  · simp only [uncurry_apply_pair, heq, hqb, hqb1, hlt, bind_ok]
  · rw [hltv, hqbv, hqb1v]

private def cmpSlice {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16)
    (k off : ℕ) (h : off + 2 ^ k ≤ 16) : CmpFlag R :=
  cmpTree k (fun i => c ⟨off + i.val, by omega⟩) (fun i => m ⟨off + i.val, by omega⟩)

private lemma cmpSlice_succ {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16)
    (k off : ℕ) (h : off + 2 ^ (k + 1) ≤ 16) :
    cmpSlice c m (k + 1) off h =
      cmpPair (cmpSlice c m k (off + 2 ^ k) (by rw [pow_succ] at h; omega))
        (cmpSlice c m k off (by rw [pow_succ] at h; omega)) := by
  simp only [cmpSlice, cmpTree_succ]
  congr 1
  congr 1 <;> (funext i; exact congrArg _ (Fin.ext (Nat.add_assoc off (2 ^ k) i.val).symm))

private lemma cmpSlice_zero {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16)
    (off : ℕ) (h : off + 2 ^ 0 ≤ 16) :
    cmpSlice c m 0 off h = cmpLeaf (c ⟨off, by omega⟩) (m ⟨off, by omega⟩) := by
  simp only [cmpSlice, cmpTree_zero, Fin.val_zero, Nat.add_zero]

private lemma cmpSlice_four {R : Type*} [CommRing R] (c : Fin 16 → R) (m : BitString 16) :
    cmpSlice c m 4 0 (by decide) = cmpTree 4 c m := by
  simp only [cmpSlice, Nat.zero_add, Fin.eta]

private def pairFlag {Q Mac F : Type} [CommRing F] [CharP F 2] {inst : voleith.qs.Qs Q Mac}
    (S : QsSemantics inst F) {D : Std.Usize}
    (p : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D) : CmpFlag F :=
  ⟨S.bitVal p.1, S.bitVal p.2⟩

open ihat.redeem.add_range_constraints.closure.Insts in
private lemma range_lvl1_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (wit_off : Std.Usize) (max_shows : Std.U16)
    (hq : S.inv q) (hwit : 8 * wit_off.val + 16 ≤ S.witLen)
    (hnoov : 8 * wit_off.val + 15 ≤ Usize.max) :
    ∃ lvl1 : Aeneas.Std.Array
        (voleith.qs.QsBit Mac 1#usize × voleith.qs.QsBit Mac 1#usize) 16#usize,
      core.array.from_fn 16#usize
        (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac1QsBitClause0_Mac1 inst)
        (q, wit_off, max_shows) = Result.ok lvl1 ∧
      ∀ (j : ℕ) (hj : j < 16),
        pairFlag S (lvl1.val[j]'(by rw [lvl1.property]; exact hj)) =
          cmpSlice (fun i => S.wit q (8 * wit_off.val + i.val))
            (u16ToBitString max_shows) 0 j (by omega) := by
  let fnInst := CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac1QsBitClause0_Mac1 inst
  let st : ihat.redeem.add_range_constraints.closure Q Mac := (q, wit_off, max_shows)
  have hspec := core.array.from_fn.spec_stateless 16#usize fnInst st
    (post := fun j r => r.2 = st ∧
      ∀ hj : j < 16, pairFlag S r.1 =
        cmpSlice (fun i => S.wit q (8 * wit_off.val + i.val))
          (u16ToBitString max_shows) 0 j (by omega))
    (fun j hj => ?_) (fun _ _ hp => hp.1)
  · obtain ⟨lvl1, hlvl1, hpost⟩ := spec_to_exists hspec
    refine ⟨lvl1, hlvl1, fun j hj => ?_⟩
    have hlen : lvl1.val.length = 16 := lvl1.property
    exact (hpost j (by omega)).2 hj
  · have hj16 : j.val < 16 := hj
    obtain ⟨i2, hi2, hi2v⟩ := usize_mul_ok (x := 8#usize) (y := wit_off)
      (by change 8 * wit_off.val ≤ Usize.max; omega)
    have hi2v' : i2.val = 8 * wit_off.val := hi2v
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := i2) (y := j) (by omega)
    obtain ⟨c1, hc1, hc1v⟩ := S.witness_bit_spec hq (i := i3) (by omega)
    obtain ⟨i4, hi4, hi4v, _⟩ := spec_to_exists
      (UScalar.ShiftRight_spec max_shows j (by change j.val < 16; exact hj16))
    have hbit : (i4 &&& 1#u16) = 1#u16 ↔ max_shows.val.testBit j.val = true := by
      rw [uscalar_and_one_eq_one_iff i4 1#u16 rfl, hi4v, nat_shr_and_one_eq_one]
    have hcall : fnInst.call_mut st j = (do
        let i2 ← 8#usize * wit_off
        let i3 ← i2 + j
        let c1 ← inst.witness_bit q i3
        let i4 ← max_shows >>> j
        let i5 ← lift (i4 &&& 1#u16)
        if i5 = 1#u16 then
          let qb ← inst.bit_add_one q c1
          Result.ok ((qb, c1), st)
        else
          let qb ← inst.bit_const 1#usize q false
          let qb1 ← inst.bit_add_one q c1
          Result.ok ((qb, qb1), st)) := rfl
    rw [hcall]
    simp only [hi2, hi3, hc1, hi4, lift, bind_ok]
    by_cases ht : (i4 &&& 1#u16) = 1#u16
    · obtain ⟨qb, hqb, hqbv⟩ := S.bit_add_one_spec c1 hq
      simp only [ite_eq_left ht, hqb, bind_ok, WP.spec_ok, true_and]
      intro _
      rw [cmpSlice_zero]
      have hm : u16ToBitString max_shows ⟨j.val, hj16⟩ = true := hbit.mp ht
      simp only [pairFlag, cmpLeaf_def, hm, ↓reduceIte, hqbv, hc1v, hi3v, hi2v']
    · obtain ⟨qb, hqb, hqbv⟩ := S.bit_const_spec (D := 1#usize) (b := false) hq
      obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_add_one_spec c1 hq
      simp only [ite_eq_right ht, hqb, hqb1, bind_ok, WP.spec_ok, true_and]
      intro _
      rw [cmpSlice_zero]
      have hm : u16ToBitString max_shows ⟨j.val, hj16⟩ = false :=
        Bool.eq_false_iff.mpr (mt hbit.mpr ht)
      simp only [pairFlag, cmpLeaf_def, hm, Bool.false_eq_true, ↓reduceIte, hqbv, hqb1v, boolToRing,
        hc1v, hi3v, hi2v']

open ihat.redeem.add_range_constraints.closure_1.Insts in
private lemma range_lvl2_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (c : Fin 16 → F) (m : BitString 16)
    (lvl1 : Aeneas.Std.Array (voleith.qs.QsBit Mac 1#usize × voleith.qs.QsBit Mac 1#usize) 16#usize)
    (hq : S.inv q)
    (hl1 : ∀ (j : ℕ) (hj : j < 16),
      pairFlag S (lvl1.val[j]'(by rw [lvl1.property]; exact hj)) = cmpSlice c m 0 j (by omega)) :
    ∃ lvl2 : Aeneas.Std.Array
        (voleith.qs.QsBit Mac 2#usize × voleith.qs.QsBit Mac 2#usize) 8#usize,
      core.array.from_fn 8#usize
        (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac2QsBitClause0_Mac2 inst)
        (q, lvl1) = Result.ok lvl2 ∧
      ∀ (j : ℕ) (hj : j < 8),
        pairFlag S (lvl2.val[j]'(by rw [lvl2.property]; exact hj)) =
          cmpSlice c m 1 (2 * j) (by omega) := by
  let fnInst := CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac2QsBitClause0_Mac2 inst
  let st : ihat.redeem.add_range_constraints.closure_1 Q Mac := (q, lvl1)
  have hspec := core.array.from_fn.spec_stateless 8#usize fnInst st
    (post := fun j r => r.2 = st ∧
      ∀ hj : j < 8, pairFlag S r.1 = cmpSlice c m 1 (2 * j) (by omega))
    (fun j hj => ?_) (fun _ _ hp => hp.1)
  · obtain ⟨lvl2, hlvl2, hpost⟩ := spec_to_exists hspec
    refine ⟨lvl2, hlvl2, fun j hj => ?_⟩
    have hlen : lvl2.val.length = 8 := lvl2.property
    exact (hpost j (by omega)).2 hj
  · have hj8 : j.val < 8 := hj
    have hmax := usize_max_ge
    have hlen1 : lvl1.val.length = 16 := lvl1.property
    have hcall : fnInst.call_mut st j = (do
        let i ← 2#usize * j
        let i1 ← i + 1#usize
        let p ← Array.index_usize lvl1 i1
        let p1 ← Array.index_usize lvl1 i
        let p2 ← ihat.redeem.cmp_pair 2#usize inst q p p1
        Result.ok (p2, st)) := rfl
    rw [hcall]
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 2#usize) (y := j)
      (by change 2 * j.val ≤ Usize.max; omega)
    have hiv' : i.val = 2 * j.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by change i.val + 1 ≤ Usize.max; omega)
    have hi1v' : i1.val = 2 * j.val + 1 := by change i1.val = i.val + 1 at hi1v; omega
    have hp := array_index_usize_eq lvl1 i1 (by omega)
    have hp1 := array_index_usize_eq lvl1 i (by omega)
    obtain ⟨p2, hp2, hp2lt, hp2eq⟩ := cmp_pair_spec S 2#usize
      (lvl1.val[i1.val]'(by omega)) (lvl1.val[i.val]'(by omega)) hq (by decide)
    simp only [hi, hi1, hp, hp1, hp2, bind_ok, WP.spec_ok, true_and]
    intro _
    rw [cmpSlice_succ]
    have hhi := hl1 (2 * j.val + 1) (by omega)
    have hlo := hl1 (2 * j.val) (by omega)
    simp only [Nat.pow_zero, ← hhi, ← hlo, pairFlag, cmpPair_def, hp2lt, hp2eq]
    simp only [hi1v', hiv']

open ihat.redeem.add_range_constraints.closure_2.Insts in
private lemma range_lvl4_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (c : Fin 16 → F) (m : BitString 16)
    (lvl2 : Aeneas.Std.Array (voleith.qs.QsBit Mac 2#usize × voleith.qs.QsBit Mac 2#usize) 8#usize)
    (hq : S.inv q)
    (hl2 : ∀ (j : ℕ) (hj : j < 8),
      pairFlag S (lvl2.val[j]'(by rw [lvl2.property]; exact hj)) =
        cmpSlice c m 1 (2 * j) (by omega)) :
    ∃ lvl4 : Aeneas.Std.Array
        (voleith.qs.QsBit Mac 4#usize × voleith.qs.QsBit Mac 4#usize) 4#usize,
      core.array.from_fn 4#usize
        (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac4QsBitClause0_Mac4 inst)
        (q, lvl2) = Result.ok lvl4 ∧
      ∀ (j : ℕ) (hj : j < 4),
        pairFlag S (lvl4.val[j]'(by rw [lvl4.property]; exact hj)) =
          cmpSlice c m 2 (4 * j) (by omega) := by
  let fnInst := CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac4QsBitClause0_Mac4 inst
  let st : ihat.redeem.add_range_constraints.closure_2 Q Mac := (q, lvl2)
  have hspec := core.array.from_fn.spec_stateless 4#usize fnInst st
    (post := fun j r => r.2 = st ∧
      ∀ hj : j < 4, pairFlag S r.1 = cmpSlice c m 2 (4 * j) (by omega))
    (fun j hj => ?_) (fun _ _ hp => hp.1)
  · obtain ⟨lvl4, hlvl4, hpost⟩ := spec_to_exists hspec
    refine ⟨lvl4, hlvl4, fun j hj => ?_⟩
    have hlen : lvl4.val.length = 4 := lvl4.property
    exact (hpost j (by omega)).2 hj
  · have hj4 : j.val < 4 := hj
    have hmax := usize_max_ge
    have hlen2 : lvl2.val.length = 8 := lvl2.property
    have hcall : fnInst.call_mut st j = (do
        let i ← 2#usize * j
        let i1 ← i + 1#usize
        let p ← Array.index_usize lvl2 i1
        let p1 ← Array.index_usize lvl2 i
        let p2 ← ihat.redeem.cmp_pair 4#usize inst q p p1
        Result.ok (p2, st)) := rfl
    rw [hcall]
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 2#usize) (y := j)
      (by change 2 * j.val ≤ Usize.max; omega)
    have hiv' : i.val = 2 * j.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by change i.val + 1 ≤ Usize.max; omega)
    have hi1v' : i1.val = 2 * j.val + 1 := by change i1.val = i.val + 1 at hi1v; omega
    have hp := array_index_usize_eq lvl2 i1 (by omega)
    have hp1 := array_index_usize_eq lvl2 i (by omega)
    obtain ⟨p2, hp2, hp2lt, hp2eq⟩ := cmp_pair_spec S 4#usize
      (lvl2.val[i1.val]'(by omega)) (lvl2.val[i.val]'(by omega)) hq (by decide)
    simp only [hi, hi1, hp, hp1, hp2, bind_ok, WP.spec_ok, true_and]
    intro _
    rw [cmpSlice_succ]
    have hhi := hl2 (2 * j.val + 1) (by omega)
    have hlo := hl2 (2 * j.val) (by omega)
    have heq1 : 2 * (2 * j.val + 1) = 4 * j.val + 2 ^ 1 := by omega
    have heq0 : 2 * (2 * j.val) = 4 * j.val := by omega
    simp only [heq1] at hhi
    simp only [heq0] at hlo
    simp only [← hhi, ← hlo, pairFlag, cmpPair_def, hp2lt, hp2eq]
    simp only [hi1v', hiv']

/-- `ihat.redeem.add_range_constraints` succeeds without panic or overflow and appends the single
degree-16 constraint `rangeCheck16 c (u16ToBitString max_shows)` over any `QsSemantics` backend. -/
theorem add_range_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (wit_off : Std.Usize) (max_shows : Std.U16)
    (hq : S.inv q) (hdeg : 16 ≤ S.maxDeg)
    (hwit : 8 * wit_off.val + 16 ≤ S.witLen)
    (hnoov : 8 * wit_off.val + 15 ≤ Usize.max) :
    ∃ q', ihat.redeem.add_range_constraints inst q wit_off max_shows = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        [rangeCheck16 (fun i : Fin 16 => S.wit q (8 * wit_off.val + i.val))
          (u16ToBitString max_shows)] := by
  set c : Fin 16 → F := fun i => S.wit q (8 * wit_off.val + i.val)
  set m : BitString 16 := u16ToBitString max_shows
  obtain ⟨lvl1, hlvl1, hl1⟩ := range_lvl1_spec S wit_off max_shows hq hwit hnoov
  obtain ⟨lvl2, hlvl2, hl2⟩ := range_lvl2_spec S c m lvl1 hq hl1
  obtain ⟨lvl4, hlvl4, hl4⟩ := range_lvl4_spec S c m lvl2 hq hl2
  have hlen4 : lvl4.val.length = 4 := lvl4.property
  have ha3 := array_index_usize_eq lvl4 3#usize (by change 3 < _; omega)
  have ha2 := array_index_usize_eq lvl4 2#usize (by change 2 < _; omega)
  have ha1 := array_index_usize_eq lvl4 1#usize (by change 1 < _; omega)
  have ha0 := array_index_usize_eq lvl4 0#usize (by change 0 < _; omega)
  obtain ⟨⟨lt_hi, eq_hi⟩, hhi, hhilt, hhieq⟩ :=
    cmp_pair_spec S 8#usize (lvl4.val[(3#usize).val]'(by change 3 < _; omega))
      (lvl4.val[(2#usize).val]'(by change 2 < _; omega)) hq (by decide)
  obtain ⟨qb2, hqb2, hqb2v⟩ :=
    S.bit_lift_spec 8#usize (lvl4.val[(1#usize).val]'(by change 1 < _; omega)).1 hq (by decide)
  obtain ⟨qb4, hqb4, hqb4v⟩ :=
    S.bit_mul_spec 8#usize (lvl4.val[(1#usize).val]'(by change 1 < _; omega)).2
      (lvl4.val[(0#usize).val]'(by change 0 < _; omega)).1 hq (by decide)
  obtain ⟨lt_lo, hltlo, hltlov⟩ := S.bit_add_spec qb2 qb4 hq
  obtain ⟨qb5, hqb5, hqb5v⟩ := S.bit_lift_spec 16#usize lt_hi hq (by decide)
  obtain ⟨qb6, hqb6, hqb6v⟩ := S.bit_mul_spec 16#usize eq_hi lt_lo hq (by decide)
  obtain ⟨lt, hlt, hltv⟩ := S.bit_add_spec qb5 qb6 hq
  obtain ⟨lt_err, hlterr, hlterrv⟩ := S.bit_add_one_spec lt hq
  obtain ⟨qv, hqv, hqvv⟩ := S.bit_to_val_spec lt_err hq
  obtain ⟨q', hq', hinv', hwit', hcon'⟩ := S.add_constraint_spec qv hq hdeg
  refine ⟨q', ?_, hinv', hwit', ?_⟩
  · unfold ihat.redeem.add_range_constraints
    simp only [hlvl1, hlvl2, hlvl4, ha3, ha2, hhi, ha1, ha0, bind_ok]
    generalize lvl4.val[(1#usize).val]'(by change 1 < _; omega) = p1 at hqb2 hqb4 ⊢
    generalize lvl4.val[(0#usize).val]'(by change 0 < _; omega) = p0 at hqb4 ⊢
    rcases p1 with ⟨p1a, p1b⟩
    rcases p0 with ⟨p0a, p0b⟩
    dsimp only at hqb2 hqb4
    simp only [uncurry_apply_pair, hqb2, hqb4, hltlo, hqb5, hqb6, hlt, hlterr, hqv, hq', bind_ok]
  · rw [hcon', hqvv, hlterrv, hltv, hqb5v, hqb6v, hltlov, hqb2v, hqb4v, hhilt, hhieq]
    congr 2
    rw [rangeCheck16_def, ← cmpSlice_four c m, cmpSlice_succ c m 3 0,
      cmpSlice_succ c m 2 (0 + 2 ^ 3), cmpSlice_succ c m 2 0]
    have hs3 := hl4 3 (by omega)
    have hs2 := hl4 2 (by omega)
    have hs1 := hl4 1 (by omega)
    have hs0 := hl4 0 (by omega)
    change (⟨S.bitVal (lvl4.val[3]'(by omega)).1, S.bitVal (lvl4.val[3]'(by omega)).2⟩ : CmpFlag F)
      = cmpSlice c m 2 12 _ at hs3
    change (⟨S.bitVal (lvl4.val[2]'(by omega)).1, S.bitVal (lvl4.val[2]'(by omega)).2⟩ : CmpFlag F)
      = cmpSlice c m 2 8 _ at hs2
    change (⟨S.bitVal (lvl4.val[1]'(by omega)).1, S.bitVal (lvl4.val[1]'(by omega)).2⟩ : CmpFlag F)
      = cmpSlice c m 2 4 _ at hs1
    change (⟨S.bitVal (lvl4.val[0]'(by omega)).1, S.bitVal (lvl4.val[0]'(by omega)).2⟩ : CmpFlag F)
      = cmpSlice c m 2 0 _ at hs0
    simp only [Nat.reducePow, Nat.zero_add, Nat.reduceAdd, ← hs3, ← hs2, ← hs1, ← hs0, cmpPair_lt,
      cmpPair_eq]
    rfl

/-- Over any characteristic-2 ring `F`, when the 16 witness bits are boolean (embedded from
`c : Fin 16 → ZMod 2`), the single constraint appended by `add_range_constraints` vanishes iff
`bitsToNat 16 c < max_shows.val` (for every `max_shows : U16`, including `0` and `65535`). -/
theorem add_range_constraints_bool_iff {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (wit_off : Std.Usize) (max_shows : Std.U16) (c : Fin 16 → ZMod 2)
    (hq : S.inv q) (hdeg : 16 ≤ S.maxDeg)
    (hwit : 8 * wit_off.val + 16 ≤ S.witLen)
    (hnoov : 8 * wit_off.val + 15 ≤ Usize.max)
    (hc : ∀ i : Fin 16, S.wit q (8 * wit_off.val + i.val) = ZMod.castHom (dvd_refl 2) F (c i)) :
    ∃ q' r, ihat.redeem.add_range_constraints inst q wit_off max_shows = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ [r] ∧
      (r = 0 ↔ bitsToNat 16 c < max_shows.val) := by
  obtain ⟨q', hq', hinv', hwit', hcon'⟩ :=
    add_range_constraints_spec S wit_off max_shows hq hdeg hwit hnoov
  refine ⟨q', _, hq', hinv', hwit', hcon', ?_⟩
  have hfun : (fun i : Fin 16 => S.wit q (8 * wit_off.val + i.val)) =
      (ZMod.castHom (dvd_refl 2) F) ∘ c := funext hc
  rw [hfun, ← map_rangeCheck16, castHom_zmod2_eq_zero_iff, rangeCheck16_eq_zero_iff,
    equivFin_u16ToBitString]

/-- On `ZMod 2`, the single constraint appended by `ihat.redeem.add_range_constraints` equals `0`
iff `bitsToNat 16 c < max_shows.val` (for every `max_shows : U16`, including `0` and `65535`). -/
theorem add_range_constraints_iff {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q}
    (wit_off : Std.Usize) (max_shows : Std.U16)
    (hq : S.inv q) (hdeg : 16 ≤ S.maxDeg)
    (hwit : 8 * wit_off.val + 16 ≤ S.witLen)
    (hnoov : 8 * wit_off.val + 15 ≤ Usize.max) :
    ∃ q' r, ihat.redeem.add_range_constraints inst q wit_off max_shows = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ [r] ∧
      (r = 0 ↔ bitsToNat 16 (fun i => S.wit q (8 * wit_off.val + i.val)) < max_shows.val) :=
  add_range_constraints_bool_iff S wit_off max_shows _ hq hdeg hwit hnoov
    (fun _ => (castHom_zmod2_self _).symm)

/-! ### Selector sizing and encoding (`MAX_SELECTOR_BITS`, `selector_bits`, `selector_bytes`,
`encode_selector`) -/

/-- `ihat.MAX_SELECTOR_BITS` evaluates to `30`. -/
theorem max_selector_bits_eq : ihat.MAX_SELECTOR_BITS = .ok 30#usize := by
  rw [ihat.MAX_SELECTOR_BITS.eq_def, circuit.keccak800.OUTPUT_DEGREE.eq_def]
  obtain ⟨z, hz, hzv⟩ := usize_sub_ok (x := 32#usize) (y := 2#usize) (by decide)
  rw [hz]
  exact congrArg Result.ok (UScalar.eq_of_val_eq hzv)

private lemma log2_pred_succ_eq_clog {n : ℕ} (hn : 2 ≤ n) :
    (n - 1).log2 + 1 = Nat.clog 2 n := by
  have hne : n - 1 ≠ 0 := by omega
  have hlo : 2 ^ (n - 1).log2 ≤ n - 1 := Nat.log2_self_le hne
  have hhi : n - 1 < 2 ^ ((n - 1).log2 + 1) := Nat.lt_log2_self
  apply le_antisymm
  · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega))
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)

/-- `ihat.selector_bits` always succeeds and returns `Nat.clog 2 num_anchors.val`
(`= anchorSelectorBits num_anchors.val`). -/
theorem selector_bits_spec (num_anchors : Std.Usize) :
    ∃ k, ihat.selector_bits num_anchors = .ok k ∧ k.val = Nat.clog 2 num_anchors.val := by
  unfold ihat.selector_bits
  by_cases hle : num_anchors ≤ 1#usize
  · have hv : num_anchors.val ≤ 1 := hle
    refine ⟨0#usize, by simp only [ite_eq_left hle], ?_⟩
    rcases Nat.eq_zero_or_pos num_anchors.val with h0 | h1
    · simp [h0]
    · have : num_anchors.val = 1 := by omega
      simp [this]
  · have hgt : 2 ≤ num_anchors.val := by
      have : ¬ num_anchors.val ≤ 1 := hle
      omega
    obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := num_anchors) (y := 1#usize)
      (by change 1 ≤ num_anchors.val; omega)
    have hiv' : i.val = num_anchors.val - 1 := hiv
    have hine : i.val ≠ 0 := by omega
    have hilog_lt : i.val.log2 < 64 := by
      have hbound : i.val < 2 ^ 64 := by
        have hm := i.hmax
        rcases System.Platform.numBits_eq with hs | hs
        · change i.val < 2 ^ System.Platform.numBits at hm; rw [hs] at hm; omega
        · change i.val < 2 ^ System.Platform.numBits at hm; rw [hs] at hm; exact hm
      by_contra hge
      have := (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ i.val.log2)).trans
        (Nat.log2_self_le hine)
      omega
    have hcast_val :
        (UScalar.cast .Usize (UScalar.ofNatCore (ty := .U32) i.val.log2 (by
          change i.val.log2 < 2 ^ 32; omega))).val = i.val.log2 := by
      rw [UScalar.cast_val_eq]
      have hnb : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by omega) usize_numBits_ge
      exact Nat.mod_eq_of_lt (by
        change i.val.log2 < 2 ^ UScalarTy.Usize.numBits; omega)
    have hmax := usize_max_ge
    obtain ⟨k, hk, hkv⟩ := usize_add_ok
      (x := UScalar.cast .Usize (UScalar.ofNatCore (ty := .U32) i.val.log2 (by
        change i.val.log2 < 2 ^ 32; omega)))
      (y := 1#usize)
      (by rw [hcast_val]; change i.val.log2 + 1 ≤ Usize.max; omega)
    refine ⟨k, ?_, ?_⟩
    · simp only [ite_eq_right hle, hi, core.num.Usize.ilog2, dite_eq_right hine, lift, bind_ok]
      exact hk
    · rw [hkv, hcast_val, hiv']
      exact log2_pred_succ_eq_clog hgt

/-- `ihat.selector_bytes` always succeeds and returns `anchorSelectorBytes num_anchors.val`
(`= (Nat.clog 2 num_anchors.val + 7) / 8`). -/
theorem selector_bytes_spec (num_anchors : Std.Usize) :
    ∃ n, ihat.selector_bytes num_anchors = .ok n ∧
      n.val = anchorSelectorBytes num_anchors.val := by
  unfold ihat.selector_bytes
  obtain ⟨k, hk, hkv⟩ := selector_bits_spec num_anchors
  obtain ⟨n, hn, hnv⟩ := spec_to_exists
    (core.num.Usize.div_ceil.spec k 8#usize (by decide))
  refine ⟨n, by simp only [hk, hn, bind_ok], ?_⟩
  rw [hnv, hkv, Nat.ceilDiv_eq_add_pred_div, anchorSelectorBytes, anchorSelectorBits]
  rfl

private lemma clog_le_30_of_le_pow {n : ℕ} (hn : n ≤ 2 ^ 30) : Nat.clog 2 n ≤ 30 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn

private lemma anchorSelectorBytes_le_4 {n : ℕ} (hn : n ≤ 2 ^ 30) :
    anchorSelectorBytes n ≤ 4 := by
  have := clog_le_30_of_le_pow hn
  simp only [anchorSelectorBytes, anchorSelectorBits]
  omega

/-- `ihat.encode_selector` writes the `anchorSelectorBytes num_anchors.val` least-significant
little-endian bytes of `i` into the prefix of `b`, leaving the remainder unchanged. -/
theorem encode_selector_spec (b : Slice Std.U8) (num_anchors i : Std.Usize)
    (hna : num_anchors.val ≤ 2 ^ 30) (hi : i.val < 2 ^ 32)
    (hb : anchorSelectorBytes num_anchors.val ≤ b.val.length) :
    ∃ b', ihat.encode_selector b num_anchors i = .ok b' ∧
      ∃ hlen : b'.val.length = b.val.length,
        (∀ (j : ℕ) (hj : j < 8 * anchorSelectorBytes num_anchors.val),
          (b'.val[j / 8]'(by omega)).val.testBit (j % 8) = i.val.testBit j) ∧
        b'.val.drop (anchorSelectorBytes num_anchors.val) =
          b.val.drop (anchorSelectorBytes num_anchors.val) := by
  obtain ⟨n, hn, hnv⟩ := selector_bytes_spec num_anchors
  have hn4 : n.val ≤ 4 := hnv ▸ anchorSelectorBytes_le_4 hna
  have hnb : n.val ≤ b.length := by change n.val ≤ b.val.length; omega
  set i1 : Std.U32 := UScalar.cast .U32 i
  set le : Aeneas.Std.Array Std.U8 4#usize := core.num.U32.to_le_bytes i1
  have hle_len : le.val.length = 4 := le.property
  have hle_slice_len : n.val ≤ le.to_slice.length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val, hle_len]; exact hn4
  unfold ihat.encode_selector
  simp only [hn, lift, bind_ok, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, ite_eq_left hnb,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [ite_eq_left hle_slice_len]
  simp only [bind_ok, core.slice.Slice.copy_from_slice]
  have hlen_eq :
      (Slice.from (List.slice 0 n.val b.val) (by
        have := b.property; simp only [List.slice, List.drop_zero, Nat.sub_zero, List.length_take]
        omega)).len =
      (Slice.from (List.slice 0 n.val le.to_slice.val) (by
        have := usize_max_ge
        simp only [Array.to_slice, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero,
          List.length_take, hle_len]; omega)).len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len, Usize.ofNatCore_val_eq, Slice.from_val, Array.to_slice, List.slice,
      List.drop_zero, Nat.sub_zero, List.length_take, hle_len]
    omega
  simp only [uncurry_apply_pair]
  rw [ite_eq_left hlen_eq]
  simp only [bind_ok]
  have hval_eq : b.val.setSlice! 0 (List.slice 0 n.val le.to_slice.val) =
      le.val.take n.val ++ b.val.drop n.val := by
    simp only [Array.to_slice, Slice.from_val, List.setSlice!, List.slice, List.take_zero,
      List.drop_zero, Nat.sub_zero, List.nil_append, List.length_take, hle_len, Nat.zero_add,
      show min n.val 4 = n.val by omega, show min n.val b.val.length = n.val by omega,
      List.take_take, Nat.min_self]
  refine ⟨_, rfl, by simp only [Slice.from_val, List.length_setSlice!], ?_, ?_⟩
  · intro j hj
    have hjb : j / 8 < n.val := by omega
    have hjm : j % 8 < 8 := Nat.mod_lt j (by omega)
    have hle_eq : core.num.U32.to_le_bytes (UScalar.cast .U32 i) = le := rfl
    simp only [Slice.from_val, hle_eq, hval_eq]
    rw [List.getElem_append_left (by simp only [List.length_take, hle_len]; omega),
      List.getElem_take]
    simp only [le, core.num.U32.to_le_bytes, Array.from_val, List.getElem_map]
    have htb := BitVec.toLEBytes_getElem_testBit i1.bv (j / 8) (j % 8)
      (by rw [BitVec.toLEBytes_length]; change j / 8 < 4; omega)
      ⟨hjm, by omega⟩
    have hi1v : i1.bv.toNat = i.val := by
      change i1.val = i.val
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt hi
    have hget_bv : i1.bv[8 * (j / 8) + j % 8]'(by omega) = i.val.testBit j := by
      rw [BitVec.getElem_eq_testBit_toNat, hi1v, Nat.div_add_mod]
    exact htb.trans hget_bv
  · have hle_eq : core.num.U32.to_le_bytes (UScalar.cast .U32 i) = le := rfl
    simp only [Slice.from_val, hle_eq, hval_eq, ← hnv]
    rw [List.drop_append_of_le_length (by simp only [List.length_take, hle_len]; omega),
      List.drop_eq_nil_of_le (by simp only [List.length_take, hle_len]; omega), List.nil_append]

/-! ### Strict index bound (`lt_step`, `lt_advance`, `constrain_index_lt`) -/

/-- `ihat.lt_step` computes one little-endian strict less-than step matching `ltStep` in
`SparseCarryAndRange` whenever `E.val = D.val + 1`. -/
theorem lt_step_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize)
    (lt : voleith.qs.QsBit Mac D) (idx_bit : voleith.qs.QsBit Mac 1#usize) (bound_bit : Bool)
    (hq : S.inv q) (hE : E.val = D.val + 1) :
    ∃ r, ihat.lt_step E inst q lt idx_bit bound_bit = .ok r ∧
      S.bitVal r = (if bound_bit then (S.bitVal idx_bit + 1) + S.bitVal idx_bit * S.bitVal lt
        else (S.bitVal idx_bit + 1) * S.bitVal lt) := by
  unfold ihat.lt_step
  obtain ⟨not_idx, hni, hniv⟩ := S.bit_add_one_spec idx_bit hq
  cases bound_bit with
  | true =>
    obtain ⟨qb, hqb, hqbv⟩ := S.bit_lift_spec E not_idx hq (by change 1 ≤ E.val; omega)
    obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_mul_spec E idx_bit lt hq
      (by change E.val = 1 + D.val; omega)
    obtain ⟨r, hr, hrv⟩ := S.bit_add_spec qb qb1 hq
    exact ⟨r, by simp only [hni, hqb, hqb1, hr, ↓reduceIte, bind_ok],
      by simp only [↓reduceIte, hrv, hqbv, hniv, hqb1v]⟩
  | false =>
    obtain ⟨r, hr, hrv⟩ := S.bit_mul_spec E not_idx lt hq
      (by change E.val = 1 + D.val; omega)
    exact ⟨r, by simp only [hni, hr, Bool.false_eq_true, ↓reduceIte, bind_ok],
      by simp only [Bool.false_eq_true, ↓reduceIte, hrv, hniv]⟩

/-- `ihat.lt_advance` advances an `ltChain` accumulator from degree `D` to `E = D + 1`, emitting
the final constraint `ltChain k bits num_anchors + 1 = 0` when `bits.val.length = E.val`. -/
theorem lt_advance_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (lt : voleith.qs.QsBit Mac D)
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hD : D.val < bits.val.length)
    (hD32 : D.val < 32) (hdeg : E.val ≤ S.maxDeg)
    (hlt : S.bitVal lt = ltChain D.val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    (bits.val.length = E.val ∧ ∃ q',
        ihat.lt_advance E inst q lt bits num_anchors = .ok (none, q') ∧
        S.inv q' ∧ S.wit q' = S.wit q ∧
        S.constraints q' = S.constraints q ++
          [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val]) num_anchors.val + 1]) ∨
    (E.val < bits.val.length ∧ ∃ next,
        ihat.lt_advance E inst q lt bits num_anchors = .ok (some next, q) ∧
        S.bitVal next = ltChain E.val
          (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) := by
  unfold ihat.lt_advance
  have hqb := slice_index_usize_eq bits D hD
  have hnb := usize_numBits_ge
  obtain ⟨sh, hsh, hshv, _⟩ := spec_to_exists
    (UScalar.ShiftRight_spec num_anchors D (by omega))
  obtain ⟨next, hnext, hnextv⟩ := lt_step_spec S E lt (bits.val[D.val]'hD)
    (decide ((sh &&& 1#usize) = 1#usize)) hq hE
  have htb : decide ((sh &&& 1#usize) = 1#usize) = num_anchors.val.testBit D.val := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, uscalar_and_one_eq_one_iff sh 1#usize rfl, hshv,
      nat_shr_and_one_eq_one]
  have hnext_chain : S.bitVal next = ltChain E.val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val := by
    rw [ltChain_congr hE _ (fun i : Fin (D.val + 1) => S.bitVal (bits.val[i.val]'(by omega)))
      (fun _ _ _ => rfl)]
    rw [ltChain_succ, ltStep_def, hnextv, htb, hlt]
    simp only [Fin.val_castSucc, Fin.val_last]
  simp only [hqb, hsh, lift, hnext, bind_ok]
  by_cases heq : Slice.len bits = E
  · have hlen : bits.val.length = E.val := congrArg UScalar.val heq
    obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_add_one_spec next hq
    obtain ⟨qv, hqv, hqvv⟩ := S.bit_to_val_spec qb1 hq
    obtain ⟨q1, hq1, hinv1, hwit1, hcon1⟩ := S.add_constraint_spec qv hq hdeg
    left
    refine ⟨hlen, q1, by simp only [ite_eq_left heq, hqb1, hqv, hq1, bind_ok],
      hinv1, hwit1, ?_⟩
    rw [hcon1, hqvv, hqb1v, hnext_chain]
    congr 2
    exact congrArg (· + 1) (ltChain_congr hlen.symm
      (fun i => S.bitVal (bits.val[i.val]'(by omega)))
      (fun i => S.bitVal bits.val[i.val]) (fun _ _ _ => rfl) _)
  · have hne : bits.val.length ≠ E.val := fun h => heq (UScalar.eq_of_val_eq h)
    right
    exact ⟨by omega, next, by simp only [ite_eq_right heq], hnext_chain⟩

private def LtPost {Q Mac F : Type} [CommRing F] [CharP F 2] {inst : voleith.qs.Qs Q Mac}
    (S : QsSemantics inst F) (q : Q) (bits : Slice (voleith.qs.QsBit Mac 1#usize))
    (bound : ℕ) (E : Std.Usize)
    (res : Result (Option (voleith.qs.QsBit Mac E) × Q)) : Prop :=
  (∃ q', res = .ok (none, q') ∧ S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val]) bound + 1]) ∨
  (∃ hE : E.val < bits.val.length, ∃ lt', res = .ok (some lt', q) ∧
      S.bitVal lt' = ltChain E.val
        (fun i => S.bitVal (bits.val[i.val]'(by omega))) bound)

private lemma lt_advance_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (lt : voleith.qs.QsBit Mac D)
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hD : D.val < bits.val.length)
    (hD32 : D.val < 32) (hdeg : E.val ≤ S.maxDeg)
    (hlt : S.bitVal lt = ltChain D.val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val E (ihat.lt_advance E inst q lt bits num_anchors) := by
  rcases lt_advance_spec S E lt bits num_anchors hq hE hD hD32 hdeg hlt with
    ⟨_, h⟩ | ⟨hlt', h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hlt', h⟩

private lemma lt_post_bind {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F} {q : Q}
    {bits : Slice (voleith.qs.QsBit Mac 1#usize)} {bound : ℕ} {D E : Std.Usize}
    {m : Result (Option (voleith.qs.QsBit Mac D) × Q)}
    {f : Option (voleith.qs.QsBit Mac D) × Q → Result (Option (voleith.qs.QsBit Mac E) × Q)}
    (hm : LtPost S q bits bound D m)
    (hnone : ∀ q1, f (none, q1) = Result.ok (none, q1))
    (hsome : ∀ (hD : D.val < bits.val.length) (lt : voleith.qs.QsBit Mac D),
      S.bitVal lt = ltChain D.val (fun i => S.bitVal (bits.val[i.val]'(by omega))) bound →
      LtPost S q bits bound E (f (some lt, q))) :
    LtPost S q bits bound E (m >>= f) := by
  rcases hm with ⟨q', hq', hrest⟩ | ⟨hD, lt', hlt', hv⟩
  · exact Or.inl ⟨q', by simp only [hq', bind_tc_ok, hnone], hrest⟩
  · simpa only [hlt', bind_tc_ok] using hsome hD lt' hv

private lemma lt_post_eta {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F} {q : Q}
    {bits : Slice (voleith.qs.QsBit Mac 1#usize)} {bound : ℕ} {E : Std.Usize}
    {m : Result (Option (voleith.qs.QsBit Mac E) × Q)}
    {f : Option (voleith.qs.QsBit Mac E) × Q → Result (Option (voleith.qs.QsBit Mac E) × Q)}
    (hm : LtPost S q bits bound E m)
    (hnone : ∀ q1, f (none, q1) = Result.ok (none, q1))
    (hsome : ∀ lt1 q1, f (some lt1, q1) = Result.ok (some lt1, q1)) :
    LtPost S q bits bound E (m >>= f) :=
  lt_post_bind hm hnone fun hE lt hv => Or.inr ⟨hE, lt, hsome lt q, hv⟩

private lemma lt_chunk_1_6_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (1#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 1#usize)
    (hlt : S.bitVal lt = ltChain (1#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 6#usize (ihat.lt_chunk_1_6 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_1_6
  refine lt_post_bind (lt_advance_post S 2#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 2 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 3#usize lt bits num_anchors hq rfl h (by decide)
    (by change 3 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 4#usize lt bits num_anchors hq rfl h (by decide)
    (by change 4 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 5#usize lt bits num_anchors hq rfl h (by decide)
    (by change 5 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 6#usize lt bits num_anchors hq rfl h (by decide)
    (by change 6 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

private lemma lt_chunk_6_11_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (6#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 6#usize)
    (hlt : S.bitVal lt = ltChain (6#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 11#usize (ihat.lt_chunk_6_11 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_6_11
  refine lt_post_bind (lt_advance_post S 7#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 7 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 8#usize lt bits num_anchors hq rfl h (by decide)
    (by change 8 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 9#usize lt bits num_anchors hq rfl h (by decide)
    (by change 9 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 10#usize lt bits num_anchors hq rfl h (by decide)
    (by change 10 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 11#usize lt bits num_anchors hq rfl h (by decide)
    (by change 11 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

private lemma lt_chunk_11_16_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (11#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 11#usize)
    (hlt : S.bitVal lt = ltChain (11#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 16#usize (ihat.lt_chunk_11_16 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_11_16
  refine lt_post_bind (lt_advance_post S 12#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 12 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 13#usize lt bits num_anchors hq rfl h (by decide)
    (by change 13 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 14#usize lt bits num_anchors hq rfl h (by decide)
    (by change 14 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 15#usize lt bits num_anchors hq rfl h (by decide)
    (by change 15 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 16#usize lt bits num_anchors hq rfl h (by decide)
    (by change 16 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

private lemma lt_chunk_16_21_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (16#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 16#usize)
    (hlt : S.bitVal lt = ltChain (16#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 21#usize (ihat.lt_chunk_16_21 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_16_21
  refine lt_post_bind (lt_advance_post S 17#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 17 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 18#usize lt bits num_anchors hq rfl h (by decide)
    (by change 18 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 19#usize lt bits num_anchors hq rfl h (by decide)
    (by change 19 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 20#usize lt bits num_anchors hq rfl h (by decide)
    (by change 20 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 21#usize lt bits num_anchors hq rfl h (by decide)
    (by change 21 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

private lemma lt_chunk_21_26_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (21#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 21#usize)
    (hlt : S.bitVal lt = ltChain (21#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 26#usize (ihat.lt_chunk_21_26 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_21_26
  refine lt_post_bind (lt_advance_post S 22#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 22 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 23#usize lt bits num_anchors hq rfl h (by decide)
    (by change 23 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 24#usize lt bits num_anchors hq rfl h (by decide)
    (by change 24 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 25#usize lt bits num_anchors hq rfl h (by decide)
    (by change 25 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 26#usize lt bits num_anchors hq rfl h (by decide)
    (by change 26 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

private lemma lt_chunk_26_30_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hdeg : 30 ≤ S.maxDeg) (hD : (26#usize).val < bits.val.length)
    (lt : voleith.qs.QsBit Mac 26#usize)
    (hlt : S.bitVal lt = ltChain (26#usize).val
      (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val) :
    LtPost S q bits num_anchors.val 30#usize (ihat.lt_chunk_26_30 inst q lt bits num_anchors) := by
  unfold ihat.lt_chunk_26_30
  refine lt_post_bind (lt_advance_post S 27#usize lt bits num_anchors hq rfl hD (by decide)
    (by change 27 ≤ _; omega) hlt) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 28#usize lt bits num_anchors hq rfl h (by decide)
    (by change 28 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  refine lt_post_bind (lt_advance_post S 29#usize lt bits num_anchors hq rfl h (by decide)
    (by change 29 ≤ _; omega) hv) (fun _ => rfl) fun h lt hv => ?_
  exact lt_post_eta (lt_advance_post S 30#usize lt bits num_anchors hq rfl h (by decide)
    (by change 30 ≤ _; omega) hv) (fun _ => rfl) (fun _ _ => rfl)

/-- `ihat.constrain_index_lt` succeeds for all `1 ≤ num_anchors.val ≤ 2 ^ 30`, appending no
constraint when `num_anchors` is a power of two and the single constraint
`ltChain k bits num_anchors + 1` otherwise. -/
theorem constrain_index_lt_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (hq : S.inv q) (hlo : 1 ≤ num_anchors.val) (hhi : num_anchors.val ≤ 2 ^ 30)
    (hlen : bits.val.length = Nat.clog 2 num_anchors.val) (hdeg : 30 ≤ S.maxDeg) :
    ∃ q' newC, ihat.constrain_index_lt inst q bits num_anchors = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      newC = (if num_anchors.val = 2 ^ Nat.clog 2 num_anchors.val then []
        else [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val])
          num_anchors.val + 1]) := by
  unfold ihat.constrain_index_lt
  simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, bind_ok]
  by_cases hpow : num_anchors.val.isPowerOfTwo
  · have hpow' : num_anchors.val = 2 ^ Nat.clog 2 num_anchors.val :=
      (isPowerOfTwo_iff_eq_two_pow_clog _).mp hpow
    refine ⟨q, [], by simp only [decide_eq_true hpow, ↓reduceIte], hq, rfl,
      (List.append_nil _).symm, by simp only [ite_eq_left hpow']⟩
  · have hnpow : num_anchors.val ≠ 2 ^ Nat.clog 2 num_anchors.val :=
      mt (isPowerOfTwo_iff_eq_two_pow_clog _).mpr hpow
    have hge3 : 3 ≤ num_anchors.val := by
      by_contra hlt3
      have : num_anchors.val = 1 ∨ num_anchors.val = 2 := by omega
      rcases this with h1 | h2
      · exact hnpow (by simp [h1])
      · exact hnpow (by rw [h2]; show 2 = 2 ^ Nat.clog 2 2; decide)
    have hlen_gt1 : (1#usize).val < bits.val.length := by
      rw [hlen]; change 1 < Nat.clog 2 num_anchors.val
      exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
    have hlen_le30 : bits.val.length ≤ 30 := hlen ▸ clog_le_30_of_le_pow hhi
    have hbit0 : (num_anchors &&& 1#usize) = 1#usize ↔ num_anchors.val.testBit 0 = true := by
      rw [uscalar_and_one_eq_one_iff num_anchors 1#usize rfl, Nat.and_one_is_mod,
        Nat.testBit_zero, decide_eq_true_eq]
    have hinit : ∃ lt0 : voleith.qs.QsBit Mac 1#usize,
        (if (num_anchors &&& 1#usize) = 1#usize then do
            let qb ← Slice.index_usize bits 0#usize
            inst.bit_add_one q qb
          else inst.bit_const 1#usize q false) = .ok lt0 ∧
        S.bitVal lt0 = ltChain (1#usize).val
          (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val := by
      by_cases hb0 : (num_anchors &&& 1#usize) = 1#usize
      · have hidx0 := slice_index_usize_eq bits 0#usize (by change 0 < _; omega)
        obtain ⟨lt0, hlt0, hlt0v⟩ := S.bit_add_one_spec
          (bits.val[(0#usize).val]'(by change 0 < _; omega)) hq
        refine ⟨lt0, by simp only [ite_eq_left hb0, hidx0, hlt0, bind_ok], ?_⟩
        change S.bitVal lt0 = ltChain 1 _ num_anchors.val
        simp only [ltChain_succ, ltChain_zero, ltStep_def, hbit0.mp hb0, ↓reduceIte, mul_zero,
          add_zero, hlt0v]
        rfl
      · obtain ⟨lt0, hlt0, hlt0v⟩ := S.bit_const_spec (D := 1#usize) (b := false) hq
        refine ⟨lt0, by simp only [ite_eq_right hb0, hlt0], ?_⟩
        change S.bitVal lt0 = ltChain 1 _ num_anchors.val
        have hf : num_anchors.val.testBit 0 = false := Bool.eq_false_iff.mpr (mt hbit0.mpr hb0)
        simp only [ltChain_succ, ltChain_zero, ltStep_def, hf, Bool.false_eq_true, ↓reduceIte,
          mul_zero, hlt0v,
          boolToRing]
    obtain ⟨lt0, hlt0, hlt0v⟩ := hinit
    simp only [decide_eq_false hpow, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, hlt0]
    have hdone : ∀ {E : Std.Usize} {m : Result (Option (voleith.qs.QsBit Mac E) × Q)}
        {f : Option (voleith.qs.QsBit Mac E) × Q → Result Q},
        LtPost S q bits num_anchors.val E m →
        (∀ q1, f (none, q1) = Result.ok q1) →
        (∀ (hE : E.val < bits.val.length) (lt : voleith.qs.QsBit Mac E),
          S.bitVal lt = ltChain E.val
            (fun i => S.bitVal (bits.val[i.val]'(by omega))) num_anchors.val →
          ∃ q', f (some lt, q) = .ok q' ∧ S.inv q' ∧ S.wit q' = S.wit q ∧
            S.constraints q' = S.constraints q ++
              [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val])
                num_anchors.val + 1]) →
        ∃ q', (m >>= f) = .ok q' ∧ S.inv q' ∧ S.wit q' = S.wit q ∧
          S.constraints q' = S.constraints q ++
            [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val])
              num_anchors.val + 1] := by
      intro E m f hm hnone hsome
      rcases hm with ⟨q', hq', hr⟩ | ⟨hE, lt', hlt', hv⟩
      · exact ⟨q', by simp only [hq', bind_tc_ok, hnone], hr⟩
      · simpa only [hlt', bind_tc_ok] using hsome hE lt' hv
    suffices hres : ∃ q', _ = Result.ok q' ∧ S.inv q' ∧ S.wit q' = S.wit q ∧
        S.constraints q' = S.constraints q ++
          [ltChain bits.val.length (fun i => S.bitVal bits.val[i.val]) num_anchors.val + 1] by
      obtain ⟨q', hq', hinv', hwit', hcon'⟩ := hres
      exact ⟨q', _, hq', hinv', hwit', hcon', by simp only [ite_eq_right hnpow]⟩
    refine hdone (lt_chunk_1_6_post S bits num_anchors hq hdeg hlen_gt1 lt0 hlt0v) (fun _ => rfl)
      fun h lt hv => ?_
    refine hdone (lt_chunk_6_11_post S bits num_anchors hq hdeg h lt hv) (fun _ => rfl)
      fun h lt hv => ?_
    refine hdone (lt_chunk_11_16_post S bits num_anchors hq hdeg h lt hv) (fun _ => rfl)
      fun h lt hv => ?_
    refine hdone (lt_chunk_16_21_post S bits num_anchors hq hdeg h lt hv) (fun _ => rfl)
      fun h lt hv => ?_
    refine hdone (lt_chunk_21_26_post S bits num_anchors hq hdeg h lt hv) (fun _ => rfl)
      fun h lt hv => ?_
    rcases lt_chunk_26_30_post S bits num_anchors hq hdeg h lt hv with
      ⟨q6, hq6, hinv6, hwit6, hcon6⟩ | ⟨hgt30, _⟩
    · refine ⟨q6, ?_, hinv6, hwit6, hcon6⟩
      simp only [uncurry_apply_pair, hq6, bind_ok, core.option.Option.is_some, Option.isSome_none,
        massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    · exact absurd hgt30 (by change ¬ 30 < bits.val.length; omega)

/-- For boolean selector bits over any characteristic-2 ring `F`, the constraints emitted by
`ihat.constrain_index_lt` all vanish iff
`bitsToNat (Nat.clog 2 num_anchors.val) b < num_anchors.val` (equivalently,
`constrainIndexLt num_anchors.val b`). -/
theorem constrain_index_lt_iff {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (num_anchors : Std.Usize)
    (b : Fin (Nat.clog 2 num_anchors.val) → ZMod 2)
    (hq : S.inv q) (hlo : 1 ≤ num_anchors.val) (hhi : num_anchors.val ≤ 2 ^ 30)
    (hlen : bits.val.length = Nat.clog 2 num_anchors.val) (hdeg : 30 ≤ S.maxDeg)
    (hb : ∀ i : Fin (Nat.clog 2 num_anchors.val),
      S.bitVal (bits.val[i.val]'(by omega)) = ZMod.castHom (dvd_refl 2) F (b i)) :
    ∃ q' newC, ihat.constrain_index_lt inst q bits num_anchors = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔ bitsToNat (Nat.clog 2 num_anchors.val) b < num_anchors.val) := by
  obtain ⟨q', newC, hq', hinv', hwit', hcon', hnewC⟩ :=
    constrain_index_lt_spec S bits num_anchors hq hlo hhi hlen hdeg
  refine ⟨q', newC, hq', hinv', hwit', hcon', ?_⟩
  rw [← constrainIndexLt_iff, constrainIndexLt, hnewC]
  split_ifs with hpow
  · simp only [List.not_mem_nil, false_implies, forall_const]
  · simp only [List.mem_singleton, forall_eq]
    have hmap : ltChain bits.val.length (fun i => S.bitVal bits.val[i.val]) num_anchors.val =
        ZMod.castHom (dvd_refl 2) F (ltChain (Nat.clog 2 num_anchors.val) b num_anchors.val) := by
      rw [map_ltChain]
      exact ltChain_congr hlen _ _ (fun i _ h₂ => hb ⟨i, h₂⟩) _
    rw [hmap, show (1 : F) = ZMod.castHom (dvd_refl 2) F 1 from (map_one _).symm,
      ← map_add, castHom_zmod2_eq_zero_iff]

/-! ### Full selector constraints (`add_selector_constraints`) -/

private lemma selector_loop0_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (wit_off_b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (q : Q)
    (bits : alloc.vec.Vec (voleith.qs.QsBit Mac 1#usize))
    (hq : S.inv q) (hdeg : 2 ≤ S.maxDeg)
    (hle : iter.start.val ≤ iter.end.val)
    (hwit : 8 * wit_off_b.val + iter.end.val ≤ S.witLen)
    (hnoov : 8 * wit_off_b.val + iter.end.val ≤ Usize.max)
    (hblen : bits.val.length = iter.start.val)
    (hbval : ∀ j (hj : j < bits.val.length),
      S.bitVal bits.val[j] = S.wit q (8 * wit_off_b.val + j)) :
    ∃ q' bits' newC,
      ihat.add_selector_constraints_loop0 inst iter q wit_off_b bits = .ok (q', bits') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      bits'.val.length = iter.end.val ∧
      (∀ j (hj : j < bits'.val.length),
        S.bitVal bits'.val[j] = S.wit q (8 * wit_off_b.val + j)) ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        ∀ j, iter.start.val ≤ j → j < iter.end.val →
          bitConstraint (S.wit q (8 * wit_off_b.val + j))) := by
  unfold ihat.add_selector_constraints_loop0
  rw [loop.eq_def]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨⟨o, iter1⟩, hnext, ho, hstart1, hend1⟩ := spec_to_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    subst ho
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_b)
      (by change 8 * wit_off_b.val ≤ Usize.max; omega)
    have hiv' : i.val = 8 * wit_off_b.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := iter.start) (by omega)
    obtain ⟨bj, hbj, hbjv⟩ := S.witness_bit_spec hq (i := i1) (by omega)
    obtain ⟨q1, hq1, hinv1, hwit1, hcon1⟩ := S.add_bit_constraint_spec bj hq hdeg
    obtain ⟨bits1, hbits1, hbits1v⟩ := spec_to_exists
      (alloc.vec.Vec.push_spec bits bj (by omega))
    have hbody : ihat.add_selector_constraints_loop0.body inst wit_off_b iter q bits =
        Result.ok (ControlFlow.cont (iter1, q1, bits1)) := by
      unfold ihat.add_selector_constraints_loop0.body
      simp only [hnext, bind_ok, uncurry_apply_pair, hi, hi1, hbj, hq1, hbits1]
    simp only [hbody, bind_ok]
    have hblen1 : bits1.val.length = iter1.start.val := by
      rw [hbits1v, List.length_append, List.length_singleton, hblen, hstart1]
    have hbval1 : ∀ j (hj : j < bits1.val.length),
        S.bitVal bits1.val[j] = S.wit q1 (8 * wit_off_b.val + j) := by
      intro j hj
      rw [hwit1]
      simp only [hbits1v]
      by_cases hjb : j < bits.val.length
      · rw [List.getElem_append_left hjb]; exact hbval j hjb
      · have hjeq : j = bits.val.length := by
          rw [hbits1v, List.length_append, List.length_singleton] at hj; omega
        subst hjeq
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, hbjv, hi1v, hiv', hblen]
    have hrec := selector_loop0_spec S wit_off_b iter1 q1 bits1 hinv1 hdeg
      (by rw [hend1, hstart1]; omega) (by rwa [hend1]) (by rwa [hend1]) hblen1 hbval1
    obtain ⟨q', bits', newC', hloop', hinv', hwit', hlen', hval', hcon', hiff'⟩ := hrec
    refine ⟨q', bits', (S.bitVal bj * (S.bitVal bj + 1)) :: newC', hloop', hinv',
      hwit'.trans hwit1, hend1 ▸ hlen', fun j hj => hwit1 ▸ hval' j hj, ?_, ?_⟩
    · rw [hcon', hcon1, List.append_assoc, List.singleton_append]
    · simp only [List.mem_cons, forall_eq_or_imp, hiff', hwit1, hstart1, hend1, hbjv, hi1v, hiv']
      constructor
      · rintro ⟨h0, hrest⟩ j hs he
        rcases eq_or_lt_of_le hs with rfl | hgt
        · exact h0
        · exact hrest j (by omega) he
      · intro hall
        exact ⟨hall iter.start.val (le_refl _) hlt, fun j hs he => hall j (by omega) he⟩
  · have hge : iter.start.val ≥ iter.end.val := by omega
    have heq : iter.start.val = iter.end.val := by omega
    obtain ⟨⟨o, iter1⟩, hnext, ho, _⟩ := spec_to_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter hge)
    subst ho
    have hbody : ihat.add_selector_constraints_loop0.body inst wit_off_b iter q bits =
        Result.ok (ControlFlow.done (q, bits)) := by
      unfold ihat.add_selector_constraints_loop0.body
      simp only [hnext, bind_ok]
      rfl
    refine ⟨q, bits, [], by simp only [hbody, bind_ok], hq, rfl, hblen.trans heq, hbval,
      (List.append_nil _).symm, ?_⟩
    simp only [List.not_mem_nil, false_implies, forall_const, true_iff]
    intro j hs he; omega
termination_by iter.end.val - iter.start.val
decreasing_by rw [hend1, hstart1]; omega

private lemma selector_loop1_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    (wit_off_b : Std.Usize) (iter : core.ops.range.Range Std.Usize) (q : Q)
    (hq : S.inv q) (hdeg : 1 ≤ S.maxDeg)
    (hwit : 8 * wit_off_b.val + iter.end.val ≤ S.witLen)
    (hnoov : 8 * wit_off_b.val + iter.end.val ≤ Usize.max) :
    ∃ q' newC,
      ihat.add_selector_constraints_loop1 inst iter q wit_off_b = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        ∀ j, iter.start.val ≤ j → j < iter.end.val →
          S.wit q (8 * wit_off_b.val + j) = 0) := by
  unfold ihat.add_selector_constraints_loop1
  rw [loop.eq_def]
  by_cases hlt : iter.start.val < iter.end.val
  · obtain ⟨⟨o, iter1⟩, hnext, ho, hstart1, hend1⟩ := spec_to_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter hlt)
    subst ho
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_b)
      (by change 8 * wit_off_b.val ≤ Usize.max; omega)
    have hiv' : i.val = 8 * wit_off_b.val := hiv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := iter.start) (by omega)
    obtain ⟨z, hz, hzv⟩ := S.witness_bit_spec hq (i := i1) (by omega)
    obtain ⟨qv, hqv, hqvv⟩ := S.bit_to_val_spec z hq
    obtain ⟨q1, hq1, hinv1, hwit1, hcon1⟩ := S.add_constraint_spec qv hq hdeg
    have hbody : ihat.add_selector_constraints_loop1.body inst wit_off_b iter q =
        Result.ok (ControlFlow.cont (iter1, q1)) := by
      unfold ihat.add_selector_constraints_loop1.body
      simp only [hnext, bind_ok, uncurry_apply_pair, hi, hi1, hz, hqv, hq1]
    simp only [hbody, bind_ok]
    obtain ⟨q', newC', hloop', hinv', hwit', hcon', hiff'⟩ :=
      selector_loop1_spec S wit_off_b iter1 q1 hinv1 hdeg (by rwa [hend1]) (by rwa [hend1])
    refine ⟨q', S.valVal qv :: newC', hloop', hinv', hwit'.trans hwit1, ?_, ?_⟩
    · rw [hcon', hcon1, List.append_assoc, List.singleton_append]
    · simp only [List.mem_cons, forall_eq_or_imp, hiff', hwit1, hstart1, hend1, hqvv, hzv, hi1v,
        hiv']
      constructor
      · rintro ⟨h0, hrest⟩ j hs he
        rcases eq_or_lt_of_le hs with rfl | hgt
        · exact h0
        · exact hrest j (by omega) he
      · intro hall
        exact ⟨hall iter.start.val (le_refl _) hlt, fun j hs he => hall j (by omega) he⟩
  · have hge : iter.start.val ≥ iter.end.val := by omega
    obtain ⟨⟨o, iter1⟩, hnext, ho, _⟩ := spec_to_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter hge)
    subst ho
    have hbody : ihat.add_selector_constraints_loop1.body inst wit_off_b iter q =
        Result.ok (ControlFlow.done q) := by
      unfold ihat.add_selector_constraints_loop1.body
      simp only [hnext, bind_ok]
      rfl
    refine ⟨q, [], by simp only [hbody, bind_ok], hq, rfl, (List.append_nil _).symm, ?_⟩
    simp only [List.not_mem_nil, false_implies, forall_const, true_iff]
    intro j hs he; omega
termination_by iter.end.val - iter.start.val
decreasing_by rw [hend1, hstart1]; omega

/-- Over any characteristic-2 commutative ring `F`, `ihat.add_selector_constraints` returns the
`k = Nat.clog 2 num_anchors.val` selector-bit wires and appends constraints that all vanish iff
every selector bit satisfies `bitConstraint`, every padding bit in `k .. 8 * anchorSelectorBytes`
is `0`, and (when `num_anchors` is not a power of two) `ltChain k w num_anchors + 1 = 0`. -/
theorem add_selector_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (num_anchors wit_off_b : Std.Usize)
    (hq : S.inv q) (hlo : 1 ≤ num_anchors.val) (hhi : num_anchors.val ≤ 2 ^ 30)
    (hdeg : 30 ≤ S.maxDeg)
    (hwit : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ S.witLen)
    (hnoov : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ Usize.max) :
    ∃ bits q' newC,
      ihat.add_selector_constraints inst q num_anchors wit_off_b = .ok (bits, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      bits.val.length = Nat.clog 2 num_anchors.val ∧
      (∀ j (hj : j < bits.val.length),
        S.bitVal bits.val[j] = S.wit q (8 * wit_off_b.val + j)) ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        (∀ j : Fin (Nat.clog 2 num_anchors.val),
          bitConstraint (S.wit q (8 * wit_off_b.val + j.val))) ∧
        (∀ j, Nat.clog 2 num_anchors.val ≤ j →
          j < 8 * anchorSelectorBytes num_anchors.val →
          S.wit q (8 * wit_off_b.val + j) = 0) ∧
        (num_anchors.val ≠ 2 ^ Nat.clog 2 num_anchors.val →
          ltChain (Nat.clog 2 num_anchors.val)
            (fun j => S.wit q (8 * wit_off_b.val + j.val)) num_anchors.val + 1 = 0)) := by
  unfold ihat.add_selector_constraints
  obtain ⟨k, hk, hkv⟩ := selector_bits_spec num_anchors
  have hk30 : k ≤ 30#usize := by
    change k.val ≤ 30; rw [hkv]; exact clog_le_30_of_le_pow hhi
  obtain ⟨nb, hnb, hnbv⟩ := selector_bytes_spec num_anchors
  have hnb4 : nb.val ≤ 4 := hnbv ▸ anchorSelectorBytes_le_4 hhi
  have hmax := usize_max_ge
  obtain ⟨total, htot, htotv⟩ := usize_mul_ok (x := 8#usize) (y := nb)
    (by change 8 * nb.val ≤ Usize.max; omega)
  have htotv' : total.val = 8 * anchorSelectorBytes num_anchors.val := by
    change total.val = 8 * nb.val at htotv; rw [htotv, hnbv]
  have hk_le_tot : k.val ≤ total.val := by
    rw [hkv, htotv', anchorSelectorBytes, anchorSelectorBits]; omega
  obtain ⟨q1, bits1, c0, hl0, hinv1, hwit1, hlen1, hval1, hcon1, hiff0⟩ :=
    selector_loop0_spec S wit_off_b { start := 0#usize, «end» := k } q
      (alloc.vec.Vec.with_capacity _ k) hq (by omega) (by change 0 ≤ k.val; omega)
      (by dsimp only; omega) (by dsimp only; omega) rfl (fun j hj => by cases hj)
  obtain ⟨q2, c1, hl1, hinv2, hwit2, hcon2, hiff1⟩ :=
    selector_loop1_spec S wit_off_b { start := k, «end» := total } q1 hinv1 (by omega)
      (by dsimp only; omega) (by dsimp only; omega)
  have hlen1' : (alloc.vec.Vec.deref bits1).val.length = Nat.clog 2 num_anchors.val := by
    rw [vec_deref_val, hlen1, hkv]
  obtain ⟨q3, c2, hlt, hinv3, hwit3, hcon3, hc2⟩ :=
    constrain_index_lt_spec S (alloc.vec.Vec.deref bits1) num_anchors hinv2 hlo hhi hlen1' hdeg
  refine ⟨bits1, q3, c0 ++ c1 ++ c2, ?_, hinv3, hwit3.trans (hwit2.trans hwit1),
    hlen1.trans hkv, hval1, ?_, ?_⟩
  · simp only [hk, max_selector_bits_eq, massert, ite_eq_left hk30, hnb, htot, hl0, bind_ok,
      uncurry_apply_pair, hl1, hlt]
  · simp only [hcon3, hcon2, hcon1, List.append_assoc]
  · simp only [List.mem_append, or_imp, forall_and, hiff0, hiff1, hwit1, hkv, htotv', hc2]
    have hchain_eq :
        ltChain (alloc.vec.Vec.deref bits1).val.length
          (fun i => S.bitVal (alloc.vec.Vec.deref bits1).val[i.val]) num_anchors.val =
        ltChain (Nat.clog 2 num_anchors.val)
          (fun j => S.wit q (8 * wit_off_b.val + j.val)) num_anchors.val :=
      ltChain_congr hlen1' _ _ (fun i h₁ h₂ => by
        simp only [vec_deref_val]
        exact hval1 i (by rwa [vec_deref_val] at h₁)) _
    have h0 : (∀ j, (0#usize).val ≤ j → j < Nat.clog 2 num_anchors.val →
          bitConstraint (S.wit q (8 * wit_off_b.val + j))) ↔
        (∀ j : Fin (Nat.clog 2 num_anchors.val),
          bitConstraint (S.wit q (8 * wit_off_b.val + j.val))) :=
      ⟨fun h j => h j.val (Nat.zero_le _) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩
    have h2 : (∀ c ∈ (if num_anchors.val = 2 ^ Nat.clog 2 num_anchors.val then ([] : List F)
          else [ltChain (alloc.vec.Vec.deref bits1).val.length
            (fun i => S.bitVal (alloc.vec.Vec.deref bits1).val[i.val]) num_anchors.val + 1]),
          c = 0) ↔
        (num_anchors.val ≠ 2 ^ Nat.clog 2 num_anchors.val →
          ltChain (Nat.clog 2 num_anchors.val)
            (fun j => S.wit q (8 * wit_off_b.val + j.val)) num_anchors.val + 1 = 0) := by
      rw [hchain_eq]
      split_ifs with hp
      · simp only [List.not_mem_nil, false_implies, forall_const, true_iff, ne_eq]
        intro h; exact (h hp).elim
      · simp only [List.mem_singleton, forall_eq, ne_eq, hp, not_false_eq_true, forall_const]
    rw [h0, h2, and_assoc]

/-- Over any characteristic-2 field `F`, the constraints added by `ihat.add_selector_constraints`
all vanish iff every selector bit is boolean (represented by `b : Fin k → ZMod 2`), every padding
bit up to `8 * anchorSelectorBytes num_anchors.val` is `0`, and
`bitsToNat k b < num_anchors.val`. -/
theorem add_selector_constraints_field_iff {Q Mac F : Type} [Field F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (num_anchors wit_off_b : Std.Usize)
    (hq : S.inv q) (hlo : 1 ≤ num_anchors.val) (hhi : num_anchors.val ≤ 2 ^ 30)
    (hdeg : 30 ≤ S.maxDeg)
    (hwit : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ S.witLen)
    (hnoov : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ Usize.max) :
    ∃ bits q' newC,
      ihat.add_selector_constraints inst q num_anchors wit_off_b = .ok (bits, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      bits.val.length = Nat.clog 2 num_anchors.val ∧
      (∀ j (hj : j < bits.val.length),
        S.bitVal bits.val[j] = S.wit q (8 * wit_off_b.val + j)) ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        (∀ j, Nat.clog 2 num_anchors.val ≤ j →
          j < 8 * anchorSelectorBytes num_anchors.val →
          S.wit q (8 * wit_off_b.val + j) = 0) ∧
        ∃ b : Fin (Nat.clog 2 num_anchors.val) → ZMod 2,
          (∀ j, S.wit q (8 * wit_off_b.val + j.val) = ZMod.castHom (dvd_refl 2) F (b j)) ∧
          bitsToNat (Nat.clog 2 num_anchors.val) b < num_anchors.val) := by
  obtain ⟨bits, q', newC, hok, hinv, hwit', hlen, hval, hcon, hiff⟩ :=
    add_selector_constraints_spec S num_anchors wit_off_b hq hlo hhi hdeg hwit hnoov
  refine ⟨bits, q', newC, hok, hinv, hwit', hlen, hval, hcon, hiff.trans ?_⟩
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  constructor
  · rintro ⟨hbool, hpad, hbound⟩
    have hex : ∀ j : Fin (Nat.clog 2 num_anchors.val),
        ∃ x : ZMod 2, S.wit q (8 * wit_off_b.val + j.val) = ι x := fun j => by
      rcases (bitConstraint_iff _).mp (hbool j) with h0 | h1
      · exact ⟨0, by rw [h0, map_zero]⟩
      · exact ⟨1, by rw [h1, map_one]⟩
    choose b hb using hex
    refine ⟨hpad, b, hb, (constrainIndexLt_iff num_anchors.val b).mp ?_⟩
    unfold constrainIndexLt
    split_ifs with hp
    have h := hbound hp
    rw [show (fun j : Fin (Nat.clog 2 num_anchors.val) =>
          S.wit q (8 * wit_off_b.val + j.val)) = ι ∘ b from funext hb,
      ← map_ltChain, show (1 : F) = ι 1 from (map_one _).symm, ← map_add] at h
    exact (castHom_zmod2_eq_zero_iff _).mp h
  · rintro ⟨hpad, b, hb, hlt⟩
    refine ⟨fun j => (bitConstraint_iff _).mpr ?_, hpad, fun hp => ?_⟩
    · rw [hb j]
      rcases zm2_cases (b j) with h0 | h1
      · left; rw [h0, map_zero]
      · right; rw [h1, map_one]
    · have hc := (constrainIndexLt_iff num_anchors.val b).mpr hlt
      simp only [constrainIndexLt, ite_eq_right hp] at hc
      rw [show (fun j : Fin (Nat.clog 2 num_anchors.val) =>
            S.wit q (8 * wit_off_b.val + j.val)) = ι ∘ b from funext hb,
        ← map_ltChain, show (1 : F) = ι 1 from (map_one _).symm, ← map_add, hc, map_zero]

/-- `ZMod 2` specialization of `add_selector_constraints_field_iff`. -/
theorem add_selector_constraints_zmod2_iff {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q}
    (num_anchors wit_off_b : Std.Usize)
    (hq : S.inv q) (hlo : 1 ≤ num_anchors.val) (hhi : num_anchors.val ≤ 2 ^ 30)
    (hdeg : 30 ≤ S.maxDeg)
    (hwit : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ S.witLen)
    (hnoov : 8 * wit_off_b.val + 8 * anchorSelectorBytes num_anchors.val ≤ Usize.max) :
    ∃ bits q' newC,
      ihat.add_selector_constraints inst q num_anchors wit_off_b = .ok (bits, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      bits.val.length = Nat.clog 2 num_anchors.val ∧
      (∀ j (hj : j < bits.val.length),
        S.bitVal bits.val[j] = S.wit q (8 * wit_off_b.val + j)) ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        (∀ j, Nat.clog 2 num_anchors.val ≤ j →
          j < 8 * anchorSelectorBytes num_anchors.val →
          S.wit q (8 * wit_off_b.val + j) = 0) ∧
        bitsToNat (Nat.clog 2 num_anchors.val)
          (fun j => S.wit q (8 * wit_off_b.val + j.val)) < num_anchors.val) := by
  obtain ⟨bits, q', newC, hok, hinv, hwit', hlen, hval, hcon, hiff⟩ :=
    add_selector_constraints_field_iff S num_anchors wit_off_b hq hlo hhi hdeg hwit hnoov
  refine ⟨bits, q', newC, hok, hinv, hwit', hlen, hval, hcon, hiff.trans ?_⟩
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨b, hb, hlt⟩
    have : (fun j : Fin (Nat.clog 2 num_anchors.val) =>
        S.wit q (8 * wit_off_b.val + j.val)) = b :=
      funext fun j => (hb j).trans (castHom_zmod2_self _)
    rwa [this]
  · intro hlt
    exact ⟨_, fun _ => (castHom_zmod2_self _).symm, hlt⟩

/-! ### Binary multiplexer (`mux_level`, `mux_advance`, `mux_select`) -/

private lemma muxLevel_getElem {R : Type*} [CommRing R] (b : R) (xs : List R)
    (k : ℕ) (hk : k < (muxLevel b xs).length) :
    (muxLevel b xs)[k] =
      if h : 2 * k + 1 < xs.length then
        xs[2 * k]'(by omega) + b * (xs[2 * k]'(by omega) + xs[2 * k + 1]'h)
      else
        (b + 1) * xs[2 * k]'(by rw [length_muxLevel] at hk; omega) := by
  match xs with
  | [] => simp at hk
  | [lo] =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp
  | lo :: hi :: rest =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [muxLevel_cons_cons, List.getElem_cons_succ, List.length_cons] at hk ⊢
      have hih := muxLevel_getElem b rest k (by omega)
      rw [hih]
      by_cases h : 2 * k + 1 < rest.length
      · have h' : 2 * (k + 1) + 1 < rest.length + 1 + 1 := by omega
        simp only [dite_eq_left h, dite_eq_left h']
        rfl
      · have h' : ¬ 2 * (k + 1) + 1 < rest.length + 1 + 1 := by omega
        simp only [dite_eq_right h, dite_eq_right h']
        rfl

private lemma list_drop_eq_cons_of_lt {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) :=
  List.drop_eq_getElem_cons hi

private lemma mux_level_loop_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D E : Std.Usize} (vals : Slice (voleith.qs.QsVal Mac D))
    (b : voleith.qs.QsBit Mac 1#usize)
    (out : alloc.vec.Vec (voleith.qs.QsVal Mac E)) (i : Std.Usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hmax : vals.val.length < Usize.max)
    (hout : out.val.length ≤ i.val) :
    ∃ out', ihat.mux_level_loop inst q vals b out i = .ok out' ∧
      out'.val.map S.valVal =
        out.val.map S.valVal ++ muxLevel (S.bitVal b) ((vals.val.drop i.val).map S.valVal) := by
  unfold ihat.mux_level_loop
  rw [loop.eq_def]
  by_cases hlt : i < Slice.len vals
  · have hi_lt : i.val < vals.val.length := hlt
    have hlo_eq := slice_index_usize_eq vals i hi_lt
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by change i.val + 1 ≤ Usize.max; omega)
    have hi2v' : i2.val = i.val + 1 := hi2v
    obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := i) (y := 2#usize)
      (by change i.val + 2 ≤ Usize.max; omega)
    have hi4v' : i4.val = i.val + 2 := hi4v
    by_cases hlt2 : i2 < Slice.len vals
    · have hi2_lt : i2.val < vals.val.length := hlt2
      have hhi_eq := slice_index_usize_eq vals i2 hi2_lt
      obtain ⟨diff, hdiff, hdiffv⟩ :=
        S.val_add_spec (vals.val[i.val]'hi_lt) (vals.val[i2.val]'hi2_lt) hq
      obtain ⟨qv1, hqv1, hqv1v⟩ :=
        S.val_lift_spec E (vals.val[i.val]'hi_lt) hq (by omega)
      obtain ⟨qv2, hqv2, hqv2v⟩ :=
        S.bit_val_mul_spec E b diff hq (by change E.val = 1 + D.val; omega)
      obtain ⟨v, hv, hvv⟩ := S.val_add_spec qv1 qv2 hq
      obtain ⟨out1, hout1, hout1v⟩ := spec_to_exists
        (alloc.vec.Vec.push_spec out v (by omega))
      have hbody : ihat.mux_level_loop.body inst q vals b out i =
          Result.ok (ControlFlow.cont (out1, i4)) := by
        unfold ihat.mux_level_loop.body
        simp only [ite_eq_left hlt, hlo_eq, hi2, ite_eq_left hlt2, hhi_eq, hdiff, hqv1, hqv2, hv,
          hout1, hi4, bind_ok]
      simp only [hbody, bind_ok]
      obtain ⟨out', hloop', hmap'⟩ := mux_level_loop_spec S vals b out1 i4 hq hE hmax
        (by rw [hout1v, List.length_append, List.length_singleton]; omega)
      refine ⟨out', hloop', ?_⟩
      rw [hmap', hout1v, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, hi4v']
      congr 1
      rw [list_drop_eq_cons_of_lt vals.val hi_lt,
        list_drop_eq_cons_of_lt vals.val (by omega : i.val + 1 < vals.val.length)]
      simp only [List.map_cons, muxLevel_cons_cons, hvv, hqv1v, hqv2v, hdiffv]
      simp only [hi2v']
    · have hi2_ge : vals.val.length ≤ i.val + 1 := by
        have : ¬ i2.val < vals.val.length := hlt2; omega
      obtain ⟨qb, hqb, hqbv⟩ := S.bit_add_one_spec b hq
      obtain ⟨v, hv, hvv⟩ :=
        S.bit_val_mul_spec E qb (vals.val[i.val]'hi_lt) hq (by change E.val = 1 + D.val; omega)
      obtain ⟨out1, hout1, hout1v⟩ := spec_to_exists
        (alloc.vec.Vec.push_spec out v (by omega))
      have hbody : ihat.mux_level_loop.body inst q vals b out i =
          Result.ok (ControlFlow.cont (out1, i4)) := by
        unfold ihat.mux_level_loop.body
        simp only [ite_eq_left hlt, hlo_eq, hi2, ite_eq_right hlt2, hqb, hv, hout1, hi4, bind_ok]
      simp only [hbody, bind_ok]
      obtain ⟨out', hloop', hmap'⟩ := mux_level_loop_spec S vals b out1 i4 hq hE hmax
        (by rw [hout1v, List.length_append, List.length_singleton]; omega)
      refine ⟨out', hloop', ?_⟩
      rw [hmap', hout1v, List.map_append, List.map_singleton, List.append_assoc,
        List.singleton_append, hi4v',
        List.drop_eq_nil_of_le (by omega : vals.val.length ≤ i.val + 2),
        list_drop_eq_cons_of_lt vals.val hi_lt, List.drop_eq_nil_of_le hi2_ge]
      simp only [List.map_nil, List.map_cons, muxLevel_singleton, muxLevel_nil, hvv, hqbv]
  · have hge : vals.val.length ≤ i.val := by
      have : ¬ i.val < vals.val.length := hlt; omega
    have hbody : ihat.mux_level_loop.body inst q vals b out i =
        Result.ok (ControlFlow.done out) := by
      unfold ihat.mux_level_loop.body
      simp only [ite_eq_right hlt]
    refine ⟨out, by simp only [hbody, bind_ok], ?_⟩
    rw [List.drop_eq_nil_of_le hge, List.map_nil, muxLevel_nil, List.append_nil]
termination_by vals.val.length - i.val
decreasing_by all_goals omega

private lemma mux_level_map_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (vals : Slice (voleith.qs.QsVal Mac D))
    (b : voleith.qs.QsBit Mac 1#usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hmax : vals.val.length < Usize.max) :
    ∃ out, ihat.mux_level E inst q vals b = .ok out ∧
      out.val.map S.valVal = muxLevel (S.bitVal b) (vals.val.map S.valVal) := by
  unfold ihat.mux_level
  obtain ⟨cap, hcap, _⟩ := spec_to_exists
    (core.num.Usize.div_ceil.spec (Slice.len vals) 2#usize (by decide))
  obtain ⟨out, hout, hmap⟩ := mux_level_loop_spec S vals b
    (alloc.vec.Vec.with_capacity _ cap) 0#usize hq hE hmax (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨out, by simp only [hcap, hout, bind_ok], ?_⟩
  have hnil : (alloc.vec.Vec.with_capacity (voleith.qs.QsVal Mac E) cap).val = [] := rfl
  simpa only [hnil, List.map_nil, List.nil_append, show (0#usize).val = 0 from rfl,
    List.drop_zero] using hmap

/-- `ihat.mux_level` folds adjacent pairs of `vals` using selector bit `b` (with `E = D + 1` and
`vals.val.length < Usize.max` so the loop step `i + 2` cannot overflow `Usize`). -/
theorem mux_level_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (vals : Slice (voleith.qs.QsVal Mac D))
    (b : voleith.qs.QsBit Mac 1#usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hmax : vals.val.length < Usize.max) :
    ∃ out, ihat.mux_level E inst q vals b = .ok out ∧
      ∃ hlen : out.val.length = (vals.val.length + 1) / 2,
        ∀ (k : ℕ) (hk : k < (vals.val.length + 1) / 2),
          S.valVal (out.val[k]'(hlen.symm ▸ hk)) =
            if h : 2 * k + 1 < vals.val.length then
              S.valVal (vals.val[2 * k]'(by omega)) + S.bitVal b *
                (S.valVal (vals.val[2 * k]'(by omega)) + S.valVal (vals.val[2 * k + 1]'h))
            else
              (S.bitVal b + 1) * S.valVal (vals.val[2 * k]'(by omega)) := by
  obtain ⟨out, hout, hmap⟩ := mux_level_map_spec S E vals b hq hE hmax
  have hlen : out.val.length = (vals.val.length + 1) / 2 := by
    have := congrArg List.length hmap
    simpa only [List.length_map, length_muxLevel] using this
  refine ⟨out, hout, hlen, fun k hk => ?_⟩
  have hk_map : k < (out.val.map S.valVal).length := by rw [List.length_map, hlen]; exact hk
  have hget : S.valVal (out.val[k]'(hlen.symm ▸ hk)) = (out.val.map S.valVal)[k]'hk_map :=
    (List.getElem_map _).symm
  rw [hget]
  simp only [hmap]
  rw [muxLevel_getElem]
  by_cases h : 2 * k + 1 < vals.val.length
  · have hm : 2 * k + 1 < (vals.val.map S.valVal).length := by rwa [List.length_map]
    simp only [dite_eq_left h, dite_eq_left hm, List.getElem_map]
  · have hm : ¬ 2 * k + 1 < (vals.val.map S.valVal).length := by rwa [List.length_map]
    simp only [dite_eq_right h, dite_eq_right hm, List.getElem_map]

/-- `ihat.mux_advance` executes level `j` of the binary multiplexer, returning `Err out` (lifted
to degree `32`) on the final bit `bits.val.length = j.val + 1`, or `Ok next` preserving the
remaining `muxSelect` value otherwise. -/
theorem mux_advance_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (vals : alloc.vec.Vec (voleith.qs.QsVal Mac D))
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (j : Std.Usize)
    (hq : S.inv q) (hE : E.val = D.val + 1) (hE32 : E.val ≤ 32)
    (hpos : 1 ≤ vals.val.length) (hmax : vals.val.length < Usize.max)
    (hj : j.val < bits.val.length) :
    (bits.val.length = j.val + 1 ∧ ∃ out,
        ihat.mux_advance E inst q vals bits j = .ok (core.result.Result.Err out) ∧
        S.valVal out = muxSelect (bits.val.length - j.val) (vals.val.map S.valVal)
          (fun t => S.bitVal (bits.val[j.val + t.val]'(by omega)))) ∨
    (j.val + 1 < bits.val.length ∧ ∃ next,
        ihat.mux_advance E inst q vals bits j = .ok (core.result.Result.Ok next) ∧
        1 ≤ next.val.length ∧ next.val.length < Usize.max ∧
        muxSelect (bits.val.length - (j.val + 1)) (next.val.map S.valVal)
            (fun t => S.bitVal (bits.val[(j.val + 1) + t.val]'(by omega))) =
          muxSelect (bits.val.length - j.val) (vals.val.map S.valVal)
            (fun t => S.bitVal (bits.val[j.val + t.val]'(by omega)))) := by
  unfold ihat.mux_advance
  have hqb := slice_index_usize_eq bits j hj
  obtain ⟨next, hnext, hmap⟩ := mux_level_map_spec S E (alloc.vec.Vec.deref vals)
    (bits.val[j.val]'hj) hq hE (by rwa [vec_deref_val])
  have hmap' : next.val.map S.valVal =
      muxLevel (S.bitVal (bits.val[j.val]'hj)) (vals.val.map S.valVal) := by
    rwa [vec_deref_val] at hmap
  have hnlen : next.val.length = (vals.val.length + 1) / 2 := by
    have := congrArg List.length hmap'
    simpa only [List.length_map, length_muxLevel] using this
  have hnpos : 1 ≤ next.val.length := by omega
  have hnmax : next.val.length < Usize.max := by omega
  have hbits_max : bits.val.length ≤ Usize.max := bits.property
  obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize)
    (by change j.val + 1 ≤ Usize.max; omega)
  have hj1v' : j1.val = j.val + 1 := hj1v
  have hstep :
      muxSelect (bits.val.length - j.val) (vals.val.map S.valVal)
          (fun t => S.bitVal (bits.val[j.val + t.val]'(by omega))) =
        muxSelect (bits.val.length - (j.val + 1)) (next.val.map S.valVal)
          (fun t => S.bitVal (bits.val[(j.val + 1) + t.val]'(by omega))) := by
    rw [muxSelect_congr (show bits.val.length - j.val = (bits.val.length - (j.val + 1)) + 1
          by omega) _
        (fun t => S.bitVal (bits.val[j.val + t.val]'(by omega))) (fun _ _ _ => rfl)]
    rw [muxSelect_succ, hmap']
    simp only [Fin.val_zero, Nat.add_zero]
    exact muxSelect_congr rfl _ _ (fun i h₁ _ => by
      simp only [Fin.val_succ]
      congr 2; omega)
  simp only [hqb, hnext, hj1, bind_ok]
  by_cases heq : Slice.len bits = j1
  · have hlen : bits.val.length = j.val + 1 := (congrArg UScalar.val heq).trans hj1v'
    have hqv := vec_index_usize_eq next 0#usize (by change 0 < next.val.length; omega)
    obtain ⟨qv1, hqv1, hqv1v⟩ := S.val_lift_spec 32#usize
      (next.val[(0#usize).val]'(by change 0 < next.val.length; omega)) hq hE32
    left
    refine ⟨hlen, qv1, by simp only [ite_eq_left heq, hqv, hqv1, bind_ok], ?_⟩
    rw [hstep, muxSelect_congr (show bits.val.length - (j.val + 1) = 0 by omega) _
        (fun t => S.bitVal (bits.val[(j.val + 1) + t.val]'(by omega))) (fun _ _ _ => rfl)]
    rw [muxSelect_zero, hqv1v, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some,
      List.getElem_map]
    rfl
  · have hne : bits.val.length ≠ j.val + 1 := fun h =>
      heq (UScalar.eq_of_val_eq (h.trans hj1v'.symm))
    right
    exact ⟨by omega, next, by simp only [ite_eq_right heq], hnpos, hnmax, hstep.symm⟩

private def MuxPost {Q Mac F : Type} [CommRing F] [CharP F 2] {inst : voleith.qs.Qs Q Mac}
    (S : QsSemantics inst F) (bits : Slice (voleith.qs.QsBit Mac 1#usize))
    (target : F) (E : Std.Usize) (idx : ℕ)
    (res : Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
      (voleith.qs.QsVal Mac 32#usize))) : Prop :=
  (∃ out, res = .ok (core.result.Result.Err out) ∧ S.valVal out = target) ∨
  (idx < bits.val.length ∧ ∃ v, res = .ok (core.result.Result.Ok v) ∧
      1 ≤ v.val.length ∧ v.val.length < Usize.max ∧
      muxSelect (bits.val.length - idx) (v.val.map S.valVal)
        (fun t => S.bitVal (bits.val[idx + t.val]'(by omega))) = target)

private lemma mux_advance_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    {D : Std.Usize} (E : Std.Usize) (vals : alloc.vec.Vec (voleith.qs.QsVal Mac D))
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) (j : Std.Usize) {target : F}
    (hq : S.inv q) (hE : E.val = D.val + 1) (hE32 : E.val ≤ 32)
    (hpos : 1 ≤ vals.val.length) (hmax : vals.val.length < Usize.max)
    (hj : j.val < bits.val.length)
    (ht : muxSelect (bits.val.length - j.val) (vals.val.map S.valVal)
      (fun t => S.bitVal (bits.val[j.val + t.val]'(by omega))) = target) :
    MuxPost S bits target E (j.val + 1) (ihat.mux_advance E inst q vals bits j) := by
  rcases mux_advance_spec S E vals bits j hq hE hE32 hpos hmax hj with
    ⟨_, out, hout, hv⟩ | ⟨hlt, next, hnext, hnp, hnm, hv⟩
  · exact Or.inl ⟨out, hout, hv.trans ht⟩
  · exact Or.inr ⟨hlt, next, hnext, hnp, hnm, hv.trans ht⟩

private lemma mux_post_bind {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F}
    {bits : Slice (voleith.qs.QsBit Mac 1#usize)} {target : F}
    {D E : Std.Usize} {i₁ i₂ : ℕ}
    {m : Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac D))
      (voleith.qs.QsVal Mac 32#usize))}
    {f : core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac D))
        (voleith.qs.QsVal Mac 32#usize) →
      Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
        (voleith.qs.QsVal Mac 32#usize))}
    (hm : MuxPost S bits target D i₁ m)
    (herr : ∀ out, f (core.result.Result.Err out) = Result.ok (core.result.Result.Err out))
    (hk : ∀ (_ : i₁ < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac D)),
      1 ≤ v.val.length → v.val.length < Usize.max →
      muxSelect (bits.val.length - i₁) (v.val.map S.valVal)
        (fun t => S.bitVal (bits.val[i₁ + t.val]'(by omega))) = target →
      MuxPost S bits target E i₂ (f (core.result.Result.Ok v))) :
    MuxPost S bits target E i₂ (m >>= f) := by
  rcases hm with ⟨out, hout, hv⟩ | ⟨hlt, v, hv, hp, hmx, ht⟩
  · exact Or.inl ⟨out, by simp only [hout, bind_tc_ok, herr], hv⟩
  · simpa only [hv, bind_tc_ok] using hk hlt v hp hmx ht

private lemma mux_post_eta {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} {S : QsSemantics inst F}
    {bits : Slice (voleith.qs.QsBit Mac 1#usize)} {target : F}
    {E : Std.Usize} {idx : ℕ}
    {m : Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
      (voleith.qs.QsVal Mac 32#usize))}
    {f : core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
        (voleith.qs.QsVal Mac 32#usize) →
      Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
        (voleith.qs.QsVal Mac 32#usize))}
    (hm : MuxPost S bits target E idx m)
    (herr : ∀ out, f (core.result.Result.Err out) = Result.ok (core.result.Result.Err out))
    (hok : ∀ v, f (core.result.Result.Ok v) = Result.ok (core.result.Result.Ok v)) :
    MuxPost S bits target E idx (m >>= f) :=
  mux_post_bind hm herr fun hlt v hp hmx ht => Or.inr ⟨hlt, v, hok v, hp, hmx, ht⟩

private lemma mux_chunk_0_5_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 0 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 2#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 0) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[0 + t.val]'(by omega))) = target) :
    MuxPost S bits target 7#usize 5 (ihat.mux_chunk_0_5 inst q v bits) := by
  unfold ihat.mux_chunk_0_5
  refine mux_post_bind
    (mux_advance_post S 3#usize v bits 0#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 4#usize v bits 1#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 5#usize v bits 2#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 6#usize v bits 3#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 7#usize v bits 4#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

private lemma mux_chunk_5_10_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 5 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 7#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 5) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[5 + t.val]'(by omega))) = target) :
    MuxPost S bits target 12#usize 10 (ihat.mux_chunk_5_10 inst q v bits) := by
  unfold ihat.mux_chunk_5_10
  refine mux_post_bind
    (mux_advance_post S 8#usize v bits 5#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 9#usize v bits 6#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 10#usize v bits 7#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 11#usize v bits 8#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 12#usize v bits 9#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

private lemma mux_chunk_10_15_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 10 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 12#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 10) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[10 + t.val]'(by omega))) = target) :
    MuxPost S bits target 17#usize 15 (ihat.mux_chunk_10_15 inst q v bits) := by
  unfold ihat.mux_chunk_10_15
  refine mux_post_bind
    (mux_advance_post S 13#usize v bits 10#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 14#usize v bits 11#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 15#usize v bits 12#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 16#usize v bits 13#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 17#usize v bits 14#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

private lemma mux_chunk_15_20_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 15 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 17#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 15) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[15 + t.val]'(by omega))) = target) :
    MuxPost S bits target 22#usize 20 (ihat.mux_chunk_15_20 inst q v bits) := by
  unfold ihat.mux_chunk_15_20
  refine mux_post_bind
    (mux_advance_post S 18#usize v bits 15#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 19#usize v bits 16#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 20#usize v bits 17#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 21#usize v bits 18#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 22#usize v bits 19#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

private lemma mux_chunk_20_25_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 20 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 22#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 20) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[20 + t.val]'(by omega))) = target) :
    MuxPost S bits target 27#usize 25 (ihat.mux_chunk_20_25 inst q v bits) := by
  unfold ihat.mux_chunk_20_25
  refine mux_post_bind
    (mux_advance_post S 23#usize v bits 20#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 24#usize v bits 21#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 25#usize v bits 22#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 26#usize v bits 23#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 27#usize v bits 24#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

private lemma mux_chunk_25_30_post {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (bits : Slice (voleith.qs.QsBit Mac 1#usize)) {target : F} (hq : S.inv q)
    (hj : 25 < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac 27#usize))
    (hp : 1 ≤ v.val.length) (hm : v.val.length < Usize.max)
    (ht : muxSelect (bits.val.length - 25) (v.val.map S.valVal)
      (fun t => S.bitVal (bits.val[25 + t.val]'(by omega))) = target) :
    MuxPost S bits target 32#usize 30 (ihat.mux_chunk_25_30 inst q v bits) := by
  unfold ihat.mux_chunk_25_30
  refine mux_post_bind
    (mux_advance_post S 28#usize v bits 25#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 29#usize v bits 26#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 30#usize v bits 27#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  refine mux_post_bind
    (mux_advance_post S 31#usize v bits 28#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) fun hj v hp hm ht => ?_
  exact mux_post_eta
    (mux_advance_post S 32#usize v bits 29#usize hq rfl (by decide) hp hm hj ht)
    (fun _ => rfl) (fun _ => rfl)

/-- `ihat.mux_select` succeeds for any non-empty `vals` (`vals.val.length < Usize.max`) and up to
`30` selector bits, returning a degree-`32` wire whose semantic value equals `muxSelect`. -/
theorem mux_select_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (vals : alloc.vec.Vec (voleith.qs.QsVal Mac 2#usize))
    (bits : Slice (voleith.qs.QsBit Mac 1#usize))
    (hq : S.inv q) (hpos : 1 ≤ vals.val.length) (hmax : vals.val.length < Usize.max)
    (hbits : bits.val.length ≤ 30) :
    ∃ out, ihat.mux_select inst q vals bits = .ok out ∧
      S.valVal out = muxSelect bits.val.length (vals.val.map S.valVal)
        (fun i => S.bitVal bits.val[i.val]) := by
  unfold ihat.mux_select
  simp only [core.slice.Slice.is_empty, bind_ok]
  by_cases h0 : bits.val.length = 0
  · have h0' : bits.length = 0 := h0
    have hqv := vec_index_usize_eq vals 0#usize (by change 0 < vals.val.length; omega)
    obtain ⟨out, hout, houtv⟩ := S.val_lift_spec 32#usize
      (vals.val[(0#usize).val]'(by change 0 < vals.val.length; omega)) hq (by decide)
    refine ⟨out, by simp only [decide_eq_true h0', ↓reduceIte, hqv, hout, bind_ok], ?_⟩
    rw [muxSelect_congr h0 _ (fun i => S.bitVal (bits.val[i.val]'(by omega))) (fun _ _ _ => rfl),
      muxSelect_zero, houtv, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_map]; omega), Option.getD_some,
      List.getElem_map]
    rfl
  · have h0' : ¬ bits.length = 0 := h0
    have hgt0 : 0 < bits.val.length := Nat.pos_of_ne_zero h0
    simp only [decide_eq_false h0', Bool.false_eq_true, ↓reduceIte]
    set target := muxSelect bits.val.length (vals.val.map S.valVal)
      (fun i => S.bitVal bits.val[i.val])
    have ht0 : muxSelect (bits.val.length - 0) (vals.val.map S.valVal)
        (fun t => S.bitVal (bits.val[0 + t.val]'(by omega))) = target :=
      muxSelect_congr (Nat.sub_zero _) _ _ (fun i _ _ => by simp only [Nat.zero_add])
    have hdone : ∀ {E : Std.Usize} {idx : ℕ}
        {m : Result (core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
          (voleith.qs.QsVal Mac 32#usize))}
        {f : core.result.Result (alloc.vec.Vec (voleith.qs.QsVal Mac E))
            (voleith.qs.QsVal Mac 32#usize) → Result (voleith.qs.QsVal Mac 32#usize)},
        MuxPost S bits target E idx m →
        (∀ out, f (core.result.Result.Err out) = Result.ok out) →
        (∀ (_ : idx < bits.val.length) (v : alloc.vec.Vec (voleith.qs.QsVal Mac E)),
          1 ≤ v.val.length → v.val.length < Usize.max →
          muxSelect (bits.val.length - idx) (v.val.map S.valVal)
            (fun t => S.bitVal (bits.val[idx + t.val]'(by omega))) = target →
          ∃ out, f (core.result.Result.Ok v) = Result.ok out ∧ S.valVal out = target) →
        ∃ out, (m >>= f) = Result.ok out ∧ S.valVal out = target := by
      intro E idx m f hm herr hcont
      rcases hm with ⟨out, hout, hv⟩ | ⟨hlt, v, hv, hp, hmx, ht⟩
      · exact ⟨out, by simp only [hout, bind_tc_ok, herr], hv⟩
      · simpa only [hv, bind_tc_ok] using hcont hlt v hp hmx ht
    refine hdone (mux_chunk_0_5_post S bits hq hgt0 vals hpos hmax ht0) (fun _ => rfl)
      fun hj v hp hm ht => ?_
    refine hdone (mux_chunk_5_10_post S bits hq hj v hp hm ht) (fun _ => rfl)
      fun hj v hp hm ht => ?_
    refine hdone (mux_chunk_10_15_post S bits hq hj v hp hm ht) (fun _ => rfl)
      fun hj v hp hm ht => ?_
    refine hdone (mux_chunk_15_20_post S bits hq hj v hp hm ht) (fun _ => rfl)
      fun hj v hp hm ht => ?_
    refine hdone (mux_chunk_20_25_post S bits hq hj v hp hm ht) (fun _ => rfl)
      fun hj v hp hm ht => ?_
    rcases mux_chunk_25_30_post S bits hq hj v hp hm ht with
      ⟨out, hout, hv⟩ | ⟨hgt30, _⟩
    · exact ⟨out, by simp only [hout, bind_ok], hv⟩
    · omega

/-- For boolean selector bits encoding an in-bounds index `idx = bitsToNat k b < vals.val.length`,
`ihat.mux_select` returns a degree-`32` wire with exact value `S.valVal vals.val[idx]`. -/
theorem mux_select_bool_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (vals : alloc.vec.Vec (voleith.qs.QsVal Mac 2#usize))
    (bits : Slice (voleith.qs.QsBit Mac 1#usize))
    (b : Fin bits.val.length → ZMod 2)
    (hq : S.inv q) (hmax : vals.val.length < Usize.max) (hbits : bits.val.length ≤ 30)
    (hb : ∀ i : Fin bits.val.length,
      S.bitVal bits.val[i.val] = ZMod.castHom (dvd_refl 2) F (b i))
    (hidx : bitsToNat bits.val.length b < vals.val.length) :
    ∃ out, ihat.mux_select inst q vals bits = .ok out ∧
      S.valVal out = S.valVal (vals.val[bitsToNat bits.val.length b]'hidx) := by
  obtain ⟨out, hout, hv⟩ := mux_select_spec S vals bits hq (by omega) hmax hbits
  refine ⟨out, hout, ?_⟩
  rw [hv, show (fun i : Fin bits.val.length => S.bitVal bits.val[i.val]) =
        fun i => ZMod.castHom (dvd_refl 2) F (b i) from funext hb,
    muxSelect_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rwa [List.length_map]), Option.getD_some, List.getElem_map]

end VoleMoleRefinement
