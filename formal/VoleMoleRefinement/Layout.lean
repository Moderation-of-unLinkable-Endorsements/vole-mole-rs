/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import VoleMoleRustPR45.Funs

/-!
# Refinement proofs for KP800 byte layouts, anchor selectors, and VOLEitH wire layouts

Proves exact equivalence between the Aeneas-extracted Rust layout functions in `VoleMoleRust`
(PR #46) and `VoleMoleRustPR45` (PR #45) and the
`CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout` specifications:

* **ACT KP800 states**: `act_com_state_eq`, `act_tag_state_eq` (2-arg PR #46 vs. `tagState 0`),
  `pr45_act_com_state_eq`, `pr45_act_tag_state_eq` (4-arg PR #45 vs. `actTagState`),
  `pr45_act_tag_state_initBit` (bit `704 = is_init`), and `pr45_act_tag_state_eq_act_tag_state_iff`
  (exact `VERSION = 0` overlap via `actTagState_eq_tagState_iff`).
* **IHAT KP800 states**: `ihat_com_state_eq` and `ihat_derive_state_eq`.
* **IHAT anchor selector sizes**: `ihat_selector_bits_eq`, `ihat_selector_bytes_eq`, and
  `ihat_redeem_witness_bytes_eq` (for all `n : Std.Usize`).
* **VOLEitH wire layouts**: `layout_with_degree_eq`, `layout_with_degree_em128f_eq`,
  `layout_with_degree_em128s_eq`, `layout_with_degree_em128f_d32`, `layout_with_degree_em128s_d32`,
  and `layout_with_degree_fail_of_not_valid`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout

/-! ### Private WP and `Usize` arithmetic helpers -/

private lemma of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma usize_max_ge_u32 : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]; omega
  · rw [h, U64.max_eq]; omega

private lemma uscalar_max_usize_ge : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq]; exact usize_max_ge_u32

private lemma usize_val_le_max (x : Std.Usize) : x.val ≤ UScalar.max .Usize := by
  rw [UScalar.max_USize_eq, Usize.max, Usize.numBits]
  have hx := x.hmax
  omega

private lemma usize_add_eq (a b c : Std.Usize) (h : a.val + b.val = c.val) :
    a + b = Result.ok c := by
  have hle : a.val + b.val ≤ UScalar.max .Usize := h ▸ usize_val_le_max c
  obtain ⟨z, hz, hzv⟩ := of_spec (UScalar.add_spec hle)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma usize_sub_eq (a b c : Std.Usize) (hle : b.val ≤ a.val)
    (h : a.val - b.val = c.val) : a - b = Result.ok c := by
  obtain ⟨z, hz, hzv, _⟩ := of_spec (UScalar.sub_spec hle)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma usize_mul_eq (a b c : Std.Usize) (h : a.val * b.val = c.val) :
    a * b = Result.ok c := by
  have hle : a.val * b.val ≤ UScalar.max .Usize := h ▸ usize_val_le_max c
  obtain ⟨z, hz, hzv⟩ := of_spec (UScalar.mul_spec hle)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma usize_div_eq (a b c : Std.Usize) (hb : b.val ≠ 0)
    (h : a.val / b.val = c.val) : a / b = Result.ok c := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hb
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma usize_rem_eq (a b c : Std.Usize) (hb : b.val ≠ 0)
    (h : a.val % b.val = c.val) : a % b = Result.ok c := by
  obtain ⟨z, hz, hzv⟩ := of_spec (UScalar.rem_spec a hb)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma usize_div_ceil_eq_add_sub_div (a b : Std.Usize) (hb : 0 < b.val) :
    ∃ z : Std.Usize, core.num.Usize.div_ceil a b = .ok z ∧
      z.val = (a.val + (b.val - 1)) / b.val := by
  obtain ⟨z, hz, hlo, hhi⟩ := of_spec (core.num.Usize.div_ceil.spec_bounds a b (by omega))
  refine ⟨z, hz, ?_⟩
  have h1 : z.val * b.val ≤ a.val + (b.val - 1) := by omega
  have h2 : a.val + (b.val - 1) < (z.val + 1) * b.val := by
    rw [Nat.add_mul, one_mul]; omega
  have hge : z.val ≤ (a.val + (b.val - 1)) / b.val :=
    (Nat.le_div_iff_mul_le hb).mpr h1
  have hlt : (a.val + (b.val - 1)) / b.val < z.val + 1 :=
    (Nat.div_lt_iff_lt_mul hb).mpr h2
  omega

/-! ### Private `Array` / `FixedBytes` / `to_le_bytes` helpers -/

private lemma array_val_map_u8ToByte {n : Std.Usize} (a : Aeneas.Std.Array Std.U8 n) :
    a.val.map u8ToByte = (arrayToFixedBytes a).toList := by
  apply List.ext_getElem
  · simp only [List.length_map, a.property, FixedBytes.length_toList]
  · intro i hi1 hi2
    simp only [List.getElem_map, FixedBytes.toList, List.getElem_ofFn, arrayToFixedBytes_apply]

private lemma array_eq_fixedBytesToArray_of_map {n : Std.Usize}
    (a : Aeneas.Std.Array Std.U8 n) (b : FixedBytes n.val)
    (h : a.val.map u8ToByte = b.toList) :
    a = fixedBytesToArray n b := by
  have hfb : arrayToFixedBytes a = b := by
    apply List.ofFn_injective
    change (arrayToFixedBytes a).toList = b.toList
    exact (array_val_map_u8ToByte a).symm.trans h
  rw [← hfb, fixedBytesToArray_arrayToFixedBytes]

private lemma u8ToByte_zero : u8ToByte 0#u8 = (0 : Cslib.Crypto.Byte) := rfl

private lemma toLEBytes_getElem_toNat {k : ℕ} (v : BitVec (8 * k)) (i : ℕ) (hi : i < k) :
    (v.toLEBytes[i]'(by rw [BitVec.toLEBytes_length]; omega)).toNat =
      (v.toNat / 2 ^ (8 * i)) % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [decide_eq_true hj, Bool.true_and]
    have h := BitVec.toLEBytes_getElem_testBit v i j
      (by rw [BitVec.toLEBytes_length]; omega) ⟨hj, by omega⟩
    rw [BitVec.getElem_eq_testBit_toNat, Nat.add_comm (8 * i) j] at h
    exact h
  · simp only [decide_eq_false hj, Bool.false_and]
    exact BitVec.toLEBytes_getElem_testBit_eq_false v i j
      (by rw [BitVec.toLEBytes_length]; omega) (Or.inl (by omega))

private lemma u64_to_le_bytes_eq (x : Std.U64) :
    arrayToFixedBytes (core.num.U64.to_le_bytes x) = u64ToFixedBytesLE x := by
  funext i
  have hi : i.val < 8 := i.isLt
  simp only [arrayToFixedBytes_apply, core.num.U64.to_le_bytes, Array.from_val, List.getElem_map,
    u64ToFixedBytesLE, natToFixedBytesLE]
  apply Fin.ext
  change (x.bv.toLEBytes[i.val]'(by rw [BitVec.toLEBytes_length]; omega)).toNat =
    (x.bv.toNat / 2 ^ (8 * i.val)) % 2 ^ 8
  exact toLEBytes_getElem_toNat (k := 8) x.bv i.val hi

private lemma u16_to_le_bytes_eq (x : Std.U16) :
    arrayToFixedBytes (core.num.U16.to_le_bytes x) = u16ToFixedBytesLE x := by
  funext i
  have hi : i.val < 2 := i.isLt
  simp only [arrayToFixedBytes_apply, core.num.U16.to_le_bytes, Array.from_val, List.getElem_map,
    u16ToFixedBytesLE, natToFixedBytesLE]
  apply Fin.ext
  change (x.bv.toLEBytes[i.val]'(by rw [BitVec.toLEBytes_length]; omega)).toNat =
    (x.bv.toNat / 2 ^ (8 * i.val)) % 2 ^ 8
  exact toLEBytes_getElem_toNat (k := 2) x.bv i.val hi

/-! ### Private slice-patching lemmas for `copy_from_slice` and `ihat.put` -/

private def patchList {α : Type} (s : List α) (off : ℕ) (src : List α) : List α :=
  s.take off ++ src ++ s.drop (off + src.length)

private lemma patchList_length {α : Type} (s src : List α) (off : ℕ)
    (h : off + src.length ≤ s.length) :
    (patchList s off src).length = s.length := by
  simp only [patchList, List.length_append, List.length_take, List.length_drop]
  omega

private lemma setSlice_eq_patchList {α : Type} (s src : List α) (off : ℕ)
    (h : off + src.length ≤ s.length) :
    s.setSlice! off src = patchList s off src := by
  unfold List.setSlice! patchList
  have hmin : min src.length (s.length - off) = src.length := by omega
  simp only [hmin, List.take_length]

private lemma patchList_replicate_step (pre src : List Std.U8) (gap rem : ℕ) (off : ℕ)
    (hoff : off = pre.length + gap) (total : ℕ) (htot : total = gap + src.length + rem) :
    patchList (pre ++ List.replicate total 0#u8) off src =
      (pre ++ List.replicate gap 0#u8 ++ src) ++ List.replicate rem 0#u8 := by
  subst hoff htot
  unfold patchList
  have htake : (pre ++ List.replicate (gap + src.length + rem) 0#u8).take (pre.length + gap) =
      pre ++ List.replicate gap 0#u8 := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_replicate]
    congr 1; congr 1; omega
  have hdrop : (pre ++ List.replicate (gap + src.length + rem) 0#u8).drop
      (pre.length + gap + src.length) = List.replicate rem 0#u8 := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
    congr 1; omega
  rw [htake, hdrop]

private lemma patchList_zero_init (src : List Std.U8) (rem total : ℕ)
    (htot : total = src.length + rem) :
    patchList (List.replicate total 0#u8) 0 src = src ++ List.replicate rem 0#u8 := by
  subst htot
  simp only [patchList, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate,
    Nat.add_sub_cancel_left]

private lemma array_copy_prefix_eq {N k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 N) (src : Aeneas.Std.Array Std.U8 k) (hk : k.val ≤ N.val) :
    ∃ s1 back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
        s { «end» := k } = .ok (s1, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Aeneas.Std.Array.to_slice src) =
        .ok (Aeneas.Std.Array.to_slice src) ∧
      (back (Aeneas.Std.Array.to_slice src)).val = patchList s.val 0 src.val := by
  have hslen : s.to_slice.length = N.val := by
    simp only [Slice.length, Array.to_slice, Slice.from_val, s.property]
  have hle : k.val ≤ s.to_slice.length := by omega
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  simp only [hle, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    have hlen_eq :
        (Slice.from (List.slice 0 k.val s.to_slice.val) (by
          simp only [List.slice, List.length_take, List.length_drop, Array.to_slice, Slice.from_val,
            s.property]
          have hN : N.val ≤ Usize.max := UScalar.max_USize_eq ▸ usize_val_le_max N
          omega)).len = src.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val,
        List.slice, List.length_take, List.length_drop, s.property, src.property, Nat.sub_zero]
      omega
    simp only [hlen_eq, ↓reduceIte]
  · have hfit : 0 + src.val.length ≤ s.val.length := by
      rw [s.property, src.property]; omega
    have hset_len : (s.val.setSlice! 0 src.val).length = N.val := by
      rw [setSlice_eq_patchList _ _ _ hfit, patchList_length _ _ _ hfit, s.property]
    simp only [Array.from_slice, Array.to_slice, Slice.from_val, hset_len, ↓reduceDIte,
      Array.from_val]
    exact setSlice_eq_patchList _ _ _ hfit

private lemma array_copy_at_eq {N k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 N) (off : Std.Usize) (src : Aeneas.Std.Array Std.U8 k)
    (hfit : off.val + k.val ≤ N.val) :
    ∃ s1 back1 s2 back2,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
        s { start := off } = .ok (s1, back1) ∧
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        s1 { «end» := k } = .ok (s2, back2) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 (Aeneas.Std.Array.to_slice src) =
        .ok (Aeneas.Std.Array.to_slice src) ∧
      (back1 (back2 (Aeneas.Std.Array.to_slice src))).val = patchList s.val off.val src.val := by
  have hs_len : s.val.length = N.val := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hle1 : off.val ≤ s.to_slice.length := by
    simp only [Slice.length, Array.to_slice, Slice.from_val, hs_len]; omega
  have hle2 : k.val ≤ (s.to_slice.drop off).length := by
    simp only [Slice.length, Slice.drop, Array.to_slice, Slice.from_val, List.length_drop, hs_len]
    omega
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.Slice.index_mut
    core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  simp only [hle1, ↓reduceIte, bind_tc_ok]
  refine ⟨s.to_slice.drop off, ?_, ?_⟩
  · exact fun o => s.from_slice
      (Slice.from (s.to_slice.val.setSlice! off.val o.val) (by
        simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop,
          Array.to_slice, Slice.from_val, hs_len]
        have hN : N.val ≤ Usize.max := UScalar.max_USize_eq ▸ usize_val_le_max N
        omega))
  simp only [hle2, ↓reduceIte]
  refine ⟨_, _, trivial, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    have hlen_eq :
        (Slice.from (List.slice 0 k.val (s.to_slice.drop off).val) (by
          simp only [List.slice, List.length_take, List.length_drop, Slice.drop, Array.to_slice,
            Slice.from_val, hs_len]
          have hN : N.val ≤ Usize.max := UScalar.max_USize_eq ▸ usize_val_le_max N
          omega)).len = src.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.drop, Array.to_slice,
        Slice.from_val, List.slice, List.length_take, List.length_drop, hs_len, hsrc_len,
        Nat.sub_zero]
      omega
    simp only [hlen_eq, ↓reduceIte]
  · have hinner_fit : 0 + src.val.length ≤ (s.val.drop off.val).length := by
      rw [List.length_drop, hs_len, hsrc_len]; omega
    have hinner : (s.val.drop off.val).setSlice! 0 src.val =
        src.val ++ s.val.drop (off.val + src.val.length) := by
      rw [setSlice_eq_patchList _ _ _ hinner_fit]
      simp only [patchList, List.take_zero, List.nil_append, Nat.zero_add, List.drop_drop]
    have houter_fit : off.val + (src.val ++ s.val.drop (off.val + src.val.length)).length ≤
        s.val.length := by
      simp only [List.length_append, List.length_drop, hs_len, hsrc_len]; omega
    have houter : s.val.setSlice! off.val ((s.val.drop off.val).setSlice! 0 src.val) =
        patchList s.val off.val src.val := by
      rw [hinner, setSlice_eq_patchList _ _ _ houter_fit]
      unfold patchList
      have hdrop_nil : s.val.drop
          (off.val + (src.val ++ s.val.drop (off.val + src.val.length)).length) = [] := by
        apply List.drop_eq_nil_of_le
        simp only [List.length_append, List.length_drop, hs_len, hsrc_len]; omega
      rw [hdrop_nil, List.append_nil, List.append_assoc]
    have houter_len :
        (s.val.setSlice! off.val ((s.val.drop off.val).setSlice! 0 src.val)).length = N.val := by
      rw [houter, patchList_length _ _ _ (by omega), hs_len]
    simp only [Array.from_slice, Slice.drop, Array.to_slice, Slice.from_val, houter_len,
      ↓reduceDIte, Array.from_val]
    exact houter

private lemma ihat_put_array_eq {k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 100#usize) (off : Std.Usize) (src : Aeneas.Std.Array Std.U8 k)
    (hfit : off.val + k.val ≤ 100) :
    ∃ s', vole_mole.ihat.put s off (Aeneas.Std.Array.to_slice src) = .ok s' ∧
      s'.val = patchList s.val off.val src.val := by
  have hs_len : s.val.length = 100 := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hlen_src : src.to_slice.len.val = k.val := by
    simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val, hsrc_len]
  have hadd_le : off.val + src.to_slice.len.val ≤ UScalar.max .Usize := by
    have := uscalar_max_usize_ge; omega
  obtain ⟨e, he_eq, he_val⟩ := of_spec (UScalar.add_spec hadd_le)
  have he_val' : e.val = off.val + k.val := by omega
  unfold vole_mole.ihat.put
  dsimp only
  rw [he_eq]
  simp only [bind_ok]
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  have hcond : off ≤ e ∧ e.val ≤ s.to_slice.length := by
    refine ⟨?_, ?_⟩
    · change off.val ≤ e.val; omega
    · simp only [Slice.length, Array.to_slice, Slice.from_val, hs_len]; omega
  simp only [hcond, and_self, ↓reduceIte, bind_tc_ok, bind_ok, uncurry_apply_pair]
  unfold core.slice.Slice.copy_from_slice
  have hlen_eq :
      (Slice.from (List.slice off.val e.val s.to_slice.val) (by
        simp only [List.slice, List.length_take, List.length_drop, Array.to_slice, Slice.from_val,
          hs_len]
        have := usize_max_ge_u32; omega)).len = src.to_slice.len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val,
      List.slice, List.length_take, List.length_drop, hs_len, hsrc_len, he_val']
    omega
  simp only [hlen_eq, ↓reduceIte, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hfit' : off.val + src.val.length ≤ s.val.length := by omega
  have hset_len : (s.val.setSlice! off.val src.val).length = (100#usize).val := by
    rw [setSlice_eq_patchList _ _ _ hfit', patchList_length _ _ _ hfit', hs_len]; rfl
  simp only [Array.from_slice, Array.to_slice, Slice.from_val, hset_len, ↓reduceDIte,
    Array.from_val]
  exact setSlice_eq_patchList _ _ _ hfit'

private lemma array_update_eq {N : Std.Usize} (s : Aeneas.Std.Array Std.U8 N)
    (i : Std.Usize) (v : Std.U8) (hi : i.val < N.val) :
    ∃ s', Aeneas.Std.Array.update s i v = .ok s' ∧ s'.val = s.val.set i.val v := by
  have hi' : i.val < s.val.length := s.property.symm ▸ hi
  unfold Aeneas.Std.Array.update
  have hget : s[i]? = some (s.val[i.val]'hi') := by
    change s.val[i.val]? = some (s.val[i.val]'hi')
    exact List.getElem?_eq_getElem hi'
  rw [hget]
  exact ⟨_, rfl, Array.from_val _ _⟩

private lemma array_index_usize_eq {N : Std.Usize} (s : Aeneas.Std.Array Std.U8 N)
    (i : Std.Usize) (hi : i.val < N.val) :
    Aeneas.Std.Array.index_usize s i = .ok (s.val[i.val]'(s.property.symm ▸ hi)) := by
  have hi' : i.val < s.val.length := s.property.symm ▸ hi
  unfold Aeneas.Std.Array.index_usize
  have hget : s[i]? = some (s.val[i.val]'hi') := by
    change s.val[i.val]? = some (s.val[i.val]'hi')
    exact List.getElem?_eq_getElem hi'
  rw [hget]

private lemma make_dst_eq (p0 p1 p2 p3 ver purp idx : Std.U8) :
    vole_mole.voleith.make_dst (Array.make 4#usize [p0, p1, p2, p3]) ver purp idx =
      .ok (Array.make 7#usize [p0, p1, p2, p3, ver, purp, idx]) := by
  unfold vole_mole.voleith.make_dst
  rw [array_index_usize_eq _ 0#usize (by decide), bind_ok,
    array_index_usize_eq _ 1#usize (by decide), bind_ok,
    array_index_usize_eq _ 2#usize (by decide), bind_ok,
    array_index_usize_eq _ 3#usize (by decide), bind_ok]
  rfl

private lemma pr45_make_dst_eq (p0 p1 p2 p3 ver purp idx : Std.U8) :
    vole_mole_pr45.voleith.make_dst (Array.make 4#usize [p0, p1, p2, p3]) ver purp idx =
      .ok (Array.make 7#usize [p0, p1, p2, p3, ver, purp, idx]) := by
  unfold vole_mole_pr45.voleith.make_dst
  rw [array_index_usize_eq _ 0#usize (by decide), bind_ok,
    array_index_usize_eq _ 1#usize (by decide), bind_ok,
    array_index_usize_eq _ 2#usize (by decide), bind_ok,
    array_index_usize_eq _ 3#usize (by decide), bind_ok]
  rfl

/-! ### ACT KP800 state-encoding refinement (PR #46 and PR #45) -/

private lemma act_com_dst_eq :
    vole_mole.act.COM_DST =
      .ok (Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 99#u8, 48#u8]) := by
  rw [vole_mole.act.COM_DST, vole_mole.act.VERSION, make_dst_eq]

private lemma act_tag_dst_eq :
    vole_mole.act.TAG_DST =
      .ok (Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 116#u8, 48#u8]) := by
  rw [vole_mole.act.TAG_DST, vole_mole.act.VERSION, make_dst_eq]

private lemma act_com_off_ctx_eq : vole_mole.act.COM_OFF_CTX = .ok 32#usize := by
  rw [vole_mole.act.COM_OFF_CTX, vole_mole.act.COM_OFF_R]
  exact usize_add_eq 7#usize 25#usize 32#usize rfl

private lemma act_com_off_t_eq : vole_mole.act.COM_OFF_T = .ok 48#usize := by
  rw [vole_mole.act.COM_OFF_T, act_com_off_ctx_eq, bind_ok, vole_mole.act.CTX_BYTES]
  exact usize_add_eq 32#usize 16#usize 48#usize rfl

private lemma act_com_off_nf_eq : vole_mole.act.COM_OFF_NF = .ok 56#usize := by
  rw [vole_mole.act.COM_OFF_NF, act_com_off_t_eq, bind_ok, vole_mole.act.CREDIT_BYTES]
  exact usize_add_eq 48#usize 8#usize 56#usize rfl

private lemma act_tag_off_c_eq : vole_mole.act.TAG_OFF_C = .ok 32#usize := by
  rw [vole_mole.act.TAG_OFF_C]
  exact usize_add_eq 7#usize 25#usize 32#usize rfl

private lemma act_tag_off_x_eq : vole_mole.act.TAG_OFF_X = .ok 64#usize := by
  rw [vole_mole.act.TAG_OFF_X, act_tag_off_c_eq, bind_ok, vole_mole.act.COMMITMENT_BYTES]
  exact usize_add_eq 32#usize 32#usize 64#usize rfl

/-- `vole_mole.act.com_state` always succeeds and equals `actComState` byte-for-byte. -/
theorem act_com_state_eq
    (nf : Aeneas.Std.Array Std.U8 24#usize) (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    (t : Std.U64) (r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole.act.com_state nf ctx_iss t r =
      .ok (fixedBytesToArray 100#usize
        (actComState ⟨arrayToFixedBytes nf, arrayToFixedBytes ctx_iss,
          u64ToFixedBytesLE t, arrayToFixedBytes r⟩)) := by
  let dst : Aeneas.Std.Array Std.U8 7#usize :=
    Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 99#u8, 48#u8]
  let tb := core.num.U64.to_le_bytes t
  let s0 := Array.repeat 100#usize 0#u8
  obtain ⟨_, b0, hi0, hc0, hv0⟩ := array_copy_prefix_eq s0 dst (by decide)
  let s1 := b0 dst.to_slice
  obtain ⟨_, b1a, _, b1b, hi1a, hi1b, hc1, hv1⟩ :=
    array_copy_at_eq s1 7#usize r (by decide)
  let s2 := b1a (b1b r.to_slice)
  obtain ⟨_, b2a, _, b2b, hi2a, hi2b, hc2, hv2⟩ :=
    array_copy_at_eq s2 32#usize ctx_iss (by decide)
  let s3 := b2a (b2b ctx_iss.to_slice)
  obtain ⟨_, b3a, _, b3b, hi3a, hi3b, hc3, hv3⟩ :=
    array_copy_at_eq s3 48#usize tb (by decide)
  let s4 := b3a (b3b tb.to_slice)
  obtain ⟨_, b4a, _, b4b, hi4a, hi4b, hc4, hv4⟩ :=
    array_copy_at_eq s4 56#usize nf (by decide)
  unfold vole_mole.act.com_state
  rw [act_com_dst_eq, vole_mole.act.COM_OFF_R, vole_mole.act.R_BYTES,
    act_com_off_ctx_eq, vole_mole.act.CTX_BYTES, act_com_off_t_eq, vole_mole.act.CREDIT_BYTES,
    act_com_off_nf_eq, vole_mole.act.NF_BYTES]
  simp only [lift, hi0, hc0, hi1a, hi1b, hc1, hi2a, hi2b, hc2, hi3a, hi3b, hc3,
    hi4a, hi4b, hc4, bind_ok, uncurry_apply_pair, Result.ok.injEq, s0, s1, s2, s3, s4, dst, tb]
  apply array_eq_fixedBytesToArray_of_map
  have hval : (b4a (b4b nf.to_slice)).val =
      dst.val ++ r.val ++ List.replicate 9 0#u8 ++ ctx_iss.val ++ tb.val ++ nf.val ++
        List.replicate 20 0#u8 := by
    have h0 : s0.val = List.replicate 100 0#u8 := rfl
    have hdst_l : dst.val.length = 7 := rfl
    have hr_l : r.val.length = 16 := r.property
    have hctx_l : ctx_iss.val.length = 16 := ctx_iss.property
    have htb_l : tb.val.length = 8 := tb.property
    have hnf_l : nf.val.length = 24 := nf.property
    rw [hv4]; change patchList s4.val 56 nf.val = _
    rw [hv3]; change patchList (patchList s3.val 48 tb.val) 56 nf.val = _
    rw [hv2]; change patchList (patchList (patchList s2.val 32 ctx_iss.val) 48 tb.val) 56 nf.val = _
    rw [hv1]; change patchList (patchList (patchList (patchList s1.val 7 r.val) 32 ctx_iss.val)
      48 tb.val) 56 nf.val = _
    rw [hv0, h0]
    rw [patchList_zero_init dst.val 93 100 (by omega)]
    rw [patchList_replicate_step _ r.val 0 77 7 (by omega) 93 (by omega)]
    rw [patchList_replicate_step _ ctx_iss.val 9 52 32
      (by simp only [List.length_append, List.length_replicate, hdst_l, hr_l]) 77 (by omega)]
    rw [patchList_replicate_step _ tb.val 0 44 48
      (by simp only [List.length_append, List.length_replicate, hdst_l, hr_l, hctx_l]) 52
      (by omega)]
    rw [patchList_replicate_step _ nf.val 0 20 56
      (by simp only [List.length_append, List.length_replicate, hdst_l, hr_l, hctx_l, htb_l]) 44
      (by omega)]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  rw [hval]
  unfold actComState comSlotState
  change _ = (FixedBytes.ofListExact (n := 100) _ _).toList
  rw [FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    tb, u64_to_le_bytes_eq, comSlotBytes, kp800ComDefault, List.append_assoc]
  rfl

/-- Two-argument PR #46 `vole_mole.act.tag_state` always succeeds and equals `tagState 0`. -/
theorem act_tag_state_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (x : Std.U64) :
    vole_mole.act.tag_state c x =
      .ok (fixedBytesToArray 100#usize
        (tagState 0 (L := 8) (by decide) (arrayToFixedBytes c) (u64ToFixedBytesLE x))) := by
  let dst : Aeneas.Std.Array Std.U8 7#usize :=
    Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 116#u8, 48#u8]
  let xb := core.num.U64.to_le_bytes x
  let s0 := Array.repeat 100#usize 0#u8
  obtain ⟨_, b0, hi0, hc0, hv0⟩ := array_copy_prefix_eq s0 dst (by decide)
  let s1 := b0 dst.to_slice
  obtain ⟨_, b1a, _, b1b, hi1a, hi1b, hc1, hv1⟩ :=
    array_copy_at_eq s1 32#usize c (by decide)
  let s2 := b1a (b1b c.to_slice)
  obtain ⟨_, b2a, _, b2b, hi2a, hi2b, hc2, hv2⟩ :=
    array_copy_at_eq s2 64#usize xb (by decide)
  unfold vole_mole.act.tag_state
  rw [act_tag_dst_eq, act_tag_off_c_eq, vole_mole.act.COMMITMENT_BYTES,
    act_tag_off_x_eq, vole_mole.act.CREDIT_BYTES]
  simp only [lift, hi0, hc0, hi1a, hi1b, hc1, hi2a, hi2b, hc2, bind_ok, uncurry_apply_pair,
    Result.ok.injEq, s0, s1, s2, dst, xb]
  apply array_eq_fixedBytesToArray_of_map
  have hval : (b2a (b2b xb.to_slice)).val =
      dst.val ++ List.replicate 25 0#u8 ++ c.val ++ xb.val ++ List.replicate 28 0#u8 := by
    have h0 : s0.val = List.replicate 100 0#u8 := rfl
    have hdst_l : dst.val.length = 7 := rfl
    have hc_l : c.val.length = 32 := c.property
    have hxb_l : xb.val.length = 8 := xb.property
    rw [hv2]; change patchList s2.val 64 xb.val = _
    rw [hv1]; change patchList (patchList s1.val 32 c.val) 64 xb.val = _
    rw [hv0, h0]
    rw [patchList_zero_init dst.val 93 100 (by omega)]
    rw [patchList_replicate_step _ c.val 25 36 32 (by omega) 93 (by omega)]
    rw [patchList_replicate_step _ xb.val 0 28 64
      (by simp only [List.length_append, List.length_replicate, hdst_l, hc_l]) 36 (by omega)]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  rw [hval, tagState]
  change _ = (FixedBytes.ofListExact (n := 100) _ _).toList
  rw [FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    xb, u64_to_le_bytes_eq, tagBytes, List.append_assoc]
  rfl

/-- Unmodified PR #45 `vole_mole_pr45.act.com_state` coincides with `actComState`. -/
theorem pr45_act_com_state_eq
    (nf : Aeneas.Std.Array Std.U8 24#usize) (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    (t : Std.U64) (r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole_pr45.act.com_state nf ctx_iss t r =
      .ok (fixedBytesToArray 100#usize
        (actComState ⟨arrayToFixedBytes nf, arrayToFixedBytes ctx_iss,
          u64ToFixedBytesLE t, arrayToFixedBytes r⟩)) := by
  have hdst : vole_mole_pr45.act.COM_DST = vole_mole.act.COM_DST := by
    rw [vole_mole_pr45.act.COM_DST, vole_mole_pr45.act.VERSION, pr45_make_dst_eq, act_com_dst_eq]
  have hctx : vole_mole_pr45.act.COM_OFF_CTX = vole_mole.act.COM_OFF_CTX := by
    rw [vole_mole_pr45.act.COM_OFF_CTX, vole_mole_pr45.act.COM_OFF_R,
      vole_mole.act.COM_OFF_CTX, vole_mole.act.COM_OFF_R]
  have ht : vole_mole_pr45.act.COM_OFF_T = vole_mole.act.COM_OFF_T := by
    rw [vole_mole_pr45.act.COM_OFF_T, hctx, vole_mole_pr45.act.CTX_BYTES,
      vole_mole.act.COM_OFF_T, vole_mole.act.CTX_BYTES]
  have hnf : vole_mole_pr45.act.COM_OFF_NF = vole_mole.act.COM_OFF_NF := by
    rw [vole_mole_pr45.act.COM_OFF_NF, ht, vole_mole_pr45.act.CREDIT_BYTES,
      vole_mole.act.COM_OFF_NF, vole_mole.act.CREDIT_BYTES]
  have heq : vole_mole_pr45.act.com_state nf ctx_iss t r =
      vole_mole.act.com_state nf ctx_iss t r := by
    unfold vole_mole_pr45.act.com_state vole_mole.act.com_state
    rw [hdst, hctx, ht, hnf, vole_mole_pr45.act.COM_OFF_R, vole_mole.act.COM_OFF_R,
      vole_mole_pr45.act.R_BYTES, vole_mole.act.R_BYTES,
      vole_mole_pr45.act.CTX_BYTES, vole_mole.act.CTX_BYTES,
      vole_mole_pr45.act.CREDIT_BYTES, vole_mole.act.CREDIT_BYTES,
      vole_mole_pr45.act.NF_BYTES, vole_mole.act.NF_BYTES]
  exact heq.trans (act_com_state_eq nf ctx_iss t r)

private lemma pr45_tag_dst_eq :
    vole_mole_pr45.act.TAG_DST =
      .ok (Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 116#u8, 48#u8]) := by
  rw [vole_mole_pr45.act.TAG_DST, vole_mole_pr45.act.VERSION, pr45_make_dst_eq]

private lemma pr45_tag_off_c_eq : vole_mole_pr45.act.TAG_OFF_C = .ok 32#usize := by
  rw [vole_mole_pr45.act.TAG_OFF_C]; exact usize_add_eq 7#usize 25#usize 32#usize rfl

private lemma pr45_tag_off_x_eq : vole_mole_pr45.act.TAG_OFF_X = .ok 64#usize := by
  rw [vole_mole_pr45.act.TAG_OFF_X, pr45_tag_off_c_eq, bind_ok,
    vole_mole_pr45.act.COMMITMENT_BYTES]
  exact usize_add_eq 32#usize 32#usize 64#usize rfl

private lemma pr45_tag_off_ctx_eq : vole_mole_pr45.act.TAG_OFF_CTX = .ok 72#usize := by
  rw [vole_mole_pr45.act.TAG_OFF_CTX, pr45_tag_off_x_eq, bind_ok,
    vole_mole_pr45.act.CREDIT_BYTES]
  exact usize_add_eq 64#usize 8#usize 72#usize rfl

private lemma pr45_tag_off_init_eq : vole_mole_pr45.act.TAG_OFF_INIT = .ok 88#usize := by
  rw [vole_mole_pr45.act.TAG_OFF_INIT, pr45_tag_off_ctx_eq, bind_ok,
    vole_mole_pr45.act.CTX_BYTES]
  exact usize_add_eq 72#usize 16#usize 88#usize rfl

/-- Four-argument PR #45 `vole_mole_pr45.act.tag_state` always succeeds and equals `actTagState`. -/
theorem pr45_act_tag_state_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (is_init : Bool) (x : Std.U64)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole_pr45.act.tag_state c is_init x ctx_iss =
      .ok (fixedBytesToArray 100#usize
        (actTagState ⟨arrayToFixedBytes c, is_init, u64ToFixedBytesLE x,
          arrayToFixedBytes ctx_iss⟩)) := by
  let dst : Aeneas.Std.Array Std.U8 7#usize :=
    Array.make 7#usize [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 116#u8, 48#u8]
  let xb := core.num.U64.to_le_bytes x
  let flag := core.convert.num.FromU8Bool.from is_init
  let s0 := Array.repeat 100#usize 0#u8
  obtain ⟨_, b0, hi0, hc0, hv0⟩ := array_copy_prefix_eq s0 dst (by decide)
  let s1 := b0 dst.to_slice
  obtain ⟨_, b1a, _, b1b, hi1a, hi1b, hc1, hv1⟩ :=
    array_copy_at_eq s1 32#usize c (by decide)
  let s2 := b1a (b1b c.to_slice)
  obtain ⟨_, b2a, _, b2b, hi2a, hi2b, hc2, hv2⟩ :=
    array_copy_at_eq s2 64#usize xb (by decide)
  let s3 := b2a (b2b xb.to_slice)
  obtain ⟨_, b3a, _, b3b, hi3a, hi3b, hc3, hv3⟩ :=
    array_copy_at_eq s3 72#usize ctx_iss (by decide)
  let s4 := b3a (b3b ctx_iss.to_slice)
  obtain ⟨s5, hupd, hv5⟩ := array_update_eq s4 88#usize flag (by decide)
  unfold vole_mole_pr45.act.tag_state
  rw [pr45_tag_dst_eq, pr45_tag_off_c_eq, vole_mole_pr45.act.COMMITMENT_BYTES,
    pr45_tag_off_x_eq, vole_mole_pr45.act.CREDIT_BYTES,
    pr45_tag_off_ctx_eq, vole_mole_pr45.act.CTX_BYTES, pr45_tag_off_init_eq]
  simp only [lift, hi0, hc0, hi1a, hi1b, hc1, hi2a, hi2b, hc2, hi3a, hi3b, hc3,
    bind_ok, uncurry_apply_pair, hupd, Result.ok.injEq, s0, s1, s2, s3, s4, dst, xb, flag]
  apply array_eq_fixedBytesToArray_of_map
  have hval4 : s4.val =
      (dst.val ++ List.replicate 25 0#u8 ++ c.val ++ xb.val ++ ctx_iss.val) ++
        List.replicate 12 0#u8 := by
    have h0 : s0.val = List.replicate 100 0#u8 := rfl
    have hdst_l : dst.val.length = 7 := rfl
    have hc_l : c.val.length = 32 := c.property
    have hxb_l : xb.val.length = 8 := xb.property
    have hctx_l : ctx_iss.val.length = 16 := ctx_iss.property
    change (b3a (b3b ctx_iss.to_slice)).val = _
    rw [hv3]; change patchList s3.val 72 ctx_iss.val = _
    rw [hv2]; change patchList (patchList s2.val 64 xb.val) 72 ctx_iss.val = _
    rw [hv1]; change patchList (patchList (patchList s1.val 32 c.val) 64 xb.val)
      72 ctx_iss.val = _
    rw [hv0, h0]
    rw [patchList_zero_init dst.val 93 100 (by omega)]
    rw [patchList_replicate_step _ c.val 25 36 32 (by omega) 93 (by omega)]
    rw [patchList_replicate_step _ xb.val 0 28 64
      (by simp only [List.length_append, List.length_replicate, hdst_l, hc_l]) 36 (by omega)]
    rw [patchList_replicate_step _ ctx_iss.val 0 12 72
      (by simp only [List.length_append, List.length_replicate, hdst_l, hc_l, hxb_l]) 28
      (by omega)]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  have hpre_len :
      (dst.val ++ List.replicate 25 0#u8 ++ c.val ++ xb.val ++ ctx_iss.val).length = 88 := by
    have hc_l : c.val.length = 32 := c.property
    have hxb_l : xb.val.length = 8 := xb.property
    have hctx_l : ctx_iss.val.length = 16 := ctx_iss.property
    simp only [List.length_append, List.length_replicate, hc_l, hxb_l, hctx_l,
      show dst.val.length = 7 from rfl]
  have hval5 : s5.val =
      (dst.val ++ List.replicate 25 0#u8 ++ c.val ++ xb.val ++ ctx_iss.val) ++
        [flag] ++ List.replicate 11 0#u8 := by
    rw [hv5, hval4]
    have h88 : (88#usize).val = 88 := rfl
    have hrep : List.replicate 12 0#u8 = 0#u8 :: List.replicate 11 0#u8 := rfl
    rw [h88, hrep, List.set_append_right 88 flag hpre_len.le, hpre_len, Nat.sub_self,
      List.set_cons_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hflag_map : u8ToByte flag = if is_init then (1 : Cslib.Crypto.Byte) else 0 := by
    cases is_init <;> rfl
  rw [hval5, actTagState]
  change _ = (FixedBytes.ofListExact (n := 100) _ _).toList
  rw [FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, u8ToByte_zero,
    hflag_map, array_val_map_u8ToByte, xb, u64_to_le_bytes_eq, List.append_assoc]
  rfl

/-- Corollary: bit `704` of the PR #45 `act.tag_state` output equals `is_init`, and the remaining
bits `705..711` of byte `88` are all `false`. -/
theorem pr45_act_tag_state_initBit
    (c : Aeneas.Std.Array Std.U8 32#usize) (is_init : Bool) (x : Std.U64)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    {s : Aeneas.Std.Array Std.U8 100#usize}
    (hs : vole_mole_pr45.act.tag_state c is_init x ctx_iss = .ok s) :
    stateBit (arrayToFixedBytes s) ⟨704, by decide⟩ = is_init ∧
      ∀ b : Fin 7, stateBit (arrayToFixedBytes s) ⟨705 + b.val, by omega⟩ = false := by
  rw [pr45_act_tag_state_eq, Result.ok.injEq] at hs
  subst hs
  rw [arrayToFixedBytes_fixedBytesToArray]
  exact actTagState_initBit _

/-- Corollary (via `actTagState_eq_tagState_iff`): exact `VERSION = 0` overlap between PR #45's
4-argument `act.tag_state` and PR #46's 2-argument `act.tag_state`. -/
theorem pr45_act_tag_state_eq_act_tag_state_iff
    (c₁ c₂ : Aeneas.Std.Array Std.U8 32#usize) (is_init : Bool) (x₁ x₂ : Std.U64)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole_pr45.act.tag_state c₁ is_init x₁ ctx_iss = vole_mole.act.tag_state c₂ x₂ ↔
      arrayToFixedBytes c₁ = arrayToFixedBytes c₂ ∧ is_init = false ∧
        u64ToFixedBytesLE x₁ = u64ToFixedBytesLE x₂ ∧ arrayToFixedBytes ctx_iss = fun _ => 0 := by
  rw [pr45_act_tag_state_eq, act_tag_state_eq, Result.ok.injEq]
  have hinj : ∀ a b : FixedBytes 100,
      fixedBytesToArray 100#usize a = fixedBytesToArray 100#usize b ↔ a = b := fun a b =>
    ⟨fun h => by
      have h' := congrArg arrayToFixedBytes h
      simpa only [arrayToFixedBytes_fixedBytesToArray] using h', congrArg _⟩
  rw [hinj]
  exact actTagState_eq_tagState_iff _ _ _

/-! ### IHAT KP800 state-encoding refinement -/

private lemma ihat_com_dst_eq :
    vole_mole.ihat.COM_DST =
      .ok (Array.make 7#usize [109#u8, 111#u8, 117#u8, 115#u8, 1#u8, 99#u8, 48#u8]) := by
  rw [vole_mole.ihat.COM_DST, vole_mole.ihat.VERSION, make_dst_eq]

private lemma ihat_derive_dst_eq :
    vole_mole.ihat.DERIVE_DST =
      .ok (Array.make 7#usize [109#u8, 111#u8, 117#u8, 115#u8, 1#u8, 100#u8, 48#u8]) := by
  rw [vole_mole.ihat.DERIVE_DST, vole_mole.ihat.VERSION, make_dst_eq]

private lemma ihat_com_off_ctx_eq : vole_mole.ihat.COM_OFF_CTX_ISS = .ok 32#usize := by
  rw [vole_mole.ihat.COM_OFF_CTX_ISS, vole_mole.ihat.COM_OFF_R]
  exact usize_add_eq 7#usize 25#usize 32#usize rfl

private lemma ihat_com_off_nf_key_eq : vole_mole.ihat.COM_OFF_NF_KEY = .ok 48#usize := by
  rw [vole_mole.ihat.COM_OFF_NF_KEY, ihat_com_off_ctx_eq, bind_ok, vole_mole.ihat.CTX_BYTES]
  exact usize_add_eq 32#usize 16#usize 48#usize rfl

private lemma ihat_derive_off_ctx_eq : vole_mole.ihat.DERIVE_OFF_CTX_RED = .ok 32#usize := by
  rw [vole_mole.ihat.DERIVE_OFF_CTX_RED, vole_mole.ihat.DERIVE_OFF_NF_KEY]
  exact usize_add_eq 7#usize 25#usize 32#usize rfl

private lemma ihat_derive_off_show_eq : vole_mole.ihat.DERIVE_OFF_SHOW_INDEX = .ok 48#usize := by
  rw [vole_mole.ihat.DERIVE_OFF_SHOW_INDEX, ihat_derive_off_ctx_eq, bind_ok,
    vole_mole.ihat.CTX_BYTES]
  exact usize_add_eq 32#usize 16#usize 48#usize rfl

/-- `vole_mole.ihat.com_state` always succeeds and equals `ihatComState` byte-for-byte. -/
theorem ihat_com_state_eq
    (nf_key ctx_iss r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole.ihat.com_state nf_key ctx_iss r =
      .ok (fixedBytesToArray 100#usize
        (ihatComState ⟨arrayToFixedBytes nf_key, arrayToFixedBytes ctx_iss,
          arrayToFixedBytes r⟩)) := by
  let dst : Aeneas.Std.Array Std.U8 7#usize :=
    Array.make 7#usize [109#u8, 111#u8, 117#u8, 115#u8, 1#u8, 99#u8, 48#u8]
  let s0 := Array.repeat 100#usize 0#u8
  obtain ⟨s1, hp1, hv1⟩ := ihat_put_array_eq s0 0#usize dst (by decide)
  obtain ⟨s2, hp2, hv2⟩ := ihat_put_array_eq s1 7#usize r (by decide)
  obtain ⟨s3, hp3, hv3⟩ := ihat_put_array_eq s2 32#usize ctx_iss (by decide)
  obtain ⟨s4, hp4, hv4⟩ := ihat_put_array_eq s3 48#usize nf_key (by decide)
  unfold vole_mole.ihat.com_state
  rw [ihat_com_dst_eq, vole_mole.ihat.COM_OFF_R, ihat_com_off_ctx_eq, ihat_com_off_nf_key_eq]
  simp only [lift, hp1, hp2, hp3, hp4, bind_ok, Result.ok.injEq, s0, dst]
  apply array_eq_fixedBytesToArray_of_map
  have hval : s4.val =
      dst.val ++ r.val ++ List.replicate 9 0#u8 ++ ctx_iss.val ++ nf_key.val ++
        List.replicate 36 0#u8 := by
    have h0 : s0.val = List.replicate 100 0#u8 := rfl
    have hdst_l : dst.val.length = 7 := rfl
    have hr_l : r.val.length = 16 := r.property
    have hctx_l : ctx_iss.val.length = 16 := ctx_iss.property
    have hnk_l : nf_key.val.length = 16 := nf_key.property
    rw [hv4, hv3, hv2, hv1, h0]
    change patchList (patchList (patchList (patchList (List.replicate 100 0#u8) 0 dst.val)
      7 r.val) 32 ctx_iss.val) 48 nf_key.val = _
    rw [patchList_zero_init dst.val 93 100 (by omega)]
    rw [patchList_replicate_step _ r.val 0 77 7 (by omega) 93 (by omega)]
    rw [patchList_replicate_step _ ctx_iss.val 9 52 32
      (by simp only [List.length_append, List.length_replicate, hdst_l, hr_l]) 77 (by omega)]
    rw [patchList_replicate_step _ nf_key.val 0 36 48
      (by simp only [List.length_append, List.length_replicate, hdst_l, hr_l, hctx_l]) 52
      (by omega)]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  rw [hval]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    ihatComState, FixedBytes.toList_ofListExact, List.append_assoc]
  rfl

/-- `vole_mole.ihat.derive_state` always succeeds and equals `ihatDeriveState` byte-for-byte. -/
theorem ihat_derive_state_eq
    (nf_key ctx_red : Aeneas.Std.Array Std.U8 16#usize) (show_index : Std.U16) :
    vole_mole.ihat.derive_state nf_key ctx_red show_index =
      .ok (fixedBytesToArray 100#usize
        (ihatDeriveState ⟨arrayToFixedBytes nf_key, arrayToFixedBytes ctx_red,
          u16ToFixedBytesLE show_index⟩)) := by
  let dst : Aeneas.Std.Array Std.U8 7#usize :=
    Array.make 7#usize [109#u8, 111#u8, 117#u8, 115#u8, 1#u8, 100#u8, 48#u8]
  let sb := core.num.U16.to_le_bytes show_index
  let s0 := Array.repeat 100#usize 0#u8
  obtain ⟨s1, hp1, hv1⟩ := ihat_put_array_eq s0 0#usize dst (by decide)
  obtain ⟨s2, hp2, hv2⟩ := ihat_put_array_eq s1 7#usize nf_key (by decide)
  obtain ⟨s3, hp3, hv3⟩ := ihat_put_array_eq s2 32#usize ctx_red (by decide)
  obtain ⟨s4, hp4, hv4⟩ := ihat_put_array_eq s3 48#usize sb (by decide)
  unfold vole_mole.ihat.derive_state
  rw [ihat_derive_dst_eq, vole_mole.ihat.DERIVE_OFF_NF_KEY, ihat_derive_off_ctx_eq,
    ihat_derive_off_show_eq]
  simp only [lift, hp1, hp2, hp3, hp4, bind_ok, Result.ok.injEq, s0, dst, sb]
  apply array_eq_fixedBytesToArray_of_map
  have hval : s4.val =
      dst.val ++ nf_key.val ++ List.replicate 9 0#u8 ++ ctx_red.val ++ sb.val ++
        List.replicate 50 0#u8 := by
    have h0 : s0.val = List.replicate 100 0#u8 := rfl
    have hdst_l : dst.val.length = 7 := rfl
    have hnk_l : nf_key.val.length = 16 := nf_key.property
    have hctx_l : ctx_red.val.length = 16 := ctx_red.property
    have hsb_l : sb.val.length = 2 := sb.property
    rw [hv4, hv3, hv2, hv1, h0]
    change patchList (patchList (patchList (patchList (List.replicate 100 0#u8) 0 dst.val)
      7 nf_key.val) 32 ctx_red.val) 48 sb.val = _
    rw [patchList_zero_init dst.val 93 100 (by omega)]
    rw [patchList_replicate_step _ nf_key.val 0 77 7 (by omega) 93 (by omega)]
    rw [patchList_replicate_step _ ctx_red.val 9 52 32
      (by simp only [List.length_append, List.length_replicate, hdst_l, hnk_l]) 77 (by omega)]
    rw [patchList_replicate_step _ sb.val 0 50 48
      (by simp only [List.length_append, List.length_replicate, hdst_l, hnk_l, hctx_l]) 52
      (by omega)]
    simp only [List.replicate_zero, List.append_nil, List.append_assoc]
  rw [hval]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    sb, u16_to_le_bytes_eq, ihatDeriveState, FixedBytes.toList_ofListExact, List.append_assoc]
  rfl

/-! ### IHAT anchor selector bit/byte length refinement -/

private lemma log2_pred_add_one_eq_clog {n : ℕ} (hn : 2 ≤ n) :
    (n - 1).log2 + 1 = Nat.clog 2 n := by
  have hne : n - 1 ≠ 0 := by omega
  have hlo : 2 ^ (n - 1).log2 ≤ n - 1 := Nat.log2_self_le hne
  have hhi : n - 1 < 2 ^ ((n - 1).log2 + 1) := Nat.lt_log2_self
  have hle : Nat.clog 2 n ≤ (n - 1).log2 + 1 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hlt : (n - 1).log2 < Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  omega

/-- For every `n : Std.Usize`, `vole_mole.ihat.selector_bits n` succeeds and returns
`anchorSelectorBits n.val = Nat.clog 2 n.val`. -/
theorem ihat_selector_bits_eq (n : Std.Usize) :
    ∃ k : Std.Usize, vole_mole.ihat.selector_bits n = .ok k ∧
      k.val = anchorSelectorBits n.val := by
  unfold vole_mole.ihat.selector_bits
  by_cases hle : n ≤ 1#usize
  · simp only [hle, ↓reduceIte]
    refine ⟨0#usize, rfl, ?_⟩
    have hn : n.val ≤ 1 := hle
    exact (Nat.clog_of_right_le_one (b := 2) hn).symm
  · simp only [hle, ↓reduceIte]
    have hge2 : 2 ≤ n.val := by
      have : ¬ n.val ≤ 1 := hle; omega
    obtain ⟨i, hi_eq, hi_val, _⟩ :=
      of_spec (UScalar.sub_spec (x := n) (y := 1#usize) (by change 1 ≤ n.val; omega))
    have hi_val' : i.val = n.val - 1 := hi_val
    have hi_ne : i.val ≠ 0 := by omega
    rw [hi_eq, bind_ok]
    unfold core.num.Usize.ilog2
    simp only [hi_ne, ↓reduceDIte, lift, bind_ok]
    have hlog_lt : i.val.log2 < 64 := by
      have hi_lt : i.val < 2 ^ 64 := by
        have hm := i.hmax
        change i.val < 2 ^ System.Platform.numBits at hm
        rcases System.Platform.numBits_eq with h | h <;> (rw [h] at hm; omega)
      by_contra hge
      have hpow : 2 ^ 64 ≤ 2 ^ i.val.log2 := Nat.pow_le_pow_right (by omega) (by omega)
      have hself : 2 ^ i.val.log2 ≤ i.val := Nat.log2_self_le hi_ne
      omega
    have hcast_val :
        ∀ (hpf : i.val.log2 < 2 ^ UScalarTy.U32.numBits),
          (UScalar.cast .Usize (UScalar.ofNatCore (ty := .U32) i.val.log2 hpf)).val =
            i.val.log2 := by
      intro hpf
      change (BitVec.setWidth UScalarTy.Usize.numBits
        (UScalar.ofNatCore (ty := .U32) i.val.log2 hpf).bv).toNat = i.val.log2
      rw [BitVec.toNat_setWidth]
      change i.val.log2 % 2 ^ System.Platform.numBits = i.val.log2
      apply Nat.mod_eq_of_lt
      rcases System.Platform.numBits_eq with h | h <;> (rw [h]; omega)
    have hadd_le : ∀ (hpf : i.val.log2 < 2 ^ UScalarTy.U32.numBits),
        (UScalar.cast .Usize (UScalar.ofNatCore (ty := .U32) i.val.log2 hpf)).val +
          (1#usize).val ≤ UScalar.max .Usize := by
      intro hpf
      rw [hcast_val hpf]
      have h1 : (1#usize).val = 1 := rfl
      have hmax := uscalar_max_usize_ge
      omega
    obtain ⟨k, hk_eq, hk_val⟩ := of_spec (UScalar.add_spec (hadd_le _))
    refine ⟨k, hk_eq, ?_⟩
    rw [hk_val, hcast_val, hi_val']
    change (n.val - 1).log2 + 1 = Nat.clog 2 n.val
    exact log2_pred_add_one_eq_clog hge2

/-- For every `n : Std.Usize`, `vole_mole.ihat.selector_bytes n` succeeds and returns
`anchorSelectorBytes n.val = (Nat.clog 2 n.val + 7) / 8`. -/
theorem ihat_selector_bytes_eq (n : Std.Usize) :
    ∃ b : Std.Usize, vole_mole.ihat.selector_bytes n = .ok b ∧
      b.val = anchorSelectorBytes n.val := by
  unfold vole_mole.ihat.selector_bytes
  obtain ⟨k, hk_eq, hk_val⟩ := ihat_selector_bits_eq n
  rw [hk_eq, bind_ok]
  obtain ⟨b, hb_eq, hb_val⟩ :=
    usize_div_ceil_eq_add_sub_div k 8#usize (by change 0 < 8; omega)
  refine ⟨b, hb_eq, ?_⟩
  rw [hb_val, hk_val, anchorSelectorBytes]
  rfl

private lemma committed_states_bytes_eq :
    vole_mole.circuit.keccak800.COMMITTED_STATES_BYTES = .ok 100#usize := by
  rw [vole_mole.circuit.keccak800.COMMITTED_STATES_BYTES,
    vole_mole.circuit.keccak800.NUM_COMMITTED_STATES, vole_mole.circuit.keccak800.STATE_BYTES]
  exact usize_mul_eq 1#usize 100#usize 100#usize rfl

private lemma redeem_wit_off_b_eq :
    vole_mole.ihat.redeem.REDEEM_WIT_OFF_B = .ok 353#usize := by
  have h1 : vole_mole.ihat.redeem.REDEEM_WIT_OFF_NF_KEY = .ok 16#usize := by
    rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_NF_KEY, vole_mole.ihat.redeem.REDEEM_WIT_OFF_R,
      vole_mole.ihat.R_BYTES]
    exact usize_add_eq 0#usize 16#usize 16#usize rfl
  have h2 : vole_mole.ihat.redeem.REDEEM_WIT_OFF_SHOW_INDEX = .ok 32#usize := by
    rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_SHOW_INDEX, h1, bind_ok, vole_mole.ihat.NF_KEY_BYTES]
    exact usize_add_eq 16#usize 16#usize 32#usize rfl
  have h3 : vole_mole.ihat.redeem.REDEEM_WIT_OFF_S = .ok 34#usize := by
    rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_S, h2, bind_ok, vole_mole.ihat.SHOW_INDEX_BYTES]
    exact usize_add_eq 32#usize 2#usize 34#usize rfl
  have h4 : vole_mole.ihat.redeem.REDEEM_WIT_OFF_COM_STATES = .ok 153#usize := by
    rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_COM_STATES, h3, bind_ok, uov.N, bind_ok]
    exact usize_add_eq 34#usize 119#usize 153#usize rfl
  have h5 : vole_mole.ihat.redeem.REDEEM_WIT_OFF_DERIVE_STATES = .ok 253#usize := by
    rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_DERIVE_STATES, h4, bind_ok,
      committed_states_bytes_eq, bind_ok]
    exact usize_add_eq 153#usize 100#usize 253#usize rfl
  rw [vole_mole.ihat.redeem.REDEEM_WIT_OFF_B, h5, bind_ok, committed_states_bytes_eq, bind_ok]
  exact usize_add_eq 253#usize 100#usize 353#usize rfl

/-- For every `n : Std.Usize`, `vole_mole.ihat.redeem.redeem_witness_bytes n` succeeds and equals
`353 + anchorSelectorBytes n.val` (153 B witness + 200 B committed `s7` states + selector bytes). -/
theorem ihat_redeem_witness_bytes_eq (n : Std.Usize) :
    ∃ w : Std.Usize, vole_mole.ihat.redeem.redeem_witness_bytes n = .ok w ∧
      w.val = 353 + anchorSelectorBytes n.val := by
  unfold vole_mole.ihat.redeem.redeem_witness_bytes
  obtain ⟨b, hb_eq, hb_val⟩ := ihat_selector_bytes_eq n
  rw [hb_eq, bind_ok, redeem_wit_off_b_eq, bind_ok]
  have hbits_le : anchorSelectorBits n.val ≤ 64 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    have hm := n.hmax; change n.val < 2 ^ System.Platform.numBits at hm
    rcases System.Platform.numBits_eq with h | h <;> (rw [h] at hm; omega)
  have hadd_le : (353#usize).val + b.val ≤ UScalar.max .Usize := by
    rw [hb_val, anchorSelectorBytes]
    have h353 : (353#usize).val = 353 := rfl
    have hmax := uscalar_max_usize_ge
    omega
  obtain ⟨w, hw_eq, hw_val⟩ := of_spec (UScalar.add_spec hadd_le)
  refine ⟨w, hw_eq, ?_⟩
  rw [hw_val, hb_val]; rfl

/-! ### VOLEitH `Layout.with_degree` refinement -/

private lemma max_qs_degree_eq : vole_mole.voleith.params.MAX_QS_DEGREE = .ok 61#usize := by
  rw [vole_mole.voleith.params.MAX_QS_DEGREE, vole_mole.voleith.params.KOS_MASKS,
    usize_sub_eq 4#usize 1#usize 3#usize (by decide) rfl, bind_ok]
  exact usize_sub_eq 64#usize 3#usize 61#usize (by decide) rfl

private lemma n_mult_bytes_eq : vole_mole.voleith.params.N_MULT_BYTES = .ok 39#usize := by
  rw [vole_mole.voleith.params.N_MULT_BYTES, vole_mole.voleith.params.N_MULT]
  obtain ⟨z, hz, hzv⟩ := usize_div_ceil_eq_add_sub_div 312#usize 8#usize (by decide)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq hzv))

/-- Generic refinement for `vole_mole.voleith.params.Layout.with_degree`: for any `ParamSet` with
`TAU = tau` (`1 ≤ tau`), `MAX_USED_K = maxK`, and `OPEN_BYTES = tau * 32 + tOpen * 16`, whenever
`L = ⟨witness_bytes, qs_degree, reuse_crt⟩` is `Valid` and both the padded VOLE row count and
`L.proofBytes tau tOpen` fit in `Usize.max`, `Layout.with_degree` succeeds and matches
`VoleithWireLayout.{nMask, corrBytes, kosRows, proofBytes}`. -/
theorem layout_with_degree_eq {P : Type*} (inst : vole_mole.voleith.params.ParamSet P)
    (tau maxK openB : Std.Usize) (tOpen : ℕ)
    (htau_eq : inst.TAU = .ok tau) (htau_pos : 1 ≤ tau.val)
    (hmaxK_eq : inst.MAX_USED_K = .ok maxK)
    (hopen_eq : inst.OPEN_BYTES = .ok openB)
    (hopen_val : openB.val = tau.val * 32 + tOpen * 16)
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hvalid : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid)
    (hrows_fit :
      let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
      ((L.corrBytes * 8 + L.nMask * maxK.val + 255) / 256) * 256 ≤ Usize.max)
    (hproof_fit :
      (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).proofBytes
        tau.val tOpen ≤ Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
    ∃ out : vole_mole.voleith.params.Layout,
      vole_mole.voleith.params.Layout.with_degree inst witness_bytes reuse_crt qs_degree =
        .ok out ∧
      out.n_mask.val = L.nMask ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.corr_rows.val + (out.qs_degree.val - 1) = L.kosRows ∧
      out.proof_bytes.val = L.proofBytes tau.val tOpen := by
  dsimp only at hrows_fit ⊢
  set L : VoleithWireLayout := ⟨witness_bytes.val, qs_degree.val, reuse_crt⟩
  obtain ⟨hd_lo, hd_hi, hreuse_16⟩ := hvalid
  dsimp only [L] at hd_lo hd_hi hreuse_16
  have hmax_eq : UScalar.max .Usize = Usize.max := UScalar.max_USize_eq
  have hpf_def : L.proofBytes tau.val tOpen =
      L.corrBytes * (tau.val - 1) + L.nMask * 39 + 64 + witness_bytes.val +
        (qs_degree.val - 1) * 16 + (tau.val * 32 + tOpen * 16) + 16 + 16 + 4 := rfl
  have hnm_def : L.nMask = (qs_degree.val - 1) + 4 := rfl
  have hcb_def : L.corrBytes = witness_bytes.val + if reuse_crt then 0 else 16 := rfl
  have hcb_ge : witness_bytes.val ≤ L.corrBytes := by
    rw [hcb_def]; cases reuse_crt <;> omega
  have hrows_le_pad : L.corrBytes * 8 + L.nMask * maxK.val ≤
      ((L.corrBytes * 8 + L.nMask * maxK.val + 255) / 256) * 256 := by omega
  have ha1 : qs_degree ≥ 2#usize := hd_lo
  have ha2 : qs_degree ≤ 61#usize := hd_hi
  have ha3 : ((¬ reuse_crt = true) || decide (witness_bytes ≥ 16#usize)) = true := by
    cases hrc : reuse_crt
    · simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_or]
    · have hw16 : witness_bytes ≥ 16#usize := hreuse_16 hrc
      simp only [decide_eq_true hw16, Bool.or_true]
  obtain ⟨i1, hi1, hi1v, _⟩ := of_spec (UScalar.sub_spec (x := qs_degree) (y := 1#usize)
    (by change 1 ≤ qs_degree.val; omega))
  have hi1v' : i1.val = qs_degree.val - 1 := hi1v
  obtain ⟨n_mask, hnm, hnmv⟩ := of_spec (UScalar.add_spec (x := i1) (y := 4#usize)
    (by rw [hmax_eq]; change i1.val + 4 ≤ Usize.max; omega))
  have hnmv' : n_mask.val = L.nMask := by rw [hnmv, hi1v', hnm_def]; rfl
  obtain ⟨cmult, hcm, hcmv⟩ := of_spec (UScalar.mul_spec (x := n_mask) (y := 39#usize)
    (by rw [hmax_eq]; change n_mask.val * 39 ≤ Usize.max; omega))
  have hcmv' : cmult.val = L.nMask * 39 := by rw [hcmv, hnmv']; rfl
  obtain ⟨qsp, hqsp, hqspv⟩ := of_spec (UScalar.mul_spec (x := i1) (y := 16#usize)
    (by rw [hmax_eq]; change i1.val * 16 ≤ Usize.max; omega))
  have hqspv' : qsp.val = (qs_degree.val - 1) * 16 := by rw [hqspv, hi1v']; rfl
  obtain ⟨wrows, hwr, hwrv⟩ := of_spec (UScalar.mul_spec (x := witness_bytes) (y := 8#usize)
    (by rw [hmax_eq]; change witness_bytes.val * 8 ≤ Usize.max; omega))
  let lbl : Std.Usize := if reuse_crt then 0#usize else 16#usize
  have hlbl_if : (if reuse_crt = true then Result.ok 0#usize else Result.ok 16#usize) =
      Result.ok lbl := by cases reuse_crt <;> rfl
  have hlbl_val : lbl.val = if reuse_crt then 0 else 16 := by cases reuse_crt <;> rfl
  let lro : Std.Usize := if reuse_crt then 0#usize else wrows
  have hlro_if : (if reuse_crt = true then Result.ok 0#usize else Result.ok wrows) =
      Result.ok lro := by cases reuse_crt <;> rfl
  obtain ⟨cb, hcb, hcbv⟩ := of_spec (UScalar.add_spec (x := witness_bytes) (y := lbl)
    (by rw [hmax_eq, hlbl_val]; omega))
  have hcbv' : cb.val = L.corrBytes := by rw [hcbv, hlbl_val, hcb_def]
  obtain ⟨crows, hcr, hcrv⟩ := of_spec (UScalar.mul_spec (x := cb) (y := 8#usize)
    (by rw [hmax_eq]; change cb.val * 8 ≤ Usize.max; omega))
  have hcrv' : crows.val = L.corrBytes * 8 := by rw [hcrv, hcbv']; rfl
  obtain ⟨i4, hi4, hi4v⟩ := of_spec (UScalar.mul_spec (x := n_mask) (y := maxK)
    (by rw [hmax_eq, hnmv']; omega))
  have hi4v' : i4.val = L.nMask * maxK.val := by rw [hi4v, hnmv']
  obtain ⟨vrows, hvr, hvrv⟩ := of_spec (UScalar.add_spec (x := crows) (y := i4)
    (by rw [hmax_eq, hcrv', hi4v']; omega))
  have hvrv' : vrows.val = L.corrBytes * 8 + L.nMask * maxK.val := by rw [hvrv, hcrv', hi4v']
  obtain ⟨i5, hi5, hi5v⟩ := usize_div_ceil_eq_add_sub_div vrows 256#usize (by decide)
  have hi5v' : i5.val = (L.corrBytes * 8 + L.nMask * maxK.val + 255) / 256 := by
    rw [hi5v, hvrv']; rfl
  obtain ⟨rpad, hrpad, _⟩ := of_spec (UScalar.mul_spec (x := i5) (y := 256#usize)
    (by rw [hmax_eq, hi5v']; exact hrows_fit))
  obtain ⟨cblk, hcblk, _⟩ := UScalar.div_spec rpad (y := 128#usize) (by decide)
  obtain ⟨i6, hi6, hi6v⟩ := usize_div_ceil_eq_add_sub_div vrows 8#usize (by decide)
  have hi6_ge : cb.val ≤ i6.val := by
    rw [hi6v, hvrv', hcbv']
    change L.corrBytes ≤ (L.corrBytes * 8 + L.nMask * maxK.val + 7) / 8
    omega
  obtain ⟨eb, heb, _⟩ := of_spec (UScalar.sub_spec hi6_ge)
  obtain ⟨i8, hi8, hi8v, _⟩ := of_spec (UScalar.sub_spec (x := tau) (y := 1#usize)
    (by change 1 ≤ tau.val; exact htau_pos))
  have hi8v' : i8.val = tau.val - 1 := hi8v
  obtain ⟨i9, hi9, hi9v⟩ := of_spec (UScalar.mul_spec (x := cb) (y := i8)
    (by rw [hmax_eq, hcbv', hi8v']; omega))
  have hi9v' : i9.val = L.corrBytes * (tau.val - 1) := by rw [hi9v, hcbv', hi8v']
  obtain ⟨ocm, hocm, hocmv⟩ := of_spec (UScalar.add_spec (x := 0#usize) (y := i9)
    (by rw [hmax_eq]; change 0 + i9.val ≤ Usize.max; omega))
  have hocmv' : ocm.val = L.corrBytes * (tau.val - 1) := by
    rw [hocmv, hi9v']; change 0 + _ = _; omega
  obtain ⟨ovc, hovc, hovcv⟩ := of_spec (UScalar.add_spec (x := ocm) (y := cmult)
    (by rw [hmax_eq, hocmv', hcmv']; omega))
  obtain ⟨ocor, hocor, hocorv⟩ := of_spec (UScalar.add_spec (x := ovc) (y := 64#usize)
    (by rw [hmax_eq]; change ovc.val + 64 ≤ Usize.max; omega))
  have hocorv' : ocor.val = ovc.val + 64 := hocorv
  obtain ⟨oqs, hoqs, hoqsv⟩ := of_spec (UScalar.add_spec (x := ocor) (y := witness_bytes)
    (by rw [hmax_eq]; omega))
  obtain ⟨oop, hoop, hoopv⟩ := of_spec (UScalar.add_spec (x := oqs) (y := qsp)
    (by rw [hmax_eq]; omega))
  obtain ⟨odel, hodel, hodelv⟩ := of_spec (UScalar.add_spec (x := oop) (y := openB)
    (by rw [hmax_eq]; omega))
  obtain ⟨oiv, hoiv, hoivv⟩ := of_spec (UScalar.add_spec (x := odel) (y := 16#usize)
    (by rw [hmax_eq]; change odel.val + 16 ≤ Usize.max; omega))
  have hoivv' : oiv.val = odel.val + 16 := hoivv
  obtain ⟨octr, hoctr, hoctrv⟩ := of_spec (UScalar.add_spec (x := oiv) (y := 16#usize)
    (by rw [hmax_eq]; change oiv.val + 16 ≤ Usize.max; omega))
  have hoctrv' : octr.val = oiv.val + 16 := hoctrv
  obtain ⟨pb, hpb, hpbv⟩ := of_spec (UScalar.add_spec (x := octr) (y := 4#usize)
    (by rw [hmax_eq]; change octr.val + 4 ≤ Usize.max; omega))
  have hpbv' : pb.val = octr.val + 4 := hpbv
  unfold vole_mole.voleith.params.Layout.with_degree
  rw [max_qs_degree_eq, vole_mole.voleith.params.KOS_MASKS, n_mult_bytes_eq,
    vole_mole.voleith.params.VOLE_CHECK_PROOF_BYTES, hmaxK_eq, htau_eq, hopen_eq]
  simp only [massert, ha1, ha2, ha3, ↓reduceIte, bind_ok, hi1, hnm, hcm, hqsp, hwr,
    hlbl_if, hlro_if, hcb, hcr, hi4, hvr, hi5, hrpad, hcblk, hi6, heb, hi8, hi9,
    hocm, hovc, hocor, hoqs, hoop, hodel, hoiv, hoctr, hpb]
  refine ⟨_, rfl, hnmv', hcbv', ?_, ?_⟩
  · simp only [VoleithWireLayout.kosRows, hcrv', L]; omega
  · dsimp only; omega

private lemma em128f_params_eq :
    let inst : vole_mole.voleith.params.ParamSet _ :=
      vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet
    inst.TAU = .ok 17#usize ∧ inst.MAX_USED_K = .ok 8#usize ∧
      inst.OPEN_BYTES = .ok 2224#usize := by
  dsimp only [vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet]
  rw [vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.TAU,
    vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS,
    vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.T_OPEN,
    vole_mole.voleith.bavc.HASH_LEN]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [bind_ok, usize_rem_eq 120#usize 17#usize 1#usize (by decide) rfl,
      usize_div_eq 120#usize 17#usize 7#usize (by decide) rfl, lift]
    have hcast : UScalar.cast_fromBool .Usize (decide (1#usize > 0#usize)) = 1#usize := by
      have hgt : (1#usize > 0#usize) := by decide
      rw [decide_eq_true hgt, UScalar.cast_fromBool]
      simp only [↓reduceIte]
      apply UScalar.eq_of_val_eq
      change 1 % 2 ^ System.Platform.numBits = 1
      rcases System.Platform.numBits_eq with h | h <;> rw [h]
    rw [hcast]
    exact usize_add_eq 7#usize 1#usize 8#usize rfl
  · simp only [bind_ok, usize_mul_eq 17#usize 32#usize 544#usize rfl,
      usize_mul_eq 105#usize 16#usize 1680#usize rfl]
    exact usize_add_eq 544#usize 1680#usize 2224#usize rfl

private lemma em128s_params_eq :
    let inst : vole_mole.voleith.params.ParamSet _ :=
      vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet
    inst.TAU = .ok 11#usize ∧ inst.MAX_USED_K = .ok 11#usize ∧
      inst.OPEN_BYTES = .ok 2000#usize := by
  dsimp only [vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet]
  rw [vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.TAU,
    vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS,
    vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.T_OPEN,
    vole_mole.voleith.bavc.HASH_LEN]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [bind_ok, usize_rem_eq 121#usize 11#usize 0#usize (by decide) rfl,
      usize_div_eq 121#usize 11#usize 11#usize (by decide) rfl, lift]
    have hcast : UScalar.cast_fromBool .Usize (decide (0#usize > 0#usize)) = 0#usize := by
      have hngt : ¬ (0#usize > 0#usize) := by decide
      rw [decide_eq_false hngt, UScalar.cast_fromBool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply UScalar.eq_of_val_eq
      change 0 % 2 ^ System.Platform.numBits = 0
      exact Nat.zero_mod _
    rw [hcast]
    exact usize_add_eq 11#usize 0#usize 11#usize rfl
  · simp only [bind_ok, usize_mul_eq 11#usize 32#usize 352#usize rfl,
      usize_mul_eq 103#usize 16#usize 1648#usize rfl]
    exact usize_add_eq 352#usize 1648#usize 2000#usize rfl

/-- `Layout.with_degree` for `Em128f` (`τ = 17`, `T_OPEN = 105`) matches `VoleithWireLayout` for
every valid `(witness_bytes, qs_degree, reuse_crt)` whose `em128fProofBytes` fits in `Usize.max`. -/
theorem layout_with_degree_em128f_eq
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hvalid : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid)
    (hfit : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).em128fProofBytes ≤
      Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
    ∃ out : vole_mole.voleith.params.Layout,
      vole_mole.voleith.params.Layout.with_degree
        vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt qs_degree = .ok out ∧
      out.n_mask.val = L.nMask ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.corr_rows.val + (out.qs_degree.val - 1) = L.kosRows ∧
      out.proof_bytes.val = L.em128fProofBytes := by
  obtain ⟨htau, hmaxK, hopen⟩ := em128f_params_eq
  have hrows :
      (((VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).corrBytes * 8 +
        (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).nMask * (8#usize).val +
        255) / 256) * 256 ≤ Usize.max := by
    have h8 : (8#usize).val = 8 := rfl
    simp only [VoleithWireLayout.em128fProofBytes, VoleithWireLayout.proofBytes, h8] at hfit ⊢
    omega
  exact layout_with_degree_eq _ 17#usize 8#usize 2224#usize 105 htau (by decide) hmaxK hopen rfl
    witness_bytes reuse_crt qs_degree hvalid hrows hfit

/-- `Layout.with_degree` for `Em128s` (`τ = 11`, `T_OPEN = 103`) matches `VoleithWireLayout` for
every valid `(witness_bytes, qs_degree, reuse_crt)` whose `em128sProofBytes` fits in `Usize.max`. -/
theorem layout_with_degree_em128s_eq
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hvalid : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid)
    (hfit : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).em128sProofBytes ≤
      Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
    ∃ out : vole_mole.voleith.params.Layout,
      vole_mole.voleith.params.Layout.with_degree
        vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt qs_degree = .ok out ∧
      out.n_mask.val = L.nMask ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.corr_rows.val + (out.qs_degree.val - 1) = L.kosRows ∧
      out.proof_bytes.val = L.em128sProofBytes := by
  obtain ⟨htau, hmaxK, hopen⟩ := em128s_params_eq
  have hrows :
      (((VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).corrBytes * 8 +
        (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).nMask * (11#usize).val +
        255) / 256) * 256 ≤ Usize.max := by
    have h11 : (11#usize).val = 11 := rfl
    simp only [VoleithWireLayout.em128sProofBytes, VoleithWireLayout.proofBytes, h11] at hfit ⊢
    omega
  exact layout_with_degree_eq _ 11#usize 11#usize 2000#usize 103 htau (by decide) hmaxK hopen rfl
    witness_bytes reuse_crt qs_degree hvalid hrows hfit

/-- Degree-`32` specialization of `layout_with_degree_em128f_eq` (`n_mask = 35`). -/
theorem layout_with_degree_em128f_d32
    (witness_bytes : Std.Usize) (reuse_crt : Bool)
    (hreuse : reuse_crt = true → 16 ≤ witness_bytes.val)
    (hfit : (VoleithWireLayout.mk witness_bytes.val 32 reuse_crt).em128fProofBytes ≤ Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val 32 reuse_crt
    ∃ out : vole_mole.voleith.params.Layout,
      vole_mole.voleith.params.Layout.with_degree
        vole_mole.voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt 32#usize = .ok out ∧
      out.n_mask.val = 35 ∧ out.corr_bytes.val = L.corrBytes ∧
      out.proof_bytes.val = L.em128fProofBytes := by
  obtain ⟨out, hout, hnm, hcb, _, hpb⟩ :=
    layout_with_degree_em128f_eq witness_bytes reuse_crt 32#usize
      ⟨show (2 : ℕ) ≤ 32 by decide, show (32 : ℕ) ≤ 61 by decide, hreuse⟩ hfit
  exact ⟨out, hout, hnm, hcb, hpb⟩

/-- Degree-`32` specialization of `layout_with_degree_em128s_eq` (`n_mask = 35`). -/
theorem layout_with_degree_em128s_d32
    (witness_bytes : Std.Usize) (reuse_crt : Bool)
    (hreuse : reuse_crt = true → 16 ≤ witness_bytes.val)
    (hfit : (VoleithWireLayout.mk witness_bytes.val 32 reuse_crt).em128sProofBytes ≤ Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val 32 reuse_crt
    ∃ out : vole_mole.voleith.params.Layout,
      vole_mole.voleith.params.Layout.with_degree
        vole_mole.voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt 32#usize = .ok out ∧
      out.n_mask.val = 35 ∧ out.corr_bytes.val = L.corrBytes ∧
      out.proof_bytes.val = L.em128sProofBytes := by
  obtain ⟨out, hout, hnm, hcb, _, hpb⟩ :=
    layout_with_degree_em128s_eq witness_bytes reuse_crt 32#usize
      ⟨show (2 : ℕ) ≤ 32 by decide, show (32 : ℕ) ≤ 61 by decide, hreuse⟩ hfit
  exact ⟨out, hout, hnm, hcb, hpb⟩

/-- Whenever `VoleithWireLayout.Valid` fails, `Layout.with_degree` fails its assertion guard. -/
theorem layout_with_degree_fail_of_not_valid {P : Type*}
    (inst : vole_mole.voleith.params.ParamSet P)
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hinv : ¬ (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid) :
    vole_mole.voleith.params.Layout.with_degree inst witness_bytes reuse_crt qs_degree =
      .fail .assertionFailure := by
  unfold vole_mole.voleith.params.Layout.with_degree
  rw [max_qs_degree_eq]
  by_cases h1 : qs_degree ≥ 2#usize
  · by_cases h2 : qs_degree ≤ 61#usize
    · have h3 : (decide (¬ reuse_crt = true) || decide (witness_bytes ≥ 16#usize)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        apply hinv
        refine ⟨h1, h2, fun hrc => ?_⟩
        subst hrc
        simp only [not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at hc
        exact hc
      simp only [massert, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_fail]
    · simp only [massert, h1, h2, ↓reduceIte, bind_ok, bind_fail]
  · simp only [massert, h1, ↓reduceIte, bind_fail]

end VoleMoleRefinement
