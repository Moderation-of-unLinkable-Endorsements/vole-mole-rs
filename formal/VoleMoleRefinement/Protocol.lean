/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Layout
public import VoleMoleRefinement.KeccakPlain
public import VoleMoleRefinement.KeccakCircuit
public import VoleMoleRefinement.UovRlc
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhat.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.Scheme

/-!
# End-to-end protocol refinement for `VOLE-ACT`, `VOLE-IHAT`, and `PoMFRIT`

Capstone refinement module connecting the Aeneas-extracted Rust protocol code in `VoleMoleRust`
(`src/act/{mod,issue,spend}.rs`, `src/ihat/{mod,issue}.rs`, `src/blind_sign/{mod,issue}.rs`, and
`src/circuit/keccak800.rs`) directly to the concrete `CslibFrontier` specifications
(`VoleAct.Scheme`, `VoleIhat.Scheme`, and `PoMFRIT.Scheme`) instantiated at
`keccakP800Perm keccakRC`:

* **`KP800` primitive refinement**: `ihat_prefix_eq`, `act_commit_eq` (squeezed `(c, nf)` pair),
  `act_tag_eq` (salted 5-argument tag), `ihat_commit_eq`, `ihat_tag_eq`, `ihat_derive_eq`.
* **Proof-free salted `VOLE-ACT` issuance & spend-refund**: `act_expand_issue_seed_spec`,
  `act_issue_request_with_seed_spec`, `act_issue_response_with_salt_spec`,
  `act_finalize_issue_spec`, `act_finalize_issue_ok_iff`, `act_issue_roundtrip`,
  `act_issue_refund_with_salt_spec`, `act_finalize_spend_spec`, and
  `act_spend_refund_roundtrip`.
* **Proof-free salted `VOLE-IHAT` issuance**: `ihat_xof_spec`,
  `ihat_issue_request_with_seed_spec`, `ihat_issue_response_with_salt_spec`,
  `ihat_finalize_issue_spec`, `ihat_finalize_issue_ok_iff`, and `ihat_issue_roundtrip`.
* **`PoMFRIT` blind signing**: `blind_sign_commit_to_refresher_spec`,
  `blind_sign_hash_to_target_spec`, and `blind_sign_issue_response_spec`.
* **Prover ↔ circuit ↔ plain `Keccak-p[800, 12]` consistency**: `qs_keccak_matches_keccak_p800`
  combining `encode_committed_states_eq`, `qs_keccak_iff`, and `keccak_p800_eq`.
* **Direct `ActConfig` / `IhatConfig` bridges**: `rust_act_primitives_eq_voleActConfig` and
  `rust_ihat_primitives_eq_voleIhatConfig`, linking the extracted Rust primitives directly to the
  `mint.com`, `mint.tag`, `deriveNf`, and cap/mode fields of `voleActConfig` and `voleIhatConfig`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.VoleAct
open Cslib.Crypto.AnonymousToken.VoleIhat
open Cslib.Crypto.AnonymousToken.PoMFRIT
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open vole_mole

/-! ### Private Aeneas slice, array, and scalar helpers -/

private lemma of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma usize_add_eq (a b c : Std.Usize) (h : a.val + b.val = c.val) :
    a + b = Result.ok c := by
  have hle : a.val + b.val ≤ UScalar.max .Usize := by
    rw [h, UScalar.max_USize_eq, Usize.max, Usize.numBits]
    have := c.hmax; omega
  obtain ⟨z, hz, hzv⟩ := of_spec (UScalar.add_spec hle)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (hzv.trans h)))

private lemma list_slice_zero_eq_take {α : Type} (k : ℕ) (l : List α) :
    List.slice 0 k l = l.take k := by
  simp only [List.slice, List.drop_zero, Nat.sub_zero]

private lemma slice_index_to_eq (K : Std.Usize) (s : Slice Std.U8) (hK : K.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      s { «end» := K } =
      .ok (Slice.from (s.val.take K.val) (by
        rw [List.length_take]; have := s.property; omega)) := by
  have hle : K.val ≤ s.length := hK
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [hle, ↓reduceIte, Result.ok.injEq]
  rw [Slice.eq_iff]
  simp only [Slice.from_val, list_slice_zero_eq_take]

private lemma slice_index_from_eq (off : Std.Usize) (s : Slice Std.U8)
    (hoff : off.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      s { start := off } =
      .ok (Slice.from (s.val.drop off.val) (by
        rw [List.length_drop]; have := s.property; omega)) := by
  have hle : off.val ≤ s.length := hoff
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index
  simp only [hle, ↓reduceIte, Slice.drop]

private lemma slice_index_range_eq (lo hi : Std.Usize) (s : Slice Std.U8)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      s { start := lo, «end» := hi } =
      .ok (Slice.from (List.slice lo.val hi.val s.val) (by
        simp only [List.slice, List.length_take, List.length_drop]
        have := s.property; omega)) := by
  have hcond : lo ≤ hi ∧ hi.val ≤ s.length := ⟨hlo, hhi⟩
  unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
    core.slice.index.SliceIndexRangeUsizeSlice.index
  simp only [hcond, and_self, ↓reduceIte]

private lemma try_from_slice_ok (K : Std.Usize) (s : Slice Std.U8) (hK : s.val.length = K.val) :
    core.array.TryFromArrayCopySlice.try_from K core.marker.CopyU8 s =
      .ok (.Ok (Aeneas.Std.Array.make K s.val hK)) := by
  have hK' : s.length = K.val := hK
  simp only [core.array.TryFromArrayCopySlice.try_from, hK', ↓reduceDIte, Result.ok.injEq,
    core.result.Result.Ok.injEq]
  apply Aeneas.Std.Array.ext
  simp only [Aeneas.Std.Array.from_val, Aeneas.Std.Array.make_val]

private lemma array_prefix_eq {N : Std.Usize} (K : Std.Usize)
    (s : Aeneas.Std.Array Std.U8 N) (hK : K.val ≤ N.val) :
    (do
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) s { «end» := K }
      let r ← core.array.TryFromArrayCopySlice.try_from K core.marker.CopyU8 s1
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError r) =
      .ok (fixedBytesToArray K
        (fun i => arrayToFixedBytes s ⟨i.val, lt_of_lt_of_le i.isLt hK⟩)) := by
  have hKs : K.val ≤ s.to_slice.val.length := by
    rw [Aeneas.Std.Array.val_to_slice, s.property]; exact hK
  have htake_len : (Slice.from (s.to_slice.val.take K.val) (by
      rw [List.length_take]; have := s.to_slice.property; omega)).val.length = K.val := by
    rw [Slice.from_val, List.length_take]; exact Nat.min_eq_left hKs
  unfold core.array.Array.index core.ops.index.IndexSlice
  dsimp only
  rw [slice_index_to_eq K s.to_slice hKs, bind_tc_ok,
    try_from_slice_ok K _ htake_len, bind_tc_ok]
  simp only [core.result.Result.unwrap, Result.ok.injEq]
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp only [Aeneas.Std.Array.make_val, Slice.from_val, Aeneas.Std.Array.val_to_slice,
      List.length_take, s.property, fixedBytesToArray, List.length_ofFn]
    exact Nat.min_eq_left hK
  · intro i hi1 hi2
    simp only [Aeneas.Std.Array.make_val, Slice.from_val, Aeneas.Std.Array.val_to_slice,
      List.getElem_take, fixedBytesToArray, List.getElem_ofFn, arrayToFixedBytes_apply,
      byteToU8_u8ToByte]

private lemma keccak_p800_fixedBytes_eq (b : FixedBytes 100) :
    circuit.keccak800.keccak_p800 (fixedBytesToArray 100#usize b) =
      .ok (fixedBytesToArray 100#usize (keccakP800Perm keccakRC b)) := by
  obtain ⟨out, hok, hfb⟩ := keccak_p800_eq (fixedBytesToArray 100#usize b)
  rw [arrayToFixedBytes_fixedBytesToArray] at hfb
  have hout : out = fixedBytesToArray 100#usize (keccakP800Perm keccakRC b) := by
    change out = fixedBytesToArray 100#usize (keccakP800Bytes keccakRC b)
    rw [← hfb, fixedBytesToArray_arrayToFixedBytes]
  exact hok.trans (congrArg Result.ok hout)

private lemma kp800Com32OutputEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 32 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 32 ≤ 100)⟩) =
      (kp800Com32OutputEquiv s).1 := by
  funext i; rfl

private lemma uovTargetOutputEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 45 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 45 ≤ 100)⟩) =
      (uovTargetOutputEquiv s).1 := by
  funext i; rfl

private lemma ihatDeriveOutputEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 24 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 24 ≤ 100)⟩) =
      (ihatDeriveOutputEquiv s).1 := by
  funext i; rfl

private lemma array_val_map_u8ToByte {n : Std.Usize} (a : Aeneas.Std.Array Std.U8 n) :
    a.val.map u8ToByte = (arrayToFixedBytes a).toList := by
  apply List.ext_getElem
  · simp only [List.length_map, a.property, FixedBytes.length_toList]
  · intro i hi1 hi2
    simp only [List.getElem_map, FixedBytes.toList, List.getElem_ofFn, arrayToFixedBytes_apply]

private lemma partialEqArray_u8_ne_eq {N : Std.Usize}
    (a0 a1 : Aeneas.Std.Array Std.U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a0 a1 =
      .ok (decide (a0 ≠ a1)) := by
  have heq_slice :
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a0 a1 =
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a0.to_slice a1.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp only [Aeneas.Std.Array.length_to_slice, Aeneas.Std.Array.val_to_slice,
      Aeneas.Std.Array.length, a0.property, a1.property]
  have hne_u8 : ∀ x y : Std.U8,
      core.cmp.PartialEqU8.ne x y ⦃ b => b = true ↔ ¬ (x = y) ⦄ := by
    intro x y
    simp only [core.cmp.impls.PartialEqU8.ne, liftFun2, WP.spec_ok, decide_eq_true_eq]
  obtain ⟨b, hb_eq, hb_iff⟩ :=
    of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
      a0.to_slice a1.to_slice hne_u8)
  have hslice_iff : a0.to_slice = a1.to_slice ↔ a0 = a1 := by
    constructor
    · intro h
      apply Aeneas.Std.Array.ext
      have hv := congrArg Slice.val h
      simpa only [Aeneas.Std.Array.val_to_slice] using hv
    · intro h; rw [h]
  unfold core.array.equality.PartialEqArray.ne
  rw [heq_slice, hb_eq, bind_tc_ok, Result.ok.injEq]
  by_cases h : a0 = a1
  · have hbt : b = true := hb_iff.mpr (hslice_iff.mpr h)
    simp only [h, hbt, not_true_eq_false, decide_false, ne_eq]
  · have hbf : b = false := by
      cases b with
      | false => rfl
      | true => exact (h (hslice_iff.mp (hb_iff.mp rfl))).elim
    simp only [hbf, Bool.false_eq_true, not_false_eq_true, decide_true, ne_eq, h]

private lemma u64_from_le_bytes_to_le_bytes (x : Std.U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  have hbv : (core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x)).bv = x.bv := by
    dsimp only [core.num.U64.from_le_bytes, UScalar.bv]
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hi64 : i < 64 := hi
    have hlen : (core.num.U64.to_le_bytes x).val.length = 8 :=
      (core.num.U64.to_le_bytes x).property
    have hle_len : x.bv.toLEBytes.length = 8 := by rw [BitVec.toLEBytes_length]
    rw [BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ i
      (by simp only [List.length_map, hlen]; omega)]
    simp only [core.num.U64.to_le_bytes, Aeneas.Std.Array.from_val, List.getElem_map]
    have htb := BitVec.toLEBytes_getElem_testBit x.bv (i / 8) (i % 8)
      (by omega) ⟨Nat.mod_lt _ (by omega), by omega⟩
    change (x.bv.toLEBytes[i / 8]'(by omega)).testBit (i % 8) = x.bv[i]'hi
    rw [htb]
    congr 1
    omega
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hbv)

/-! ### Private byte-packing helpers for ACT (143 B) and IHAT (135 B) responses -/

private lemma usize_val_le_max (x : Std.Usize) : x.val ≤ Usize.max := by
  rw [Usize.max, Usize.numBits]; have := x.hmax; omega

private lemma from_slice_repeat_eq {N : Std.Usize} (bs : List Std.U8) (hbs : bs.length = N.val)
    (hmax : bs.length ≤ Usize.max) :
    (Aeneas.Std.Array.repeat N 0#u8).from_slice (Slice.from bs hmax) =
      Aeneas.Std.Array.make N bs hbs := by
  apply Aeneas.Std.Array.ext
  simp only [Array.from_slice, Slice.from_val, hbs, ↓reduceDIte, Array.from_val, Array.make_val]

private lemma array_copy_to_eq {N k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 N) (src : Aeneas.Std.Array Std.U8 k)
    (hfit : k.val ≤ N.val) :
    ∃ s1 back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
        s { «end» := k } = .ok (s1, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Aeneas.Std.Array.to_slice src) =
        .ok (Aeneas.Std.Array.to_slice src) ∧
      (back (Aeneas.Std.Array.to_slice src)).val = src.val ++ s.val.drop k.val := by
  have hs_len : s.val.length = N.val := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hle : k.val ≤ s.to_slice.length := by
    simp only [Slice.length, Array.val_to_slice, hs_len]; exact hfit
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
  simp only [hle, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    have hlen :
        (Slice.from (List.slice 0 k.val s.to_slice.val) (by
          simp only [list_slice_zero_eq_take, List.length_take, Array.val_to_slice, hs_len]
          have := usize_val_le_max N; omega)).len = src.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val, list_slice_zero_eq_take,
        List.length_take, Array.val_to_slice, hs_len, hsrc_len, Nat.min_eq_left hfit]
    simp only [hlen, ↓reduceIte]
  · have hset : s.val.setSlice! 0 src.val = src.val ++ s.val.drop k.val := by
      simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, hs_len, hsrc_len,
        Nat.sub_zero, Nat.min_eq_left hfit, List.take_of_length_le hsrc_len.le]
    have hset_len : (src.val ++ s.val.drop k.val).length = N.val := by
      rw [List.length_append, hsrc_len, List.length_drop, hs_len]; omega
    simp only [Array.from_slice, Array.val_to_slice, Slice.from_val, hset, hset_len, ↓reduceDIte,
      Array.from_val]

private lemma array_copy_from_to_eq {N off k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 N) (src : Aeneas.Std.Array Std.U8 k)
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
      (back1 (back2 (Aeneas.Std.Array.to_slice src))).val =
        s.val.take off.val ++ src.val ++ s.val.drop (off.val + k.val) := by
  have hs_len : s.val.length = N.val := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hle1 : off.val ≤ s.to_slice.length := by
    simp only [Slice.length, Array.val_to_slice, hs_len]; omega
  have hle2 : k.val ≤ (s.to_slice.drop off).length := by
    simp only [Slice.length, Slice.drop, Slice.from_val, Array.val_to_slice, List.length_drop,
      hs_len]; omega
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
          Array.val_to_slice, hs_len]
        have := usize_val_le_max N; omega))
  simp only [hle2, ↓reduceIte]
  refine ⟨_, _, trivial, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    have hlen_eq :
        (Slice.from (List.slice 0 k.val (s.to_slice.drop off).val) (by
          simp only [list_slice_zero_eq_take, List.length_take, Slice.drop, Slice.from_val,
            Array.val_to_slice, List.length_drop, hs_len]
          have := usize_val_le_max N; omega)).len = src.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.from_val, list_slice_zero_eq_take,
        List.length_take, Slice.drop, Array.val_to_slice, List.length_drop, hs_len, hsrc_len]
      omega
    simp only [hlen_eq, ↓reduceIte]
  · have hinner : (s.val.drop off.val).setSlice! 0 src.val =
        src.val ++ s.val.drop (off.val + k.val) := by
      simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, List.length_drop,
        hs_len, hsrc_len, Nat.sub_zero, show min k.val (N.val - off.val) = k.val by omega,
        List.take_of_length_le hsrc_len.le, List.drop_drop, Nat.add_comm off.val k.val]
    have houter : s.val.setSlice! off.val ((s.val.drop off.val).setSlice! 0 src.val) =
        s.val.take off.val ++ src.val ++ s.val.drop (off.val + k.val) := by
      rw [hinner]
      have hlen_in : (src.val ++ s.val.drop (off.val + k.val)).length = N.val - off.val := by
        rw [List.length_append, hsrc_len, List.length_drop, hs_len]; omega
      have hdrop_nil : s.val.drop (off.val + (N.val - off.val)) = [] :=
        List.drop_eq_nil_of_le (by rw [hs_len]; omega)
      simp only [List.setSlice!, hs_len, hlen_in, Nat.min_self,
        List.take_of_length_le hlen_in.le, hdrop_nil, List.append_nil, List.append_assoc]
    have houter_len :
        (s.val.take off.val ++ src.val ++ s.val.drop (off.val + k.val)).length = N.val := by
      rw [List.length_append, List.length_append, List.length_take, hsrc_len,
        List.length_drop, hs_len]; omega
    simp only [Array.from_slice, Slice.drop, Array.val_to_slice, Slice.from_val, houter,
      houter_len, ↓reduceDIte, Array.from_val]

private lemma array_copy_from_eq {N off k : Std.Usize}
    (s : Aeneas.Std.Array Std.U8 N) (src : Aeneas.Std.Array Std.U8 k)
    (hfit : off.val + k.val = N.val) :
    ∃ s1 back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
        s { start := off } = .ok (s1, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Aeneas.Std.Array.to_slice src) =
        .ok (Aeneas.Std.Array.to_slice src) ∧
      (back (Aeneas.Std.Array.to_slice src)).val = s.val.take off.val ++ src.val := by
  have hs_len : s.val.length = N.val := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hle : off.val ≤ s.to_slice.length := by
    simp only [Slice.length, Array.val_to_slice, hs_len]; omega
  unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
    core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  simp only [hle, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · unfold core.slice.Slice.copy_from_slice
    have hlen : (s.to_slice.drop off).len = src.to_slice.len := by
      apply UScalar.eq_of_val_eq
      simp only [Slice.len_val, Slice.length, Slice.drop, Slice.from_val, Array.val_to_slice,
        List.length_drop, hs_len, hsrc_len]; omega
    simp only [hlen, ↓reduceIte]
  · have hdrop_nil : s.val.drop (off.val + k.val) = [] :=
      List.drop_eq_nil_of_le (by rw [hs_len]; omega)
    have hset : s.val.setSlice! off.val src.val = s.val.take off.val ++ src.val := by
      simp only [List.setSlice!, hs_len, hsrc_len,
        show min k.val (N.val - off.val) = k.val by omega,
        List.take_of_length_le hsrc_len.le, hdrop_nil, List.append_nil]
    have hset_len : (s.val.take off.val ++ src.val).length = N.val := by
      rw [List.length_append, List.length_take, hsrc_len, hs_len]; omega
    simp only [Array.from_slice, Array.val_to_slice, Slice.from_val, hset, hset_len, ↓reduceDIte,
      Array.from_val]

private lemma act_pack_response_val (tb : Aeneas.Std.Array Std.U8 8#usize)
    (salt : Aeneas.Std.Array Std.U8 16#usize) (sig : Aeneas.Std.Array Std.U8 119#usize) :
    ∃ (resp : Aeneas.Std.Array Std.U8 143#usize),
      (do
        let (s, index_mut_back) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
            (Array.repeat 143#usize 0#u8) { «end» := act.BALANCE_BYTES }
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s tb.to_slice
        let (s3, index_mut_back1) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
            (index_mut_back s2) { start := act.BALANCE_BYTES }
        let (s4, index_mut_back2) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s3
            { «end» := act.SALT_BYTES }
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 salt.to_slice
        let i ← act.BALANCE_BYTES + act.SALT_BYTES
        let (s8, index_mut_back3) ←
          core.array.Array.index_mut (core.ops.index.IndexMutSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8))
            (index_mut_back1 (index_mut_back2 s6)) { start := i }
        let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 sig.to_slice
        Result.ok (core.result.Result.Ok (index_mut_back3 s10) :
          core.result.Result (Array Std.U8 143#usize) act.Error)) =
        .ok (core.result.Result.Ok resp) ∧
      resp.val = tb.val ++ salt.val ++ sig.val := by
  let r0 := Array.repeat 143#usize 0#u8
  obtain ⟨_, back0, h0, hc0, hv0⟩ := array_copy_to_eq r0 tb (by decide)
  let r1 := back0 tb.to_slice
  obtain ⟨_, back1, _, back2, h1, h2, hc1, hv1⟩ := array_copy_from_to_eq r1 salt (off := 8#usize)
    (by decide)
  let r2 := back1 (back2 salt.to_slice)
  obtain ⟨_, back3, h3, hc2, hv2⟩ := array_copy_from_eq r2 sig (off := 24#usize) (by decide)
  have h24 : (8#usize + 16#usize : Result Std.Usize) = Result.ok 24#usize :=
    usize_add_eq 8#usize 16#usize 24#usize rfl
  refine ⟨back3 sig.to_slice, ?_, ?_⟩
  · rw [act.BALANCE_BYTES, act.SALT_BYTES]
    simp only [h0, hc0, h1, h2, hc1, h24, h3, hc2, bind_tc_ok, r0, r1, r2]
  · have htb_l : tb.val.length = 8 := tb.property
    have hsalt_l : salt.val.length = 16 := salt.property
    have hr1 : r1.val = tb.val ++ List.replicate 135 0#u8 := by
      rw [hv0]; simp only [r0, Array.repeat_val, show (143#usize).val = 143 from rfl,
        show (8#usize).val = 8 from rfl, List.drop_replicate]
    have hr2 : r2.val = tb.val ++ salt.val ++ List.replicate 119 0#u8 := by
      rw [hv1, hr1]
      have hdrop8 : (tb.val ++ List.replicate 135 0#u8).drop (8 + 16) =
          List.replicate 119 0#u8 := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [htb_l]; decide),
          List.nil_append, htb_l, List.drop_replicate]
      simp only [show (8#usize).val = 8 from rfl, show (16#usize).val = 16 from rfl,
        List.take_left' htb_l, hdrop8]
    rw [hv2, hr2]
    have hpre_l : (tb.val ++ salt.val).length = 24 := by
      rw [List.length_append, htb_l, hsalt_l]
    simp only [show (24#usize).val = 24 from rfl, List.take_left' hpre_l]

/-! ### 1. `KP800` primitive refinement (`prefix`, `act.{commit,tag}`,
`ihat.{commit,tag,derive}`) -/

/-- `vole_mole.ihat.prefix K s` succeeds for every `K.val ≤ 100` and returns the leading `K` bytes
of the `100`-byte state `s`. -/
theorem ihat_prefix_eq (K : Std.Usize) (s : Aeneas.Std.Array Std.U8 100#usize)
    (hK : K.val ≤ 100) :
    ihat.prefix K s =
      .ok (fixedBytesToArray K
        (fun i => arrayToFixedBytes s ⟨i.val, lt_of_lt_of_le i.isLt hK⟩)) := by
  unfold ihat.prefix
  exact array_prefix_eq K s hK

/-- `vole_mole.act.commit t r` always succeeds and returns the squeezed `(c : 32 B, nf : 24 B)`
pair `kp800ActComSplit (keccakP800Perm keccakRC) t.val (arrayToFixedBytes r)`, i.e. simultaneously
`kp800ActCom` and `kp800ActDeriveNf`. -/
theorem act_commit_eq (t : Std.U64) (r : Aeneas.Std.Array Std.U8 24#usize) :
    let pair := kp800ActComSplit (keccakP800Perm keccakRC) t.val (arrayToFixedBytes r)
    act.commit t r =
      .ok (fixedBytesToArray 32#usize pair.1, fixedBytesToArray 24#usize pair.2) := by
  dsimp only
  let outB : FixedBytes 100 :=
    keccakP800Perm keccakRC (actComState ⟨u64ToFixedBytesLE t, arrayToFixedBytes r⟩)
  let outA : Aeneas.Std.Array Std.U8 100#usize := fixedBytesToArray 100#usize outB
  have h56 : act.COMMITMENT_BYTES + act.NF_BYTES = Result.ok 56#usize := by
    rw [act.COMMITMENT_BYTES, act.NF_BYTES]; exact usize_add_eq 32#usize 24#usize 56#usize rfl
  have h32s : (32#usize).val ≤ outA.to_slice.val.length := by
    rw [Array.val_to_slice, outA.property]; decide
  have h56s : (56#usize).val ≤ outA.to_slice.val.length := by
    rw [Array.val_to_slice, outA.property]; decide
  have htake32_len : (Slice.from (outA.to_slice.val.take (32#usize).val) (by
      rw [List.length_take]; have := outA.to_slice.property; omega)).val.length =
      (32#usize).val := by
    rw [Slice.from_val, List.length_take, Array.val_to_slice, outA.property]; decide
  have hslice24_len : (Slice.from (List.slice (32#usize).val (56#usize).val outA.to_slice.val) (by
      simp only [List.slice, List.length_take, List.length_drop]
      have := outA.to_slice.property; omega)).val.length = (24#usize).val := by
    simp only [Slice.from_val, List.slice, List.length_take, List.length_drop,
      Array.val_to_slice, outA.property]; decide
  unfold act.commit
  rw [act_com_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok]
  unfold core.array.Array.index core.ops.index.IndexSlice
  dsimp only
  rw [h56, act.COMMITMENT_BYTES,
    slice_index_to_eq 32#usize outA.to_slice h32s, bind_ok,
    try_from_slice_ok 32#usize _ htake32_len, bind_ok]
  simp only [core.result.Result.unwrap, bind_ok]
  rw [slice_index_range_eq 32#usize 56#usize outA.to_slice (by decide) h56s, bind_ok,
    try_from_slice_ok 24#usize _ hslice24_len, bind_ok]
  simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq]
  constructor
  · apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp only [Array.make_val, Slice.from_val, Array.val_to_slice, List.length_take,
        outA.property, fixedBytesToArray, List.length_ofFn]; decide
    · intro i hi1 hi2
      simp only [Array.make_val, Slice.from_val, Array.val_to_slice, List.getElem_take,
        outA, fixedBytesToArray, List.getElem_ofFn, kp800ActComSplit, actComOutputPair_com,
        u64ToFixedBytesLE, outB]
  · apply Aeneas.Std.Array.ext
    apply List.ext_getElem
    · simp only [Array.make_val, Slice.from_val, Array.val_to_slice, List.slice,
        List.length_take, List.length_drop, outA.property, fixedBytesToArray, List.length_ofFn]
      decide
    · intro i hi1 hi2
      simp only [Array.make_val, Slice.from_val, Array.val_to_slice, List.slice,
        List.getElem_take, List.getElem_drop, outA, fixedBytesToArray, List.getElem_ofFn,
        kp800ActComSplit, actComOutputPair_nf, u64ToFixedBytesLE, outB]
      rfl

/-- Salted five-argument `vole_mole.act.tag` always succeeds and computes
`kp800ActTag (keccakP800Perm keccakRC)`. -/
theorem act_tag_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (x : Std.U64)
    (salt : Aeneas.Std.Array Std.U8 16#usize) (ctx_cred : Aeneas.Std.Array Std.U8 32#usize)
    (is_init : Bool) :
    act.tag c x salt ctx_cred is_init =
      .ok (fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes c) (arrayToFixedBytes salt)
          { isInit := is_init, delta := x.val, ctxIss := arrayToFixedBytes ctx_cred })) := by
  unfold act.tag
  rw [act_tag_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok, uov.M]
  refine (array_prefix_eq 45#usize _ (by decide)).trans ?_
  rw [arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800ActTag, kp800ActTagOfInput, toActTagInput, u64ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 45#usize) (uovTargetOutputEquiv_fst_eq _)

/-- `vole_mole.ihat.commit r` always succeeds and computes
`kp800IhatComOfInput (keccakP800Perm keccakRC) ⟨arrayToFixedBytes r⟩`. -/
theorem ihat_commit_eq (r : Aeneas.Std.Array Std.U8 24#usize) :
    ihat.commit r =
      .ok (fixedBytesToArray 32#usize
        (kp800IhatComOfInput (keccakP800Perm keccakRC) ⟨arrayToFixedBytes r⟩)) := by
  unfold ihat.commit
  rw [ihat_com_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    ihat_prefix_eq 32#usize _ (by decide), arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800IhatComOfInput]
  exact congrArg (fixedBytesToArray 32#usize) (kp800Com32OutputEquiv_fst_eq _)

/-- Salted `vole_mole.ihat.tag` always succeeds and computes
`kp800IhatTag (keccakP800Perm keccakRC)`. -/
theorem ihat_tag_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (salt : Aeneas.Std.Array Std.U8 16#usize)
    (ctx_iss : Aeneas.Std.Array Std.U8 32#usize) :
    ihat.tag c salt ctx_iss =
      .ok (fixedBytesToArray 45#usize
        (kp800IhatTag (keccakP800Perm keccakRC)
          (arrayToFixedBytes c) (arrayToFixedBytes salt) (arrayToFixedBytes ctx_iss))) := by
  unfold ihat.tag
  rw [ihat_tag_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    ihat_prefix_eq 45#usize _ (by decide), arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800IhatTag, kp800IhatTagOfInput]
  exact congrArg (fixedBytesToArray 45#usize) (uovTargetOutputEquiv_fst_eq _)

/-- `vole_mole.ihat.derive` always succeeds and computes
`kp800IhatDerive (keccakP800Perm keccakRC)`. -/
theorem ihat_derive_eq
    (r : Aeneas.Std.Array Std.U8 24#usize) (ctx_red : Aeneas.Std.Array Std.U8 32#usize)
    (show_index : Std.U16) :
    ihat.derive r ctx_red show_index =
      .ok (fixedBytesToArray 24#usize
        (kp800IhatDerive (keccakP800Perm keccakRC)
          (arrayToFixedBytes r) (arrayToFixedBytes ctx_red) show_index.val)) := by
  unfold ihat.derive
  rw [ihat_derive_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    ihat_prefix_eq 24#usize _ (by decide), arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800IhatDerive, kp800IhatDeriveBytes, u16ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 24#usize) (ihatDeriveOutputEquiv_fst_eq _)

/-! ### 2. Proof-free salted `VOLE-ACT` issuance & spend-refund refinement -/

/-- `vole_mole.act.expand_issue_seed seed` squeezes 24 bytes from SHAKE128 on
`dstHashFrame actDstIssueSeed seed`. -/
theorem act_expand_issue_seed_spec (seed : Aeneas.Std.Array Std.U8 32#usize) :
    let stream := (fixedBytesToArray 4#usize actDstIssueSeed).val ++ seed.val ++ [128#u8]
    act.expand_issue_seed seed =
      .ok (Aeneas.Std.Array.make 24#usize (voleith.hash.shakeBytes 168 stream 0 24)
        (voleith.hash.length_shakeBytes 168 stream 0 24)) ∧
      stream.map u8ToByte = dstHashFrame actDstIssueSeed (arrayToFixedBytes seed).toList := by
  dsimp only
  constructor
  · unfold act.expand_issue_seed
    rw [dst_act_issue_seed_eq, bind_ok, dst_hash_new_spec, bind_ok]
    simp only [lift, dst_hash_update_spec, id_eq, Array.val_to_slice, bind_ok, uncurry_apply_pair,
      dst_hash_xof_spec, voleith.hash.Shake.squeeze, Array.to_slice_mut,
      Array.repeat_val, List.length_replicate, show (24#usize).val = 24 from rfl,
      show (168#usize).val = 168 from rfl, Result.ok.injEq]
    exact from_slice_repeat_eq _ _ _
  · rw [dst_hash_xof_frame, arrayToFixedBytes_fixedBytesToArray, array_val_map_u8ToByte]

/-- `vole_mole.act.issue.issue_request_with_seed` always succeeds and returns `(pc, req)` where
`pc.r` is `act.expand_issue_seed seed`, `pc.c = kp800ActCom ... (credit := 0) pc.r`, and `req`
is the 32-byte commitment `pc.c`. -/
theorem act_issue_request_with_seed_spec
    (ctx_cred seed : Aeneas.Std.Array Std.U8 32#usize) :
    ∃ (pc : act.PendingCredential) (req : alloc.vec.Vec Std.U8),
      act.issue.issue_request_with_seed ctx_cred seed = .ok (pc, req) ∧
      act.expand_issue_seed seed = .ok pc.r ∧
      pc.ctx_cred = ctx_cred ∧
      pc.c = fixedBytesToArray 32#usize
        (kp800ActCom (keccakP800Perm keccakRC)
          { nfSec := (), ctxIss := arrayToFixedBytes ctx_cred, credit := 0 }
          (arrayToFixedBytes pc.r)) ∧
      req.val = pc.c.val ∧
      req.val.length = 32 := by
  let stream := (fixedBytesToArray 4#usize actDstIssueSeed).val ++ seed.val ++ [128#u8]
  let r : Aeneas.Std.Array Std.U8 24#usize :=
    Aeneas.Std.Array.make 24#usize (voleith.hash.shakeBytes 168 stream 0 24)
      (voleith.hash.length_shakeBytes 168 stream 0 24)
  have hexp : act.expand_issue_seed seed = .ok r := (act_expand_issue_seed_spec seed).1
  let c := fixedBytesToArray 32#usize
    (kp800ActCom (keccakP800Perm keccakRC)
      { nfSec := (), ctxIss := arrayToFixedBytes ctx_cred, credit := 0 }
      (arrayToFixedBytes r))
  have hcom := act_commit_eq 0#u64 r
  obtain ⟨v, hv, hvs⟩ := of_spec
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 c.to_slice (fun _ _ => rfl))
  have hv_val : v.val = c.val := by
    change v.slice.val = c.val
    rw [← hvs, Aeneas.Std.Array.val_to_slice]
  have hv' : alloc.slice.Slice.to_vec core.clone.CloneU8
      (fixedBytesToArray 32#usize
        (kp800ActComSplit (keccakP800Perm keccakRC) 0 (arrayToFixedBytes r)).1).to_slice =
      .ok v := hv
  refine ⟨{ r, c, ctx_cred }, v, ?_, hexp, rfl, rfl, hv_val, hv_val ▸ c.property⟩
  unfold act.issue.issue_request_with_seed
  simp only [hexp, bind_ok, hcom, uncurry_apply_pair, lift, kp800ActCom,
    show (0#u64).val = 0 from rfl, c, hv']

/-- Exact characterization of `vole_mole.act.issue.issue_response_with_salt`:
* returns `.ok (.Err .InvalidRequest)` whenever `req.val.length ≠ 32`;
* when `req.val.length = 32`, signs the salted 5-argument `kp800ActTag` (`isInit = true`),
  returning `.SigningFailed` on signer error and `initial_balance_le8 || salt || sig` (143 B)
  on success. -/
theorem act_issue_response_with_salt_spec
    (sk : act.IssueKey) (req : Slice Std.U8) (ctx_cred : Aeneas.Std.Array Std.U8 32#usize)
    (initial_balance : Std.U64) (salt : Aeneas.Std.Array Std.U8 16#usize) :
    (req.val.length ≠ 32 →
      act.issue.issue_response_with_salt sk req ctx_cred initial_balance salt =
        .ok (.Err .InvalidRequest)) ∧
    (∀ hlen : req.val.length = 32,
      let c : Aeneas.Std.Array Std.U8 32#usize := Aeneas.Std.Array.make 32#usize req.val hlen
      let tgt : Aeneas.Std.Array Std.U8 45#usize := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes c) (arrayToFixedBytes salt)
          { isInit := true, delta := initial_balance.val, ctxIss := arrayToFixedBytes ctx_cred })
      (∀ e, sk.sk.signFn sk.pk tgt = .Err e →
        act.issue.issue_response_with_salt sk req ctx_cred initial_balance salt =
          .ok (.Err .SigningFailed)) ∧
      (∀ sig, sk.sk.signFn sk.pk tgt = .Ok sig →
        ∃ resp : Aeneas.Std.Array Std.U8 143#usize,
          act.issue.issue_response_with_salt sk req ctx_cred initial_balance salt = .ok (.Ok resp) ∧
          resp.val = (core.num.U64.to_le_bytes initial_balance).val ++ salt.val ++ sig.val)) := by
  constructor
  · intro hne
    have hne' : ¬ req.length = (32#usize).val := hne
    unfold act.issue.issue_response_with_salt
    simp only [core.array.TryFromArrayCopySlice.try_from, hne', ↓reduceDIte, bind_ok]
  · intro hlen
    dsimp only
    have hlen' : req.length = (32#usize).val := hlen
    have hc_eq : Aeneas.Std.Array.from req.val hlen' =
        Aeneas.Std.Array.make 32#usize req.val hlen := by
      apply Aeneas.Std.Array.ext
      simp only [Aeneas.Std.Array.from_val, Aeneas.Std.Array.make_val]
    constructor
    · intro e herr
      unfold act.issue.issue_response_with_salt
      simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq]
      rw [act_tag_eq, bind_ok]
      unfold act.IssueKey.derive_preimage uov.SecretKey.derive_preimage
      open act.issue.issue_response_with_salt.closure.Insts in
      simp only [bind_ok, bind_tc_ok, herr, core.result.Result.map_err_err,
        CoreOpsFunctionFnOnceTupleErrorError,
        CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro sig hok
      obtain ⟨resp, hpack, hval⟩ :=
        act_pack_response_val (core.num.U64.to_le_bytes initial_balance) salt sig
      refine ⟨resp, ?_, hval⟩
      unfold act.issue.issue_response_with_salt
      simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq]
      rw [act_tag_eq, bind_ok]
      unfold act.IssueKey.derive_preimage uov.SecretKey.derive_preimage
      simp only [bind_ok, hok, core.result.Result.map_err_ok,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
      exact hpack

/-- Exact characterization of `vole_mole.act.issue.PendingCredential.finalize_issue`. -/
theorem act_finalize_issue_spec
    (pc : act.PendingCredential) (vk : act.VerifyKey) (resp : Slice Std.U8) :
    (resp.val.length ≠ 143 →
      act.issue.PendingCredential.finalize_issue pc vk resp =
        .ok (.Err .InvalidResponse)) ∧
    (∀ hlen : resp.val.length = 143,
      let initial_balance := core.num.U64.from_le_bytes
        (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
          (by rw [List.length_take, hlen]; rfl))
      let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
        (by rw [List.length_take, List.length_drop, hlen]; rfl)
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c) (arrayToFixedBytes salt)
          { isInit := true, delta := initial_balance.val,
            ctxIss := arrayToFixedBytes pc.ctx_cred })
      (vk.evalFn sig = tgt →
        act.issue.PendingCredential.finalize_issue pc vk resp =
          .ok (.Ok { t := 0#u64, r := pc.r, x := initial_balance,
                     is_init := true, salt := salt, s := sig })) ∧
      (vk.evalFn sig ≠ tgt →
        act.issue.PendingCredential.finalize_issue pc vk resp =
          .ok (.Err .InvalidResponse))) := by
  constructor
  · intro hne
    unfold act.issue.PendingCredential.finalize_issue
    rw [act_issue_response_bytes_eq, bind_ok]
    have hbne : (Slice.len resp != 143#usize) = true := by
      rw [bne_iff_ne]
      intro heq
      have hv := congrArg UScalar.val heq
      simp only [Slice.len_val, Slice.length] at hv
      exact hne hv
    simp only [hbne, ↓reduceIte]
  · intro hlen
    dsimp only
    have hbeq : (Slice.len resp != 143#usize) = false := by
      have heq : Slice.len resp = 143#usize := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length, hlen]; rfl
      simp only [heq, bne_self_eq_false]
    have h24 : act.BALANCE_BYTES + act.SALT_BYTES = Result.ok 24#usize := by
      rw [act.BALANCE_BYTES, act.SALT_BYTES]; exact usize_add_eq 8#usize 16#usize 24#usize rfl
    have h8 : (8#usize).val ≤ resp.val.length := by rw [hlen]; decide
    have h24le : (24#usize).val ≤ resp.val.length := by rw [hlen]; decide
    have h16le : (16#usize).val ≤ (Slice.from (resp.val.drop (8#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length := by
      rw [Slice.from_val, List.length_drop, hlen]; decide
    have hlen8 : (Slice.from (resp.val.take (8#usize).val) (by
        rw [List.length_take]; have := resp.property; omega)).val.length = (8#usize).val := by
      rw [Slice.from_val, List.length_take, hlen]; rfl
    have hlen16 : (Slice.from ((resp.val.drop (8#usize).val).take (16#usize).val) (by
        rw [List.length_take, List.length_drop]; have := resp.property; omega)).val.length =
        (16#usize).val := by
      rw [Slice.from_val, List.length_take, List.length_drop, hlen]; rfl
    have hlen119 : (Slice.from (resp.val.drop (24#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length = (119#usize).val := by
      rw [Slice.from_val, List.length_drop, hlen]; rfl
    have hreduce :
        act.issue.PendingCredential.finalize_issue pc vk resp =
          let initial_balance := core.num.U64.from_le_bytes
            (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
              (by rw [List.length_take, hlen]; rfl))
          let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
            (by rw [List.length_take, List.length_drop, hlen]; rfl)
          let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
            (by rw [List.length_drop, hlen]; rfl)
          let tgt := fixedBytesToArray 45#usize
            (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c)
              (arrayToFixedBytes salt)
              { isInit := true, delta := initial_balance.val,
                ctxIss := arrayToFixedBytes pc.ctx_cred })
          if decide (vk.evalFn sig ≠ tgt) then
            .ok (.Err .InvalidResponse)
          else
            .ok (.Ok { t := 0#u64, r := pc.r, x := initial_balance,
                       is_init := true, salt := salt, s := sig }) := by
      unfold act.issue.PendingCredential.finalize_issue
      rw [act_issue_response_bytes_eq, bind_ok, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h24, act.BALANCE_BYTES, act.SALT_BYTES,
        slice_index_to_eq 8#usize resp h8, bind_ok,
        try_from_slice_ok 8#usize _ hlen8, bind_ok]
      simp only [core.result.Result.unwrap, lift, bind_ok, Slice.from_val]
      rw [slice_index_from_eq 8#usize resp h8, bind_ok,
        slice_index_to_eq 16#usize _ h16le, bind_ok]
      simp only [Slice.from_val]
      rw [try_from_slice_ok 16#usize _ hlen16, bind_ok]
      simp only [bind_ok, Slice.from_val]
      rw [slice_index_from_eq 24#usize resp h24le, bind_ok,
        try_from_slice_ok 119#usize _ hlen119, bind_ok]
      simp only [bind_ok, Slice.from_val, act.VerifyKey.uov, uov.PublicKey.eval]
      rw [act_tag_eq, bind_ok, partialEqArray_u8_ne_eq, bind_ok]
      rfl
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · rw [hreduce]; dsimp only
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [hreduce]; dsimp only
      simp only [decide_eq_true hne, ↓reduceIte]

/-- If-and-only-if acceptance form of `act_finalize_issue_spec`. -/
theorem act_finalize_issue_ok_iff
    (pc : act.PendingCredential) (vk : act.VerifyKey)
    (resp : Slice Std.U8) (cred : act.Credential) :
    act.issue.PendingCredential.finalize_issue pc vk resp = .ok (.Ok cred) ↔
      ∃ hlen : resp.val.length = 143,
        let initial_balance := core.num.U64.from_le_bytes
          (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
            (by rw [List.length_take, hlen]; rfl))
        let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
          (by rw [List.length_take, List.length_drop, hlen]; rfl)
        let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
          (by rw [List.length_drop, hlen]; rfl)
        vk.evalFn sig = fixedBytesToArray 45#usize
          (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c) (arrayToFixedBytes salt)
            { isInit := true, delta := initial_balance.val,
              ctxIss := arrayToFixedBytes pc.ctx_cred }) ∧
        cred = { t := 0#u64, r := pc.r, x := initial_balance,
                 is_init := true, salt := salt, s := sig } := by
  obtain ⟨hbad, hgood⟩ := act_finalize_issue_spec pc vk resp
  constructor
  · intro hok
    by_cases hlen : resp.val.length = 143
    · obtain ⟨hacc, hrej⟩ := hgood hlen
      refine ⟨hlen, ?_⟩
      let bal := core.num.U64.from_le_bytes
        (Aeneas.Std.Array.make 8#usize (resp.val.take 8) (by rw [List.length_take, hlen]; rfl))
      let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
        (by rw [List.length_take, List.length_drop, hlen]; rfl)
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c) (arrayToFixedBytes salt)
          { isInit := true, delta := bal.val, ctxIss := arrayToFixedBytes pc.ctx_cred })
      by_cases hev : vk.evalFn sig = tgt
      · rw [hacc hev] at hok
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
        exact ⟨hev, hok.symm⟩
      · rw [hrej hev, Result.ok.injEq] at hok; cases hok
    · rw [hbad hlen, Result.ok.injEq] at hok; cases hok
  · rintro ⟨hlen, hev, rfl⟩
    exact (hgood hlen).1 hev

/-- Honest salted proof-free `VOLE-ACT` issuance round-trip (`issue_request_with_seed` →
`issue_response_with_salt` → `finalize_issue`). -/
theorem act_issue_roundtrip
    (sk : act.IssueKey) (vk : act.VerifyKey)
    (ctx_cred seed : Aeneas.Std.Array Std.U8 32#usize)
    (initial_balance : Std.U64) (salt : Aeneas.Std.Array Std.U8 16#usize) :
    ∃ (pc : act.PendingCredential) (req : alloc.vec.Vec Std.U8),
      act.issue.issue_request_with_seed ctx_cred seed = .ok (pc, req) ∧
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c) (arrayToFixedBytes salt)
          { isInit := true, delta := initial_balance.val,
            ctxIss := arrayToFixedBytes ctx_cred })
      ∀ (sig : Aeneas.Std.Array Std.U8 119#usize),
        sk.sk.signFn sk.pk tgt = .Ok sig →
        vk.evalFn sig = tgt →
        ∃ (resp : Aeneas.Std.Array Std.U8 143#usize) (cred : act.Credential),
          act.issue.issue_response_with_salt sk (alloc.vec.Vec.deref req) ctx_cred
            initial_balance salt = .ok (.Ok resp) ∧
          act.issue.PendingCredential.finalize_issue pc vk resp.to_slice = .ok (.Ok cred) ∧
          cred.t = 0#u64 ∧ cred.r = pc.r ∧ cred.x = initial_balance ∧
          cred.is_init = true ∧ cred.salt = salt ∧ cred.s = sig ∧
          pc.c = fixedBytesToArray 32#usize
            (kp800ActCom (keccakP800Perm keccakRC)
              { nfSec := (), ctxIss := arrayToFixedBytes ctx_cred, credit := 0 }
              (arrayToFixedBytes cred.r)) ∧
          vk.evalFn cred.s = tgt := by
  obtain ⟨pc, req, hreq, _, hctx, hc, hreq_val, hreq_len⟩ :=
    act_issue_request_with_seed_spec ctx_cred seed
  refine ⟨pc, req, hreq, fun sig hsign heval => ?_⟩
  have hderef_len : (alloc.vec.Vec.deref req).val.length = 32 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hreq_len]
  have hc_make :
      Aeneas.Std.Array.make 32#usize (alloc.vec.Vec.deref req).val hderef_len = pc.c := by
    apply Aeneas.Std.Array.ext
    simp only [Aeneas.Std.Array.make_val, alloc.vec.Vec.deref, Slice.from_val, hreq_val]
  have hresp_br :=
    (act_issue_response_with_salt_spec sk (alloc.vec.Vec.deref req) ctx_cred
      initial_balance salt).2 hderef_len
  dsimp only at hresp_br
  rw [hc_make] at hresp_br
  obtain ⟨resp, hresp_ok, hresp_val⟩ := hresp_br.2 sig hsign
  have hresp_len : resp.to_slice.val.length = 143 := by
    rw [Array.val_to_slice]; exact resp.property
  have htb_l : (core.num.U64.to_le_bytes initial_balance).val.length = 8 :=
    (core.num.U64.to_le_bytes initial_balance).property
  have hsalt_l : salt.val.length = 16 := salt.property
  have htb_eq :
      Aeneas.Std.Array.make 8#usize (resp.to_slice.val.take 8)
        (by rw [List.length_take, hresp_len]; rfl) =
      core.num.U64.to_le_bytes initial_balance := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.append_assoc,
      List.take_left' htb_l]
  have hsalt_eq :
      Aeneas.Std.Array.make 16#usize ((resp.to_slice.val.drop 8).take 16)
        (by rw [List.length_take, List.length_drop, hresp_len]; rfl) = salt := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.append_assoc,
      List.drop_left' htb_l, List.take_left' hsalt_l]
  have hsig_eq :
      Aeneas.Std.Array.make 119#usize (resp.to_slice.val.drop 24)
        (by rw [List.length_drop, hresp_len]; rfl) = sig := by
    apply Aeneas.Std.Array.ext
    have hpre_l : ((core.num.U64.to_le_bytes initial_balance).val ++ salt.val).length = 24 := by
      rw [List.length_append, htb_l, hsalt_l]
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.drop_left' hpre_l]
  have hfin_br := (act_finalize_issue_spec pc vk resp.to_slice).2 hresp_len
  dsimp only at hfin_br
  rw [htb_eq, u64_from_le_bytes_to_le_bytes, hsalt_eq, hsig_eq, hctx] at hfin_br
  exact ⟨resp, { t := 0#u64, r := pc.r, x := initial_balance, is_init := true,
                 salt := salt, s := sig },
    hresp_ok, hfin_br.1 heval, rfl, rfl, rfl, rfl, rfl, rfl, hc, heval⟩

/-- Exact characterization of `vole_mole.act.spend.PendingRefund.issue_refund_with_salt`:
checks `sk.pk.digestBytes = pr.vk_digest` (rejecting with `.WrongModerator` otherwise), then
signs the salted 5-argument `kp800ActTag` with `isInit = false` and packs
`refund_le8 || salt || sig` (143 B). -/
theorem act_issue_refund_with_salt_spec
    (pr : act.PendingRefund) (sk : act.IssueKey)
    (refund : Std.U64) (salt : Aeneas.Std.Array Std.U8 16#usize) :
    (sk.pk.digestBytes ≠ pr.vk_digest →
      act.spend.PendingRefund.issue_refund_with_salt pr sk refund salt =
        .ok (.Err .WrongModerator)) ∧
    (sk.pk.digestBytes = pr.vk_digest →
      let tgt : Aeneas.Std.Array Std.U8 45#usize := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pr.c_next)
          (arrayToFixedBytes salt)
          { isInit := false, delta := refund.val, ctxIss := arrayToFixedBytes pr.ctx_cred })
      (∀ e, sk.sk.signFn sk.pk tgt = .Err e →
        act.spend.PendingRefund.issue_refund_with_salt pr sk refund salt =
          .ok (.Err .SigningFailed)) ∧
      (∀ sig, sk.sk.signFn sk.pk tgt = .Ok sig →
        ∃ resp : Aeneas.Std.Array Std.U8 143#usize,
          act.spend.PendingRefund.issue_refund_with_salt pr sk refund salt = .ok (.Ok resp) ∧
          resp.val = (core.num.U64.to_le_bytes refund).val ++ salt.val ++ sig.val)) := by
  constructor
  · intro hne
    unfold act.spend.PendingRefund.issue_refund_with_salt
    simp only [act.IssueKey.verify_key, act.VerifyKey.uov, uov.PublicKey.digest, bind_ok]
    rw [partialEqArray_u8_ne_eq, bind_ok, decide_eq_true hne]
    simp only [↓reduceIte]
  · intro heq
    dsimp only
    constructor
    · intro e herr
      unfold act.spend.PendingRefund.issue_refund_with_salt
      simp only [act.IssueKey.verify_key, act.VerifyKey.uov, uov.PublicKey.digest, bind_ok]
      rw [partialEqArray_u8_ne_eq, bind_ok]
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [act_tag_eq, bind_ok]
      unfold act.IssueKey.derive_preimage uov.SecretKey.derive_preimage
      open act.spend.PendingRefund.issue_refund_with_salt.closure.Insts in
      simp only [bind_ok, bind_tc_ok, herr, core.result.Result.map_err_err,
        CoreOpsFunctionFnOnceTupleErrorError,
        CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro sig hok
      obtain ⟨resp, hpack, hval⟩ :=
        act_pack_response_val (core.num.U64.to_le_bytes refund) salt sig
      refine ⟨resp, ?_, hval⟩
      unfold act.spend.PendingRefund.issue_refund_with_salt
      simp only [act.IssueKey.verify_key, act.VerifyKey.uov, uov.PublicKey.digest, bind_ok]
      rw [partialEqArray_u8_ne_eq, bind_ok]
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [act_tag_eq, bind_ok]
      unfold act.IssueKey.derive_preimage uov.SecretKey.derive_preimage
      simp only [bind_ok, hok, core.result.Result.map_err_ok,
        core.result.Result.Insts.CoreOpsTry.branch, lift]
      exact hpack

/-- Exact characterization of `vole_mole.act.spend.PendingSpend.finalize_spend`. -/
theorem act_finalize_spend_spec
    (ps : act.PendingSpend) (vk : act.VerifyKey) (resp : Slice Std.U8) :
    (resp.val.length ≠ 143 →
      act.spend.PendingSpend.finalize_spend ps vk resp = .ok (.Err .InvalidResponse)) ∧
    (∀ hlen : resp.val.length = 143,
      let x := core.num.U64.from_le_bytes
        (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
          (by rw [List.length_take, hlen]; rfl))
      let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
        (by rw [List.length_take, List.length_drop, hlen]; rfl)
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes ps.c) (arrayToFixedBytes salt)
          { isInit := false, delta := x.val, ctxIss := arrayToFixedBytes ps.ctx_cred })
      (vk.evalFn sig = tgt →
        act.spend.PendingSpend.finalize_spend ps vk resp =
          .ok (.Ok { t := ps.t, r := ps.r, x := x, is_init := false, salt := salt, s := sig })) ∧
      (vk.evalFn sig ≠ tgt →
        act.spend.PendingSpend.finalize_spend ps vk resp = .ok (.Err .InvalidResponse))) := by
  constructor
  · intro hne
    unfold act.spend.PendingSpend.finalize_spend
    rw [act_spend_response_bytes_eq, bind_ok]
    have hbne : (Slice.len resp != 143#usize) = true := by
      rw [bne_iff_ne]
      intro heq
      have hv := congrArg UScalar.val heq
      simp only [Slice.len_val, Slice.length] at hv
      exact hne hv
    simp only [hbne, ↓reduceIte]
  · intro hlen
    dsimp only
    have hbeq : (Slice.len resp != 143#usize) = false := by
      have heq : Slice.len resp = 143#usize := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length, hlen]; rfl
      simp only [heq, bne_self_eq_false]
    have h24 : act.BALANCE_BYTES + act.SALT_BYTES = Result.ok 24#usize := by
      rw [act.BALANCE_BYTES, act.SALT_BYTES]; exact usize_add_eq 8#usize 16#usize 24#usize rfl
    have h8 : (8#usize).val ≤ resp.val.length := by rw [hlen]; decide
    have h24le : (24#usize).val ≤ resp.val.length := by rw [hlen]; decide
    have h16le : (16#usize).val ≤ (Slice.from (resp.val.drop (8#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length := by
      rw [Slice.from_val, List.length_drop, hlen]; decide
    have hlen8 : (Slice.from (resp.val.take (8#usize).val) (by
        rw [List.length_take]; have := resp.property; omega)).val.length = (8#usize).val := by
      rw [Slice.from_val, List.length_take, hlen]; rfl
    have hlen16 : (Slice.from ((resp.val.drop (8#usize).val).take (16#usize).val) (by
        rw [List.length_take, List.length_drop]; have := resp.property; omega)).val.length =
        (16#usize).val := by
      rw [Slice.from_val, List.length_take, List.length_drop, hlen]; rfl
    have hlen119 : (Slice.from (resp.val.drop (24#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length = (119#usize).val := by
      rw [Slice.from_val, List.length_drop, hlen]; rfl
    have hreduce :
        act.spend.PendingSpend.finalize_spend ps vk resp =
          let x := core.num.U64.from_le_bytes
            (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
              (by rw [List.length_take, hlen]; rfl))
          let salt := Aeneas.Std.Array.make 16#usize ((resp.val.drop 8).take 16)
            (by rw [List.length_take, List.length_drop, hlen]; rfl)
          let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 24)
            (by rw [List.length_drop, hlen]; rfl)
          let tgt := fixedBytesToArray 45#usize
            (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes ps.c)
              (arrayToFixedBytes salt)
              { isInit := false, delta := x.val, ctxIss := arrayToFixedBytes ps.ctx_cred })
          if decide (vk.evalFn sig ≠ tgt) then
            .ok (.Err .InvalidResponse)
          else
            .ok (.Ok { t := ps.t, r := ps.r, x := x, is_init := false,
                       salt := salt, s := sig }) := by
      unfold act.spend.PendingSpend.finalize_spend
      rw [act_spend_response_bytes_eq, bind_ok, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h24, act.BALANCE_BYTES, act.SALT_BYTES,
        slice_index_to_eq 8#usize resp h8, bind_ok,
        try_from_slice_ok 8#usize _ hlen8, bind_ok]
      simp only [core.result.Result.unwrap, lift, bind_ok, Slice.from_val]
      rw [slice_index_from_eq 8#usize resp h8, bind_ok,
        slice_index_to_eq 16#usize _ h16le, bind_ok]
      simp only [Slice.from_val]
      rw [try_from_slice_ok 16#usize _ hlen16, bind_ok]
      simp only [bind_ok, Slice.from_val]
      rw [slice_index_from_eq 24#usize resp h24le, bind_ok,
        try_from_slice_ok 119#usize _ hlen119, bind_ok]
      simp only [bind_ok, Slice.from_val, act.VerifyKey.uov, uov.PublicKey.eval]
      rw [act_tag_eq, bind_ok, partialEqArray_u8_ne_eq, bind_ok]
      rfl
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · rw [hreduce]; dsimp only
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [hreduce]; dsimp only
      simp only [decide_eq_true hne, ↓reduceIte]

/-- Honest `VOLE-ACT` spend-refund round-trip (`issue_refund_with_salt` → `finalize_spend`). -/
theorem act_spend_refund_roundtrip
    (pr : act.PendingRefund) (ps : act.PendingSpend) (sk : act.IssueKey) (vk : act.VerifyKey)
    (hc : ps.c = pr.c_next) (hctx : ps.ctx_cred = pr.ctx_cred)
    (hdig : sk.pk.digestBytes = pr.vk_digest)
    (refund : Std.U64) (salt : Aeneas.Std.Array Std.U8 16#usize)
    (sig : Aeneas.Std.Array Std.U8 119#usize) :
    let tgt := fixedBytesToArray 45#usize
      (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pr.c_next) (arrayToFixedBytes salt)
        { isInit := false, delta := refund.val, ctxIss := arrayToFixedBytes pr.ctx_cred })
    sk.sk.signFn sk.pk tgt = .Ok sig →
    vk.evalFn sig = tgt →
    ∃ (resp : Aeneas.Std.Array Std.U8 143#usize) (cred : act.Credential),
      act.spend.PendingRefund.issue_refund_with_salt pr sk refund salt = .ok (.Ok resp) ∧
      act.spend.PendingSpend.finalize_spend ps vk resp.to_slice = .ok (.Ok cred) ∧
      cred = { t := ps.t, r := ps.r, x := refund, is_init := false, salt := salt, s := sig } := by
  intro tgt hsign heval
  obtain ⟨resp, hresp_ok, hresp_val⟩ :=
    ((act_issue_refund_with_salt_spec pr sk refund salt).2 hdig).2 sig hsign
  have hresp_len : resp.to_slice.val.length = 143 := by
    rw [Array.val_to_slice]; exact resp.property
  have htb_l : (core.num.U64.to_le_bytes refund).val.length = 8 :=
    (core.num.U64.to_le_bytes refund).property
  have hsalt_l : salt.val.length = 16 := salt.property
  have htb_eq :
      Aeneas.Std.Array.make 8#usize (resp.to_slice.val.take 8)
        (by rw [List.length_take, hresp_len]; rfl) =
      core.num.U64.to_le_bytes refund := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.append_assoc,
      List.take_left' htb_l]
  have hsalt_eq :
      Aeneas.Std.Array.make 16#usize ((resp.to_slice.val.drop 8).take 16)
        (by rw [List.length_take, List.length_drop, hresp_len]; rfl) = salt := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.append_assoc,
      List.drop_left' htb_l, List.take_left' hsalt_l]
  have hsig_eq :
      Aeneas.Std.Array.make 119#usize (resp.to_slice.val.drop 24)
        (by rw [List.length_drop, hresp_len]; rfl) = sig := by
    apply Aeneas.Std.Array.ext
    have hpre_l : ((core.num.U64.to_le_bytes refund).val ++ salt.val).length = 24 := by
      rw [List.length_append, htb_l, hsalt_l]
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.drop_left' hpre_l]
  have hfin_br := (act_finalize_spend_spec ps vk resp.to_slice).2 hresp_len
  dsimp only at hfin_br
  rw [htb_eq, u64_from_le_bytes_to_le_bytes, hsalt_eq, hsig_eq, hc, hctx] at hfin_br
  exact ⟨resp, { t := ps.t, r := ps.r, x := refund, is_init := false, salt := salt, s := sig },
    hresp_ok, hfin_br.1 heval, rfl⟩

/-! ### 3. Proof-free salted `VOLE-IHAT` issuance refinement -/

/-- `vole_mole.ihat.xof domain seed` initializes a SHAKE128 sponge absorbing
`dstHashFrame domain seed`. -/
theorem ihat_xof_spec
    (domain : Aeneas.Std.Array Std.U8 4#usize) (seed : Aeneas.Std.Array Std.U8 32#usize) :
    ihat.xof domain seed = .ok ⟨domain.val ++ seed.val ++ [128#u8], 0⟩ ∧
      (domain.val ++ seed.val ++ [128#u8]).map u8ToByte =
        dstHashFrame (arrayToFixedBytes domain) (arrayToFixedBytes seed).toList := by
  constructor
  · simp only [ihat.xof, dst_hash_new_spec, lift, dst_hash_update_spec, id_eq, Array.val_to_slice,
      dst_hash_xof_spec, bind_ok, uncurry_apply_pair]
  · rw [dst_hash_xof_frame, array_val_map_u8ToByte]

/-- `vole_mole.ihat.issue.issue_request_with_seed` always succeeds and returns `(pe, req)` where
`pe.r` is squeezed from `ihat.xof ihatDstIssueSeed seed`, `pe.c = kp800IhatComOfInput ... pe.r`,
and `req` is the proof-free 32-byte commitment `pe.c`. -/
theorem ihat_issue_request_with_seed_spec
    (ctx_iss seed : Aeneas.Std.Array Std.U8 32#usize) :
    let stream := (fixedBytesToArray 4#usize ihatDstIssueSeed).val ++ seed.val ++ [128#u8]
    ∃ (pe : ihat.PendingEndorsement) (req : alloc.vec.Vec Std.U8),
      ihat.issue.issue_request_with_seed ctx_iss seed = .ok (pe, req) ∧
      pe.r = Aeneas.Std.Array.make 24#usize (voleith.hash.shakeBytes 168 stream 0 24)
        (voleith.hash.length_shakeBytes 168 stream 0 24) ∧
      pe.ctx_iss = ctx_iss ∧
      pe.c = fixedBytesToArray 32#usize
        (kp800IhatComOfInput (keccakP800Perm keccakRC) ⟨arrayToFixedBytes pe.r⟩) ∧
      req.val = pe.c.val ∧
      req.val.length = 32 := by
  dsimp only
  let stream := (fixedBytesToArray 4#usize ihatDstIssueSeed).val ++ seed.val ++ [128#u8]
  let r : Aeneas.Std.Array Std.U8 24#usize :=
    Aeneas.Std.Array.make 24#usize (voleith.hash.shakeBytes 168 stream 0 24)
      (voleith.hash.length_shakeBytes 168 stream 0 24)
  let c := fixedBytesToArray 32#usize
    (kp800IhatComOfInput (keccakP800Perm keccakRC) ⟨arrayToFixedBytes r⟩)
  have hcom : ihat.commit r = .ok c := ihat_commit_eq r
  obtain ⟨v, hv, hvs⟩ := of_spec
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 c.to_slice (fun _ _ => rfl))
  have hv_val : v.val = c.val := by
    change v.slice.val = c.val
    rw [← hvs, Array.val_to_slice]
  refine ⟨{ r := r, c := c, ctx_iss := ctx_iss }, v, ?_, rfl, rfl, rfl, hv_val,
    hv_val ▸ c.property⟩
  unfold ihat.issue.issue_request_with_seed
  rw [dst_ihat_issue_seed_eq, bind_ok, (ihat_xof_spec _ seed).1, bind_ok]
  simp only [lift, Array.to_slice_mut, voleith.hash.Shake.squeeze, Array.val_to_slice,
    Array.repeat_val, List.length_replicate, show (24#usize).val = 24 from rfl,
    show (168#usize).val = 168 from rfl, bind_ok, uncurry_apply_pair]
  rw [from_slice_repeat_eq (N := 24#usize) _ (voleith.hash.length_shakeBytes 168 stream 0 24),
    hcom, bind_ok, hv, bind_ok]

/-- Exact characterization of `vole_mole.ihat.issue.issue_response_with_salt`:
* returns `.ok (.Err .InvalidRequest)` whenever `req.val.length ≠ 32`;
* when `req.val.length = 32`, signs `kp800IhatTag (keccakP800Perm keccakRC) c salt ctx_iss`,
  returning `.SigningFailed` on signer error and `salt || sig` (135 B) on success. -/
theorem ihat_issue_response_with_salt_spec
    (sk : ihat.IssueKey) (req : Slice Std.U8)
    (ctx_iss : Aeneas.Std.Array Std.U8 32#usize) (salt : Aeneas.Std.Array Std.U8 16#usize) :
    (req.val.length ≠ 32 →
      ihat.issue.issue_response_with_salt sk req ctx_iss salt =
        .ok (.Err .InvalidRequest)) ∧
    (∀ hlen : req.val.length = 32,
      let c : Aeneas.Std.Array Std.U8 32#usize := Aeneas.Std.Array.make 32#usize req.val hlen
      let tgt : Aeneas.Std.Array Std.U8 45#usize := fixedBytesToArray 45#usize
        (kp800IhatTag (keccakP800Perm keccakRC)
          (arrayToFixedBytes c) (arrayToFixedBytes salt) (arrayToFixedBytes ctx_iss))
      (∀ e, sk.sk.signFn sk.pk tgt = .Err e →
        ihat.issue.issue_response_with_salt sk req ctx_iss salt =
          .ok (.Err .SigningFailed)) ∧
      (∀ sig, sk.sk.signFn sk.pk tgt = .Ok sig →
        ∃ resp : Aeneas.Std.Array Std.U8 135#usize,
          ihat.issue.issue_response_with_salt sk req ctx_iss salt = .ok (.Ok resp) ∧
          resp.val = salt.val ++ sig.val)) := by
  constructor
  · intro hne
    have hne' : ¬ req.length = (32#usize).val := hne
    unfold ihat.issue.issue_response_with_salt
    simp only [core.array.TryFromArrayCopySlice.try_from, hne', ↓reduceDIte, bind_ok]
  · intro hlen
    dsimp only
    have hlen' : req.length = (32#usize).val := hlen
    have hc_eq : Aeneas.Std.Array.from req.val hlen' =
        Aeneas.Std.Array.make 32#usize req.val hlen := by
      apply Aeneas.Std.Array.ext
      simp only [Array.from_val, Array.make_val]
    let r0 := Array.repeat 135#usize 0#u8
    obtain ⟨_, back0, h0, hc0, hv0⟩ := array_copy_to_eq r0 salt (by decide)
    let r1 := back0 salt.to_slice
    constructor
    · intro e herr
      unfold ihat.issue.issue_response_with_salt
      simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq,
        ihat.SALT_BYTES, h0, lift, hc0, uncurry_apply_pair, r0]
      rw [ihat_tag_eq, bind_ok]
      unfold ihat.IssueKey.derive_preimage uov.SecretKey.derive_preimage
      open ihat.issue.issue_response_with_salt.closure.Insts in
      simp only [bind_ok, bind_tc_ok, herr, core.result.Result.map_err_err,
        CoreOpsFunctionFnOnceTupleErrorError,
        CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro sig hok
      obtain ⟨_, back1, h1, hc1, hv1⟩ := array_copy_from_eq r1 sig (off := 16#usize) (by decide)
      refine ⟨back1 sig.to_slice, ?_, ?_⟩
      · unfold ihat.issue.issue_response_with_salt
        simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq,
          ihat.SALT_BYTES, h0, lift, hc0, uncurry_apply_pair, r0]
        rw [ihat_tag_eq, bind_ok]
        unfold ihat.IssueKey.derive_preimage uov.SecretKey.derive_preimage
        simp only [bind_ok, hok, core.result.Result.map_err_ok,
          core.result.Result.Insts.CoreOpsTry.branch, h1, uncurry_apply_pair, hc1, r1]
      · have hsalt_l : salt.val.length = 16 := salt.property
        have hr1 : r1.val = salt.val ++ List.replicate 119 0#u8 := by
          rw [hv0]; simp only [r0, Array.repeat_val, show (135#usize).val = 135 from rfl,
            show (16#usize).val = 16 from rfl, List.drop_replicate]
        rw [hv1, hr1]
        simp only [show (16#usize).val = 16 from rfl, List.take_left' hsalt_l]

/-- Exact characterization of `vole_mole.ihat.issue.PendingEndorsement.finalize_issue`. -/
theorem ihat_finalize_issue_spec
    (pe : ihat.PendingEndorsement) (vk : ihat.VerifyKey) (resp : Slice Std.U8) :
    (resp.val.length ≠ 135 →
      ihat.issue.PendingEndorsement.finalize_issue pe vk resp = .ok (.Err .InvalidResponse)) ∧
    (∀ hlen : resp.val.length = 135,
      let salt := Aeneas.Std.Array.make 16#usize (resp.val.take 16)
        (by rw [List.length_take, hlen]; rfl)
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 16)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800IhatTag (keccakP800Perm keccakRC)
          (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes pe.ctx_iss))
      (vk.evalFn sig = tgt →
        ihat.issue.PendingEndorsement.finalize_issue pe vk resp =
          .ok (.Ok { r := pe.r, salt := salt, s := sig })) ∧
      (vk.evalFn sig ≠ tgt →
        ihat.issue.PendingEndorsement.finalize_issue pe vk resp =
          .ok (.Err .InvalidResponse))) := by
  constructor
  · intro hne
    unfold ihat.issue.PendingEndorsement.finalize_issue
    rw [ihat_issue_response_bytes_eq, bind_ok]
    have hbne : (Slice.len resp != 135#usize) = true := by
      rw [bne_iff_ne]
      intro heq
      have hv := congrArg UScalar.val heq
      simp only [Slice.len_val, Slice.length] at hv
      exact hne hv
    simp only [hbne, ↓reduceIte]
  · intro hlen
    dsimp only
    have hbeq : (Slice.len resp != 135#usize) = false := by
      have heq : Slice.len resp = 135#usize := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length, hlen]; rfl
      simp only [heq, bne_self_eq_false]
    have h16 : (16#usize).val ≤ resp.val.length := by rw [hlen]; decide
    have hlen16 : (Slice.from (resp.val.take (16#usize).val) (by
        rw [List.length_take]; have := resp.property; omega)).val.length = (16#usize).val := by
      rw [Slice.from_val, List.length_take, hlen]; rfl
    have hlen119 : (Slice.from (resp.val.drop (16#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length = (119#usize).val := by
      rw [Slice.from_val, List.length_drop, hlen]; rfl
    have hreduce :
        ihat.issue.PendingEndorsement.finalize_issue pe vk resp =
          let salt := Aeneas.Std.Array.make 16#usize (resp.val.take 16)
            (by rw [List.length_take, hlen]; rfl)
          let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 16)
            (by rw [List.length_drop, hlen]; rfl)
          let tgt := fixedBytesToArray 45#usize
            (kp800IhatTag (keccakP800Perm keccakRC)
              (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes pe.ctx_iss))
          if decide (vk.evalFn sig ≠ tgt) then
            .ok (.Err .InvalidResponse)
          else
            .ok (.Ok { r := pe.r, salt := salt, s := sig }) := by
      unfold ihat.issue.PendingEndorsement.finalize_issue
      rw [ihat_issue_response_bytes_eq, bind_ok, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, ihat.SALT_BYTES]
      rw [slice_index_to_eq 16#usize resp h16, bind_ok,
        try_from_slice_ok 16#usize _ hlen16, bind_ok]
      simp only [core.result.Result.unwrap, bind_ok, Slice.from_val]
      rw [slice_index_from_eq 16#usize resp h16, bind_ok,
        try_from_slice_ok 119#usize _ hlen119, bind_ok]
      simp only [bind_ok, Slice.from_val, ihat.VerifyKey.uov, uov.PublicKey.eval]
      rw [ihat_tag_eq, bind_ok, partialEqArray_u8_ne_eq, bind_ok]
      rfl
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · rw [hreduce]; dsimp only
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [hreduce]; dsimp only
      simp only [decide_eq_true hne, ↓reduceIte]

/-- If-and-only-if acceptance form of `ihat_finalize_issue_spec`. -/
theorem ihat_finalize_issue_ok_iff
    (pe : ihat.PendingEndorsement) (vk : ihat.VerifyKey)
    (resp : Slice Std.U8) (endors : ihat.Endorsement) :
    ihat.issue.PendingEndorsement.finalize_issue pe vk resp = .ok (.Ok endors) ↔
      ∃ hlen : resp.val.length = 135,
        let salt := Aeneas.Std.Array.make 16#usize (resp.val.take 16)
          (by rw [List.length_take, hlen]; rfl)
        let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 16)
          (by rw [List.length_drop, hlen]; rfl)
        vk.evalFn sig = fixedBytesToArray 45#usize
          (kp800IhatTag (keccakP800Perm keccakRC)
            (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes pe.ctx_iss)) ∧
        endors = { r := pe.r, salt := salt, s := sig } := by
  obtain ⟨hbad, hgood⟩ := ihat_finalize_issue_spec pe vk resp
  constructor
  · intro hok
    by_cases hlen : resp.val.length = 135
    · obtain ⟨hacc, hrej⟩ := hgood hlen
      refine ⟨hlen, ?_⟩
      let salt := Aeneas.Std.Array.make 16#usize (resp.val.take 16)
        (by rw [List.length_take, hlen]; rfl)
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 16)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800IhatTag (keccakP800Perm keccakRC)
          (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes pe.ctx_iss))
      by_cases hev : vk.evalFn sig = tgt
      · rw [hacc hev] at hok
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
        exact ⟨hev, hok.symm⟩
      · rw [hrej hev, Result.ok.injEq] at hok; cases hok
    · rw [hbad hlen, Result.ok.injEq] at hok; cases hok
  · rintro ⟨hlen, hev, rfl⟩
    exact (hgood hlen).1 hev

/-- Honest salted proof-free `VOLE-IHAT` issuance round-trip (`issue_request_with_seed` →
`issue_response_with_salt` → `finalize_issue`). -/
theorem ihat_issue_roundtrip
    (sk : ihat.IssueKey) (vk : ihat.VerifyKey)
    (ctx_iss seed : Aeneas.Std.Array Std.U8 32#usize)
    (salt : Aeneas.Std.Array Std.U8 16#usize) :
    ∃ (pe : ihat.PendingEndorsement) (req : alloc.vec.Vec Std.U8),
      ihat.issue.issue_request_with_seed ctx_iss seed = .ok (pe, req) ∧
      let tgt := fixedBytesToArray 45#usize
        (kp800IhatTag (keccakP800Perm keccakRC)
          (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes ctx_iss))
      ∀ (sig : Aeneas.Std.Array Std.U8 119#usize),
        sk.sk.signFn sk.pk tgt = .Ok sig →
        vk.evalFn sig = tgt →
        ∃ (resp : Aeneas.Std.Array Std.U8 135#usize) (endors : ihat.Endorsement),
          ihat.issue.issue_response_with_salt sk (alloc.vec.Vec.deref req) ctx_iss salt =
            .ok (.Ok resp) ∧
          ihat.issue.PendingEndorsement.finalize_issue pe vk resp.to_slice = .ok (.Ok endors) ∧
          endors = { r := pe.r, salt := salt, s := sig } ∧
          pe.c = fixedBytesToArray 32#usize
            (kp800IhatComOfInput (keccakP800Perm keccakRC) ⟨arrayToFixedBytes endors.r⟩) ∧
          vk.evalFn endors.s = tgt := by
  obtain ⟨pe, req, hreq, _, hctx, hc, hreq_val, hreq_len⟩ :=
    ihat_issue_request_with_seed_spec ctx_iss seed
  refine ⟨pe, req, hreq, fun sig hsign heval => ?_⟩
  have hderef_len : (alloc.vec.Vec.deref req).val.length = 32 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hreq_len]
  have hc_make :
      Aeneas.Std.Array.make 32#usize (alloc.vec.Vec.deref req).val hderef_len = pe.c := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, alloc.vec.Vec.deref, Slice.from_val, hreq_val]
  have hresp_br :=
    (ihat_issue_response_with_salt_spec sk (alloc.vec.Vec.deref req) ctx_iss salt).2 hderef_len
  dsimp only at hresp_br
  rw [hc_make] at hresp_br
  obtain ⟨resp, hresp_ok, hresp_val⟩ := hresp_br.2 sig hsign
  have hresp_len : resp.to_slice.val.length = 135 := by
    rw [Array.val_to_slice]; exact resp.property
  have hsalt_l : salt.val.length = 16 := salt.property
  have hsalt_eq :
      Aeneas.Std.Array.make 16#usize (resp.to_slice.val.take 16)
        (by rw [List.length_take, hresp_len]; rfl) = salt := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.take_left' hsalt_l]
  have hsig_eq :
      Aeneas.Std.Array.make 119#usize (resp.to_slice.val.drop 16)
        (by rw [List.length_drop, hresp_len]; rfl) = sig := by
    apply Aeneas.Std.Array.ext
    simp only [Array.make_val, Array.val_to_slice, hresp_val, List.drop_left' hsalt_l]
  have hfin_br := (ihat_finalize_issue_spec pe vk resp.to_slice).2 hresp_len
  dsimp only at hfin_br
  rw [hsalt_eq, hsig_eq, hctx] at hfin_br
  exact ⟨resp, { r := pe.r, salt := salt, s := sig },
    hresp_ok, hfin_br.1 heval, rfl, hc, heval⟩

/-! ### 4. `PoMFRIT` blind-signing refinement (`src/blind_sign/{mod,issue}.rs`) -/

/-- `vole_mole.blind_sign.commit_to_refresher` squeezes 32 bytes from SHAKE128 on
`dstHashFrame blindSignDstRefresher refresher`. -/
theorem blind_sign_commit_to_refresher_spec
    (refresher : Aeneas.Std.Array Std.U8 32#usize) :
    let stream := (fixedBytesToArray 4#usize blindSignDstRefresher).val ++ refresher.val ++ [128#u8]
    blind_sign.commit_to_refresher refresher =
      .ok (Aeneas.Std.Array.make 32#usize (voleith.hash.shakeBytes 168 stream 0 32)
        (voleith.hash.length_shakeBytes 168 stream 0 32)) ∧
      stream.map u8ToByte =
        dstHashFrame blindSignDstRefresher (arrayToFixedBytes refresher).toList := by
  dsimp only
  constructor
  · simp only [blind_sign.commit_to_refresher, dst_blind_sign_refresher_eq, dst_hash_new_spec,
      lift, dst_hash_update_spec, id_eq, Array.val_to_slice, dst_hash_finalize_spec,
      bind_ok, uncurry_apply_pair]
    rfl
  · rw [dst_hash_xof_frame, arrayToFixedBytes_fixedBytesToArray, array_val_map_u8ToByte]

/-- `vole_mole.blind_sign.hash_to_target` succeeds for every message `< 2^32` bytes and squeezes
the 45-byte UOV target `h` from SHAKE128 on
`dstHashFrame blindSignDstTarget (vk.digest || vole_gen_digest || encodeVarField msg)`. -/
theorem blind_sign_hash_to_target_spec
    (vk : uov.PublicKey) (vole_gen_digest : Aeneas.Std.Array Std.U8 32#usize)
    (msg : Slice Std.U8) (hmsg : msg.val.length < 2 ^ 32) :
    ∃ (lenU : Std.U32),
      lenU.val = msg.val.length ∧
      let body := vk.digestBytes.val ++ vole_gen_digest.val ++
        (core.num.U32.to_le_bytes lenU).val ++ msg.val
      let stream := (fixedBytesToArray 4#usize blindSignDstTarget).val ++ body ++ [128#u8]
      blind_sign.hash_to_target vk vole_gen_digest msg =
        .ok (Aeneas.Std.Array.make 45#usize (voleith.hash.shakeBytes 168 stream 0 45)
          (voleith.hash.length_shakeBytes 168 stream 0 45)) ∧
      stream.map u8ToByte =
        dstHashFrame blindSignDstTarget
          ((arrayToFixedBytes vk.digestBytes).toList ++
            (arrayToFixedBytes vole_gen_digest).toList ++
            encodeVarField (msg.val.map u8ToByte)) := by
  let h0 : dst.Hash :=
    ⟨(fixedBytesToArray 4#usize blindSignDstTarget).val ++ vk.digestBytes.val ++
      vole_gen_digest.val, 0⟩
  obtain ⟨lenU, hlenU, hupd, hvar⟩ := dst_hash_update_var_spec h0 msg hmsg
  refine ⟨lenU, hlenU, ?_, ?_⟩
  · unfold blind_sign.hash_to_target
    rw [dst_blind_sign_target_eq, bind_ok, dst_hash_new_spec, bind_ok,
      uov.PublicKey.digest, bind_ok]
    simp only [lift, dst_hash_update_spec, Array.val_to_slice, bind_ok, uncurry_apply_pair]
    change (do
      let (h3, update_var_back) ← dst.Hash.update_var h0 msg
      let h4 := update_var_back h3
      dst.Hash.finalize 45#usize h4) = _
    rw [hupd, bind_tc_ok]
    simp only [id_eq, dst_hash_finalize_spec, h0, List.append_assoc]
    rfl
  · rw [dst_hash_xof_frame, arrayToFixedBytes_fixedBytesToArray]
    congr 1
    simp only [List.append_assoc, List.map_append, array_val_map_u8ToByte]
    rw [← array_val_map_u8ToByte (core.num.U32.to_le_bytes lenU), ← List.map_append, hvar]

/-- Exact characterization of `vole_mole.blind_sign.issue.issue_response` (matching
`PoMFRIT.blindSign`): rejects requests of length `≠ 45` with `.InvalidRequest`, and otherwise
directly invokes `sk.sk.signFn sk.pk` on the 45-byte blinded target. -/
theorem blind_sign_issue_response_spec
    (sk : blind_sign.IssueKey) (req : Slice Std.U8) :
    (req.val.length ≠ 45 →
      blind_sign.issue.issue_response sk req = .ok (.Err .InvalidRequest)) ∧
    (∀ hlen : req.val.length = 45,
      let tgt : Aeneas.Std.Array Std.U8 45#usize := Aeneas.Std.Array.make 45#usize req.val hlen
      (∀ e, sk.sk.signFn sk.pk tgt = .Err e →
        blind_sign.issue.issue_response sk req = .ok (.Err .SigningFailed)) ∧
      (∀ sig, sk.sk.signFn sk.pk tgt = .Ok sig →
        blind_sign.issue.issue_response sk req = .ok (.Ok sig))) := by
  constructor
  · intro hne
    have hne' : req.len ≠ 45#usize := fun h => by
      have hv := congrArg UScalar.val h
      rw [Slice.len_val, Slice.length] at hv
      exact hne hv
    unfold blind_sign.issue.issue_response
    open blind_sign.issue.issue_response.closure.Insts in
    simp only [core.array.TryFromSharedArraySlice.try_from, hne', ↓reduceDIte, bind_ok,
      bind_tc_ok, core.result.Result.map_err_err, CoreOpsFunctionFnOnceTupleTryFromSliceErrorError,
      CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  · intro hlen
    dsimp only
    have heq_len : req.len = 45#usize := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, Slice.length, hlen]; rfl
    have htgt_eq : ∀ h : req.val.length = (45#usize).val,
        Aeneas.Std.Array.from req.val h = Aeneas.Std.Array.make 45#usize req.val hlen :=
      fun _ => rfl
    constructor
    · intro e herr
      unfold blind_sign.issue.issue_response
      open blind_sign.issue.issue_response.closure_1.Insts in
      simp only [core.array.TryFromSharedArraySlice.try_from, heq_len, ↓reduceDIte, bind_ok,
        bind_tc_ok, core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch,
        htgt_eq, blind_sign.IssueKey.derive_preimage, uov.SecretKey.derive_preimage, herr,
        core.result.Result.map_err_err, CoreOpsFunctionFnOnceTupleErrorError,
        CoreOpsFunctionFnOnceTupleErrorError.call_once]
    · intro sig hok
      unfold blind_sign.issue.issue_response
      simp only [core.array.TryFromSharedArraySlice.try_from, heq_len, ↓reduceDIte, bind_ok,
        core.result.Result.map_err_ok, core.result.Result.Insts.CoreOpsTry.branch,
        htgt_eq, blind_sign.IssueKey.derive_preimage, uov.SecretKey.derive_preimage, hok]

/-! ### 5. End-to-end Rust-prover ↔ Rust-circuit ↔ Rust-plain `Keccak-p[800, 12]` consistency -/

/-- End-to-end consistency of the three Aeneas-extracted `Keccak-p[800, 12]` (`Small`) functions:
for any 100-byte input `inp` and buffer `buf` of length `≥ 100`,
1. `encode_committed_states buf inp` succeeds with `buf'`,
2. `keccak_p800 inp` succeeds with `plainOut`, and
3. on any `ZMod 2` QuickSilver backend `S` whose 800 input wires carry `inp`, `qs_keccak` succeeds
   and its 800 newly emitted constraints all vanish **if and only if** the witness state
   `witToKState (S.wit q) (8 * wit_off.val)` equals `fixedBytes100ToKState` of `buf'[0..100]`; in
   that case every output wire `i < n_out` equals bit `i` of `plainOut`. -/
theorem qs_keccak_matches_keccak_p800
    (inp : Aeneas.Std.Array Std.U8 100#usize) (buf : Slice Std.U8)
    (hbuf : 100 ≤ buf.val.length) :
    ∃ (buf' : Slice Std.U8) (plainOut : Aeneas.Std.Array Std.U8 100#usize),
      circuit.keccak800.Params.encode_committed_states.default
        circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32 buf inp = .ok buf' ∧
      circuit.keccak800.keccak_p800 inp = .ok plainOut ∧
      ∃ hbuf' : buf'.val.length = buf.val.length,
        ∀ {Q Mac : Type} {inst : voleith.qs.Qs Q Mac}
          (S : QsSemantics inst (ZMod 2)) {q : Q} (_hq : S.inv q)
          (_hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
          (_hdeg : 32 ≤ S.maxDeg)
          (state : Slice (voleith.qs.QsBit Mac 1#usize))
          (hstate : state.val.length = 800)
          (_hinp : listToKState S.bitVal state.val hstate =
            fixedBytes100ToKState (arrayToFixedBytes inp))
          (wit_off n_out : Std.Usize)
          (_hwit : 8 * wit_off.val + 800 ≤ S.witLen)
          (_hbound : 8 * wit_off.val + 799 ≤ Usize.max)
          (hnout : n_out.val ≤ 800),
          ∃ (out : alloc.vec.Vec (voleith.qs.QsBit Mac 32#usize))
            (q' : Q) (newC : List (ZMod 2)),
            circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
              inst q state wit_off n_out = .ok (out, q') ∧
            S.inv q' ∧ S.wit q' = S.wit q ∧
            S.constraints q' = S.constraints q ++ newC ∧
            newC.length = 800 ∧
            ∃ hlen : out.val.length = n_out.val,
              ((∀ c ∈ newC, c = 0) ↔
                witToKState (S.wit q) (8 * wit_off.val) =
                  fixedBytes100ToKState (arrayToFixedBytes
                    (Aeneas.Std.Array.make 100#usize (buf'.val.take 100)
                      (by rw [List.length_take, hbuf']; exact Nat.min_eq_left hbuf)))) ∧
              ((∀ c ∈ newC, c = 0) → ∀ (i : ℕ) (hi : i < n_out.val),
                S.bitVal (out.val[i]'(by omega)) =
                  boolToRing (ZMod 2)
                    (stateBit (arrayToFixedBytes plainOut) ⟨i, hi.trans_le hnout⟩)) := by
  obtain ⟨buf', henc, hbuf', htake, _⟩ := encode_committed_states_eq buf inp hbuf
  obtain ⟨plainOut, hplain, hplain_eq⟩ := keccak_p800_eq inp
  refine ⟨buf', plainOut, henc, hplain, hbuf', ?_⟩
  intro Q Mac inst S q hq hclone hdeg state hstate hinp wit_off n_out hwit hbound hnout
  obtain ⟨out, q', newC, hok, hinv', hwit', hc', hnew_len, hlen, hiff, hout⟩ :=
    qs_keccak_iff S hq hclone hdeg state hstate wit_off n_out hwit hbound hnout
  have hs7_arr :
      Aeneas.Std.Array.make 100#usize (buf'.val.take 100)
        (by rw [List.length_take, hbuf']; exact Nat.min_eq_left hbuf) =
      fixedBytesToArray 100#usize (kStateToFixedBytes100
        (middle3 keccakRC (forward4 keccakRC
          (fixedBytes100ToKState (arrayToFixedBytes inp))))) := by
    apply Aeneas.Std.Array.ext
    rw [Aeneas.Std.Array.make_val, htake]
  have hs7_ks :
      fixedBytes100ToKState (arrayToFixedBytes
        (Aeneas.Std.Array.make 100#usize (buf'.val.take 100)
          (by rw [List.length_take, hbuf']; exact Nat.min_eq_left hbuf))) =
      middle3 keccakRC (forward4 keccakRC (fixedBytes100ToKState (arrayToFixedBytes inp))) := by
    rw [hs7_arr, arrayToFixedBytes_fixedBytesToArray]
    exact kStateToFixedBytes100_right_inv _
  have hplain_ks :
      fixedBytes100ToKState (arrayToFixedBytes plainOut) =
        keccakP800 keccakRC (fixedBytes100ToKState (arrayToFixedBytes inp)) := by
    rw [hplain_eq, keccakP800Bytes]
    exact kStateToFixedBytes100_right_inv _
  refine ⟨out, q', newC, hok, hinv', hwit', hc', hnew_len, hlen, ?_, fun hzero i hi => ?_⟩
  · rw [hs7_ks, ← hinp]; exact hiff
  · have hi_eq := hout hzero i hi
    dsimp only at hi_eq
    rw [hi_eq, hinp, ← hplain_ks, fixedBytes100ToKState, boolToRing]
    have hidx :
        keccakIdx (keccakUnidx ⟨i, hi.trans_le hnout⟩).x
          (keccakUnidx ⟨i, hi.trans_le hnout⟩).y
          (keccakUnidx ⟨i, hi.trans_le hnout⟩).z = ⟨i, hi.trans_le hnout⟩ :=
      keccakIdxEquiv.right_inv ⟨i, hi.trans_le hnout⟩
    rw [hidx]
    cases stateBit (arrayToFixedBytes plainOut) ⟨i, hi.trans_le hnout⟩ <;> simp

/-! ### 6. Direct `voleActConfig` and `voleIhatConfig` bridges -/

/-- Direct bridge from the Aeneas-extracted `VOLE-ACT` primitives (`act.commit` returning the
squeezed `(c, nf)` pair and salted 5-argument `act.tag`) to the `mint.com.eval`, `deriveNf`,
`mint.tag`, `maxCredit`, and `proofFreeIssue` fields of `voleActConfig (keccakP800Perm keccakRC)`,
parameterized over an abstract signature scheme `sig` and presentation system `spendSys`. -/
theorem rust_act_primitives_eq_voleActConfig {PK SK Sig SpendProof : Type}
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true
        (kp800ActDeriveNf (keccakP800Perm keccakRC))
        (voleActBlindCom (keccakP800Perm keccakRC))
        (kp800ActTag (keccakP800Perm keccakRC)) sig stmt wit) :
    let cfg := voleActConfig (keccakP800Perm keccakRC) sig spendSys hRel
    (∀ (t : Std.U64) (r : Aeneas.Std.Array Std.U8 24#usize) (ctx : FixedBytes 32),
      let msg : ActComMsg Unit (FixedBytes 32) := { nfSec := (), ctxIss := ctx, credit := t.val }
      act.commit t r =
        .ok (fixedBytesToArray 32#usize (cfg.mint.com.eval msg (arrayToFixedBytes r)),
             fixedBytesToArray 24#usize (cfg.deriveNf msg (arrayToFixedBytes r)))) ∧
    (∀ c x salt ctx_cred is_init,
      act.tag c x salt ctx_cred is_init =
        .ok (fixedBytesToArray 45#usize
          (cfg.mint.tag (arrayToFixedBytes c) (arrayToFixedBytes salt)
            { isInit := is_init, delta := x.val, ctxIss := arrayToFixedBytes ctx_cred }))) ∧
    cfg.proofFreeIssue = true ∧ cfg.maxCredit = u64Max :=
  ⟨fun t r _ => act_commit_eq t r, act_tag_eq, rfl, rfl⟩

/-- Direct bridge from the Aeneas-extracted `VOLE-IHAT` primitives (`ihat.commit`, `ihat.tag`,
`ihat.derive`) to the `mint.com.eval`, `mint.tag`, `deriveNf`, `proofFreeIssue`, `maxShowsCap`,
and `maxAnchorsCap` fields of `voleIhatConfig (keccakP800Perm keccakRC)`, parameterized over an
abstract signature scheme `sig` and presentation system `redeemSys`. -/
theorem rust_ihat_primitives_eq_voleIhatConfig {PK SK Sig RedeemProof : Type} [DecidableEq PK]
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors)
        (kp800IhatDerive (keccakP800Perm keccakRC))
        (voleIhatBlindCom (keccakP800Perm keccakRC))
        (kp800IhatTag (keccakP800Perm keccakRC)) sig stmt wit) :
    let cfg := voleIhatConfig (keccakP800Perm keccakRC) sig redeemSys hRedRel
    (∀ (r : Aeneas.Std.Array Std.U8 24#usize) (ctx_iss : FixedBytes 32),
      ihat.commit r =
        .ok (fixedBytesToArray 32#usize
          (cfg.mint.com.eval { nfKey := arrayToFixedBytes r, ctxIss := ctx_iss } ()))) ∧
    (∀ c salt ctx_iss,
      ihat.tag c salt ctx_iss =
        .ok (fixedBytesToArray 45#usize
          (cfg.mint.tag (arrayToFixedBytes c) (arrayToFixedBytes salt)
            (arrayToFixedBytes ctx_iss)))) ∧
    (∀ r ctx_red show_index,
      ihat.derive r ctx_red show_index =
        .ok (fixedBytesToArray 24#usize
          (cfg.deriveNf (arrayToFixedBytes r) (arrayToFixedBytes ctx_red) show_index.val))) ∧
    cfg.proofFreeIssue = true ∧
    cfg.maxShowsCap = some ihatMaxShows ∧
    cfg.maxAnchorsCap = some ihatMaxAnchors :=
  ⟨fun r _ => ihat_commit_eq r, ihat_tag_eq, ihat_derive_eq, rfl, rfl, rfl⟩

/-! ### Checked non-vacuity witnesses -/

/-- Non-vacuity: salted proof-free ACT issuance, ACT spend-refund, IHAT issuance, and PoMFRIT blind
signing all succeed end-to-end for a concrete prefix-embedding keypair and reject malformed inputs
with the exact expected error codes. -/
private example :
    let pk : uov.PublicKey :=
      { evalFn := fun s => Aeneas.Std.Array.make 45#usize (s.val.take 45) (by
          have hs : s.val.length = 119 := s.property
          rw [List.length_take, hs]; rfl)
        expandedBytes := Slice.from [] (Nat.zero_le _)
        digestBytes := Aeneas.Std.Array.repeat 32#usize 0#u8 }
    let signOk : uov.SecretKey :=
      { signFn := fun _ tgt => .Ok (Aeneas.Std.Array.make 119#usize
          (tgt.val ++ List.replicate 74 0#u8) (by
            have ht : tgt.val.length = 45 := tgt.property
            simp only [List.length_append, ht, List.length_replicate]; rfl)) }
    let ctx := Aeneas.Std.Array.repeat 32#usize 0#u8
    let seed := Aeneas.Std.Array.repeat 32#usize 0#u8
    let salt := Aeneas.Std.Array.repeat 16#usize 0#u8
    let emptySlice : Slice Std.U8 := Slice.from [] (Nat.zero_le _)
    (∃ pc req resp cred,
      act.issue.issue_request_with_seed ctx seed = .ok (pc, req) ∧
      act.issue.issue_response_with_salt ⟨signOk, pk⟩ (alloc.vec.Vec.deref req) ctx 42#u64 salt =
        .ok (.Ok resp) ∧
      act.issue.PendingCredential.finalize_issue pc pk resp.to_slice = .ok (.Ok cred) ∧
      act.issue.PendingCredential.finalize_issue pc pk emptySlice = .ok (.Err .InvalidResponse) ∧
      cred.t = 0#u64 ∧ cred.x = 42#u64 ∧ cred.is_init = true) ∧
    (∃ pe req resp endors,
      ihat.issue.issue_request_with_seed ctx seed = .ok (pe, req) ∧
      ihat.issue.issue_response_with_salt ⟨signOk, pk⟩ (alloc.vec.Vec.deref req) ctx salt =
        .ok (.Ok resp) ∧
      ihat.issue.PendingEndorsement.finalize_issue pe pk resp.to_slice = .ok (.Ok endors) ∧
      ihat.issue.PendingEndorsement.finalize_issue pe pk emptySlice = .ok (.Err .InvalidResponse)) ∧
    blind_sign.issue.issue_response ⟨signOk, pk⟩ emptySlice = .ok (.Err .InvalidRequest) ∧
    (∃ sig, blind_sign.issue.issue_response ⟨signOk, pk⟩
      (Aeneas.Std.Array.repeat 45#usize 0#u8).to_slice = .ok (.Ok sig)) := by
  intro pk signOk ctx seed salt emptySlice
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pc, req, hreq, hcont⟩ := act_issue_roundtrip ⟨signOk, pk⟩ pk ctx seed 42#u64 salt
    let tgt := fixedBytesToArray 45#usize
      (kp800ActTag (keccakP800Perm keccakRC) (arrayToFixedBytes pc.c) (arrayToFixedBytes salt)
        { isInit := true, delta := (42#u64).val, ctxIss := arrayToFixedBytes ctx })
    let sig : Aeneas.Std.Array Std.U8 119#usize :=
      Aeneas.Std.Array.make 119#usize (tgt.val ++ List.replicate 74 0#u8) (by
        have ht : tgt.val.length = 45 := tgt.property
        simp only [List.length_append, ht, List.length_replicate]; rfl)
    have heval : pk.evalFn sig = tgt := by
      apply Aeneas.Std.Array.ext
      have ht : tgt.val.length = 45 := tgt.property
      simp only [pk, sig, Array.make_val, List.take_left' ht]
    obtain ⟨resp, cred, hresp, hfin, ht0, _, hx, hinit, _, _, _, _⟩ := hcont sig rfl heval
    have hbad := (act_finalize_issue_spec pc pk emptySlice).1 (by
      simp only [emptySlice, Slice.from_val, List.length_nil]; decide)
    exact ⟨pc, req, resp, cred, hreq, hresp, hfin, hbad, ht0, hx, hinit⟩
  · obtain ⟨pe, req, hreq, hcont⟩ := ihat_issue_roundtrip ⟨signOk, pk⟩ pk ctx seed salt
    let tgt := fixedBytesToArray 45#usize
      (kp800IhatTag (keccakP800Perm keccakRC)
        (arrayToFixedBytes pe.c) (arrayToFixedBytes salt) (arrayToFixedBytes ctx))
    let sig : Aeneas.Std.Array Std.U8 119#usize :=
      Aeneas.Std.Array.make 119#usize (tgt.val ++ List.replicate 74 0#u8) (by
        have ht : tgt.val.length = 45 := tgt.property
        simp only [List.length_append, ht, List.length_replicate]; rfl)
    have heval : pk.evalFn sig = tgt := by
      apply Aeneas.Std.Array.ext
      have ht : tgt.val.length = 45 := tgt.property
      simp only [pk, sig, Array.make_val, List.take_left' ht]
    obtain ⟨resp, endors, hresp, hfin, _, _, _⟩ := hcont sig rfl heval
    have hbad := (ihat_finalize_issue_spec pe pk emptySlice).1 (by
      simp only [emptySlice, Slice.from_val, List.length_nil]; decide)
    exact ⟨pe, req, resp, endors, hreq, hresp, hfin, hbad⟩
  · exact (blind_sign_issue_response_spec ⟨signOk, pk⟩ emptySlice).1 (by
      simp only [emptySlice, Slice.from_val, List.length_nil]; decide)
  · have hlen : (Aeneas.Std.Array.repeat 45#usize 0#u8).to_slice.val.length = 45 := by
      rw [Array.val_to_slice, Array.repeat_val, List.length_replicate]; rfl
    exact ⟨_, ((blind_sign_issue_response_spec ⟨signOk, pk⟩ _).2 hlen).2 _ rfl⟩

/-- Non-vacuity: `rust_act_primitives_eq_voleActConfig` and `rust_ihat_primitives_eq_voleIhatConfig`
are inhabited with the concrete `VoleActSpendCircuit` and `VoleIhatRedeemCircuit` relations in
both `Kp800Mode.small` and `Kp800Mode.fast` at `keccakRC`. -/
private example (mode : Kp800Mode) :
    let sig : Signature.Scheme Unit Unit (FixedBytes 45) Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
    let spendSys : PresentationSystem (VoleActSpendStmt Unit) (VoleActSpendWit Unit) Unit :=
      { rel := fun stmt wit => ∃ aux, VoleActSpendCircuit mode keccakRC sig stmt wit aux
        prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
    let redeemSys : PresentationSystem (VoleIhatRedeemStmt Unit) (VoleIhatRedeemWit Unit) Unit :=
      { rel := fun stmt wit => ∃ aux, VoleIhatRedeemCircuit mode keccakRC sig stmt wit aux
        prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
    (voleActConfig (keccakP800Perm keccakRC) sig spendSys
      (voleActSpendCircuit_iff mode keccakRC sig)).proofFreeIssue = true ∧
    (voleIhatConfig (keccakP800Perm keccakRC) sig redeemSys
      (voleIhatRedeemCircuit_iff mode keccakRC sig)).proofFreeIssue = true := by
  intro sig spendSys redeemSys
  obtain ⟨_, _, hActPF, _⟩ := rust_act_primitives_eq_voleActConfig sig spendSys
    (voleActSpendCircuit_iff mode keccakRC sig)
  obtain ⟨_, _, _, hIhatPF, _, _⟩ := rust_ihat_primitives_eq_voleIhatConfig sig redeemSys
    (voleIhatRedeemCircuit_iff mode keccakRC sig)
  exact ⟨hActPF, hIhatPF⟩

end VoleMoleRefinement
