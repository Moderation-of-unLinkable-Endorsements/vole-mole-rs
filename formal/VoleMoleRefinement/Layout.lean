/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import VoleMoleRefinement.VoleMoleCircuits

/-!
# Refinement of DSTs, `dst::Hash` framing, `KP800` layouts, witness sizes, and VOLEitH wire layouts

Proves exact byte-level equivalence between the Aeneas-extracted Rust layout definitions in
`VoleMoleRust` (`src/dst.rs`, `src/circuit/keccak800.rs`, `src/act/mod.rs`, `src/act/spend.rs`,
`src/ihat/mod.rs`, `src/ihat/redeem.rs`, `src/uov/mod.rs`, `src/blind_sign/mod.rs`, and
`src/voleith/params.rs`) and `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout`:

1. **4-byte DST table (`src/dst.rs`)**: `dst_dst_eq`, all 19 scheme DSTs (`ihat`, `act`,
   `blind_sign`, `uov`), and `all_rust_dsts_eq_allVoleMoleDsts`.
2. **`dst::Hash` framing (`src/dst.rs`)**: `dst_hash_new_spec`, `dst_hash_update_spec`,
   `dst_hash_update_var_spec` (matching `encodeVarField`), `dst_hash_xof_spec` (matching
   `dstHashFrame`), and `dst_hash_finalize_spec`.
3. **`KP800` state builders**: `init_state_with_fixed_spec`, `init_state_spec`,
   `act_com_state_eq`, `act_tag_state_eq`, `act_tag_state_initBit`, `ihat_com_state_eq`,
   `ihat_tag_state_eq`, and `ihat_derive_state_eq`.
4. **Witness, response, and UOV sizing constants**: `act_issue_response_bytes_eq` (`143`),
   `act_spend_response_bytes_eq` (`143`), `act_spend_witness_bytes_eq` (`556`),
   `ihat_issue_response_bytes_eq` (`135`), `ihat_redeem_wit_off_eq_spec`,
   `ihat_redeem_witness_bytes_eq` (`494 + ⌈n/8⌉`), `uov_v_eq` (`74`), `uov_p1_bytes_eq`
   (`124875`), `uov_p2_bytes_eq` (`149850`), `uov_expanded_public_key_bytes_eq` (`321300`), and
   `blind_sign_witness_bytes_eq` (`164`).
5. **Parametric VOLEitH `Layout.new` and concrete proof/signature sizes**: `layout_new_eq`,
   `layout_new_em128f_eq`, `layout_new_em128s_eq`, `layout_new_fail_of_not_valid`,
   `blind_sign_proof_and_signature_bytes_eq` (`5579` / `5611`), and concrete
   size corollaries for `ACT` (`13637`/`17472`) and 64-Anchor `IHAT` (`12719`/`16554`).
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open vole_mole

/-! ### Private WP, scalar, and loop helpers -/

private lemma of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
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
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq]; omega
  · rw [h, U64.max_eq]; omega

private lemma lt_two_pow_usize_of_le_u32 {n : ℕ} (h : n ≤ 2 ^ 32 - 1) :
    n < 2 ^ UScalarTy.Usize.numBits := by
  have hge := usize_max_ge_u32
  rw [Usize.max_def, Usize.numBits_eq] at hge
  change n < 2 ^ System.Platform.numBits
  omega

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

/-! ### Private `Array` / `FixedBytes` / little-endian helpers -/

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

private lemma u32_to_le_bytes_eq (x : Std.U32) :
    arrayToFixedBytes (core.num.U32.to_le_bytes x) = natToFixedBytesLE 4 x.val := by
  funext i
  have hi : i.val < 4 := i.isLt
  simp only [arrayToFixedBytes_apply, core.num.U32.to_le_bytes, Array.from_val, List.getElem_map,
    natToFixedBytesLE]
  apply Fin.ext
  change (x.bv.toLEBytes[i.val]'(by rw [BitVec.toLEBytes_length]; omega)).toNat =
    (x.bv.toNat / 2 ^ (8 * i.val)) % 2 ^ 8
  exact toLEBytes_getElem_toNat (k := 4) x.bv i.val hi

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

private lemma patchList_prefix_of_zeros {α : Type} (pre src tail : List α) (z : α)
    (n : ℕ) (hn : src.length ≤ n) :
    patchList (pre ++ List.replicate n z ++ tail) pre.length src =
      (pre ++ src) ++ List.replicate (n - src.length) z ++ tail := by
  unfold patchList
  have htake : (pre ++ List.replicate n z ++ tail).take pre.length = pre := by
    rw [List.append_assoc, List.take_left]
  have hdrop : (pre ++ List.replicate n z ++ tail).drop (pre.length + src.length) =
      List.replicate (n - src.length) z ++ tail := by
    rw [List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      List.drop_append, List.drop_replicate, List.length_replicate,
      Nat.sub_eq_zero_of_le hn, List.drop_zero]
  rw [htake, hdrop]
  simp only [List.append_assoc]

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
    ∃ s', ihat.put s off (Aeneas.Std.Array.to_slice src) = .ok s' ∧
      s'.val = patchList s.val off.val src.val := by
  have hs_len : s.val.length = 100 := s.property
  have hsrc_len : src.val.length = k.val := src.property
  have hlen_src : src.to_slice.len.val = k.val := by
    simp only [Slice.len_val, Slice.length, Array.to_slice, Slice.from_val, hsrc_len]
  have hadd_le : off.val + src.to_slice.len.val ≤ UScalar.max .Usize := by
    have := uscalar_max_usize_ge; omega
  obtain ⟨e, he_eq, he_val⟩ := of_spec (UScalar.add_spec hadd_le)
  have he_val' : e.val = off.val + k.val := by omega
  unfold ihat.put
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

/-! ### 1. 4-byte binary DST table (`src/dst.rs`) -/

/-- `vole_mole.dst.dst` matches `VoleMoleLayout.mkDst` byte-for-byte. -/
theorem dst_dst_eq (scheme : Std.U16) (version purpose : Std.U8) :
    dst.dst scheme version purpose =
      .ok (fixedBytesToArray 4#usize
        (mkDst scheme.val (u8ToByte version) (u8ToByte purpose))) := by
  unfold dst.dst
  simp only [lift, bind_ok]
  rw [array_index_usize_eq _ 0#usize (by decide), bind_ok,
    array_index_usize_eq _ 1#usize (by decide), bind_ok]
  congr 1
  apply array_eq_fixedBytesToArray_of_map
  have hle := u16_to_le_bytes_eq scheme
  have h0 : u8ToByte ((core.num.U16.to_le_bytes scheme).val[0]'(by
      rw [(core.num.U16.to_le_bytes scheme).property]; decide)) =
      mkDst scheme.val (u8ToByte version) (u8ToByte purpose) 0 := by
    have := congrFun hle ⟨0, by decide⟩
    simpa only [arrayToFixedBytes_apply, u16ToFixedBytesLE, natToFixedBytesLE, mkDst,
      Nat.mul_zero, pow_zero, Nat.div_one] using this
  have h1 : u8ToByte ((core.num.U16.to_le_bytes scheme).val[1]'(by
      rw [(core.num.U16.to_le_bytes scheme).property]; decide)) =
      mkDst scheme.val (u8ToByte version) (u8ToByte purpose) 1 := by
    have := congrFun hle ⟨1, by decide⟩
    simpa only [arrayToFixedBytes_apply, u16ToFixedBytesLE, natToFixedBytesLE, mkDst,
      Nat.mul_one, show (2 ^ 8 : ℕ) = 256 from rfl] using this
  simp only [Array.make_val, List.map_cons, List.map_nil, FixedBytes.toList,
    List.ofFn_succ, List.ofFn_zero, Fin.isValue]
  exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 rfl)

theorem dst_ihat_com_eq : dst.ihat.COM = .ok (fixedBytesToArray 4#usize ihatDstCom) := by
  rw [dst.ihat.COM, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_derive_eq : dst.ihat.DERIVE = .ok (fixedBytesToArray 4#usize ihatDstDerive) := by
  rw [dst.ihat.DERIVE, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_tag_eq : dst.ihat.TAG = .ok (fixedBytesToArray 4#usize ihatDstTag) := by
  rw [dst.ihat.TAG, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_issue_seed_eq :
    dst.ihat.ISSUE_SEED = .ok (fixedBytesToArray 4#usize ihatDstIssueSeed) := by
  rw [dst.ihat.ISSUE_SEED, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_redeem_proof_eq :
    dst.ihat.REDEEM_PROOF = .ok (fixedBytesToArray 4#usize ihatDstRedeemProof) := by
  rw [dst.ihat.REDEEM_PROOF, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_redeem_seed_eq :
    dst.ihat.REDEEM_SEED = .ok (fixedBytesToArray 4#usize ihatDstRedeemSeed) := by
  rw [dst.ihat.REDEEM_SEED, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_ihat_redeem_combine_eq :
    dst.ihat.REDEEM_COMBINE = .ok (fixedBytesToArray 4#usize ihatDstRedeemCombine) := by
  rw [dst.ihat.REDEEM_COMBINE, ihat.VERSION, dst_dst_eq]; rfl

theorem dst_act_com_eq : dst.act.COM = .ok (fixedBytesToArray 4#usize actDstCom) := by
  rw [dst.act.COM, act.VERSION, dst_dst_eq]; rfl

theorem dst_act_tag_eq : dst.act.TAG = .ok (fixedBytesToArray 4#usize actDstTag) := by
  rw [dst.act.TAG, act.VERSION, dst_dst_eq]; rfl

theorem dst_act_issue_seed_eq :
    dst.act.ISSUE_SEED = .ok (fixedBytesToArray 4#usize actDstIssueSeed) := by
  rw [dst.act.ISSUE_SEED, act.VERSION, dst_dst_eq]; rfl

theorem dst_act_spend_proof_eq :
    dst.act.SPEND_PROOF = .ok (fixedBytesToArray 4#usize actDstSpendProof) := by
  rw [dst.act.SPEND_PROOF, act.VERSION, dst_dst_eq]; rfl

theorem dst_act_spend_seed_eq :
    dst.act.SPEND_SEED = .ok (fixedBytesToArray 4#usize actDstSpendSeed) := by
  rw [dst.act.SPEND_SEED, act.VERSION, dst_dst_eq]; rfl

theorem dst_act_spend_combine_eq :
    dst.act.SPEND_COMBINE = .ok (fixedBytesToArray 4#usize actDstSpendCombine) := by
  rw [dst.act.SPEND_COMBINE, act.VERSION, dst_dst_eq]; rfl

theorem dst_blind_sign_proof_eq :
    dst.blind_sign.PROOF = .ok (fixedBytesToArray 4#usize blindSignDstProof) := by
  rw [dst.blind_sign.PROOF, blind_sign.VERSION, dst_dst_eq]; rfl

theorem dst_blind_sign_seed_eq :
    dst.blind_sign.SEED = .ok (fixedBytesToArray 4#usize blindSignDstSeed) := by
  rw [dst.blind_sign.SEED, blind_sign.VERSION, dst_dst_eq]; rfl

theorem dst_blind_sign_combine_eq :
    dst.blind_sign.COMBINE = .ok (fixedBytesToArray 4#usize blindSignDstCombine) := by
  rw [dst.blind_sign.COMBINE, blind_sign.VERSION, dst_dst_eq]; rfl

theorem dst_blind_sign_refresher_eq :
    dst.blind_sign.REFRESHER = .ok (fixedBytesToArray 4#usize blindSignDstRefresher) := by
  rw [dst.blind_sign.REFRESHER, blind_sign.VERSION, dst_dst_eq]; rfl

theorem dst_blind_sign_target_eq :
    dst.blind_sign.TARGET = .ok (fixedBytesToArray 4#usize blindSignDstTarget) := by
  rw [dst.blind_sign.TARGET, blind_sign.VERSION, dst_dst_eq]; rfl

theorem dst_uov_preimage_eq :
    dst.uov.PREIMAGE = .ok (fixedBytesToArray 4#usize uovDstPreimage) := by
  rw [dst.uov.PREIMAGE, uov.VERSION, dst_dst_eq]; rfl

/-- All 19 Rust DST constants succeed and coincide with `VoleMoleLayout.allVoleMoleDsts`
(hence are pairwise distinct via `allVoleMoleDsts_nodup`). -/
theorem all_rust_dsts_eq_allVoleMoleDsts :
    [dst.ihat.COM, dst.ihat.DERIVE, dst.ihat.TAG, dst.ihat.ISSUE_SEED, dst.ihat.REDEEM_PROOF,
     dst.ihat.REDEEM_SEED, dst.ihat.REDEEM_COMBINE, dst.act.COM, dst.act.TAG, dst.act.ISSUE_SEED,
     dst.act.SPEND_PROOF, dst.act.SPEND_SEED, dst.act.SPEND_COMBINE, dst.blind_sign.PROOF,
     dst.blind_sign.SEED, dst.blind_sign.COMBINE, dst.blind_sign.REFRESHER,
     dst.blind_sign.TARGET, dst.uov.PREIMAGE] =
      allVoleMoleDsts.map (fun d => Result.ok (fixedBytesToArray 4#usize d)) := by
  simp only [allVoleMoleDsts, List.map_cons, List.map_nil,
    dst_ihat_com_eq, dst_ihat_derive_eq, dst_ihat_tag_eq, dst_ihat_issue_seed_eq,
    dst_ihat_redeem_proof_eq, dst_ihat_redeem_seed_eq, dst_ihat_redeem_combine_eq,
    dst_act_com_eq, dst_act_tag_eq, dst_act_issue_seed_eq, dst_act_spend_proof_eq,
    dst_act_spend_seed_eq, dst_act_spend_combine_eq, dst_blind_sign_proof_eq,
    dst_blind_sign_seed_eq, dst_blind_sign_combine_eq, dst_blind_sign_refresher_eq,
    dst_blind_sign_target_eq, dst_uov_preimage_eq]

/-! ### 2. `dst::Hash` SHAKE128 framing (`src/dst.rs`) -/

/-- `dst.Hash.new` absorbs the 4-byte `domain` prefix into a fresh SHAKE128 sponge. -/
theorem dst_hash_new_spec (domain : Aeneas.Std.Array Std.U8 4#usize) :
    dst.Hash.new domain = .ok ⟨domain.val, 0⟩ := by
  simp only [dst.Hash.new, voleith.hash.Shake.new, voleith.hash.Shake.update, lift,
    Array.val_to_slice, List.nil_append, id_eq, bind_ok, uncurry_apply_pair]

/-- `dst.Hash.update` appends `data.val` to the absorbed byte stream. -/
theorem dst_hash_update_spec (h : dst.Hash) (data : Slice Std.U8) :
    dst.Hash.update h data = .ok (⟨h.absorbed ++ data.val, h.offset⟩, id) := by
  simp only [dst.Hash.update, voleith.hash.Shake.update, id_eq, bind_ok, uncurry_apply_pair]
  rfl

/-- `dst.Hash.update_var` succeeds whenever `data.val.length < 2 ^ 32` and appends
`u32_le(data.len) || data`, matching `VoleMoleLayout.encodeVarField`. -/
theorem dst_hash_update_var_spec (h : dst.Hash) (data : Slice Std.U8)
    (hlen : data.val.length < 2 ^ 32) :
    ∃ (lenU : Std.U32),
      lenU.val = data.val.length ∧
      dst.Hash.update_var h data =
        .ok (⟨h.absorbed ++ (core.num.U32.to_le_bytes lenU).val ++ data.val, h.offset⟩, id) ∧
      ((core.num.U32.to_le_bytes lenU).val ++ data.val).map u8ToByte =
        encodeVarField (data.val.map u8ToByte) := by
  have hle : (Slice.len data).val ≤ U32.max := by
    rw [Slice.len_val, U32.max_eq]; change data.val.length ≤ 2 ^ 32 - 1; omega
  obtain ⟨r, hr, hrspec⟩ := of_spec
    (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len data))
  obtain ⟨lenU, rfl, hlenU⟩ := hrspec.1 hle
  have hlenU' : lenU.val = data.val.length := by
    rw [hlenU, Slice.len_val]
  refine ⟨lenU, hlenU', ?_, ?_⟩
  · simp only [dst.Hash.update_var, hr, core.result.Result.expect, lift,
      voleith.hash.Shake.update, Array.val_to_slice, id_eq, bind_ok, uncurry_apply_pair]
    rfl
  · rw [List.map_append, array_val_map_u8ToByte, u32_to_le_bytes_eq, hlenU', encodeVarField,
      List.length_map]

/-- `dst.Hash.xof` appends `HASH_SUFFIX = 0x80`, producing `dstHashFrame` whenever `h` started
from `dst.Hash.new domain`. -/
theorem dst_hash_xof_spec (h : dst.Hash) :
    dst.Hash.xof h = .ok ⟨h.absorbed ++ [128#u8], h.offset⟩ := by
  simp only [dst.Hash.xof, dst.HASH_SUFFIX, voleith.hash.Shake.update_byte, id_eq, bind_ok,
    uncurry_apply_pair]

/-- Byte-level framing lemma: if `h.absorbed = domain.val ++ body`, then the sponge stream after
`dst.Hash.xof h` maps to `dstHashFrame (arrayToFixedBytes domain) (body.map u8ToByte)`. -/
theorem dst_hash_xof_frame (domain : Aeneas.Std.Array Std.U8 4#usize) (body : List Std.U8) :
    (domain.val ++ body ++ [128#u8]).map u8ToByte =
      dstHashFrame (arrayToFixedBytes domain) (body.map u8ToByte) := by
  simp only [dstHashFrame, List.map_append, List.map_cons, List.map_nil, array_val_map_u8ToByte]
  rfl

/-- `dst.Hash.finalize N h` squeezes `N` bytes from `shakeBytes 168 (h.absorbed ++ [0x80])`. -/
theorem dst_hash_finalize_spec (N : Std.Usize) (h : dst.Hash) :
    dst.Hash.finalize N h =
      .ok (Array.make N (voleith.hash.shakeBytes 168 (h.absorbed ++ [128#u8]) h.offset N.val)
        (voleith.hash.length_shakeBytes 168 (h.absorbed ++ [128#u8]) h.offset N.val)) := by
  simp only [dst.Hash.finalize, dst_hash_xof_spec, voleith.hash.Shake.finalize, bind_ok]
  rfl

/-! ### 3. `KP800` state builders (`init_state_with_fixed`, `act`, `ihat`) -/

private lemma kp800_dst_off_eq : circuit.keccak800.DST_OFF = .ok 96#usize := by
  rw [circuit.keccak800.DST_OFF, circuit.keccak800.STATE_BYTES, dst.DST_BYTES]
  exact usize_sub_eq 100#usize 4#usize 96#usize (by decide) rfl

/-- `circuit.keccak800.init_state_with_fixed` succeeds whenever `FIXED_BYTES ≤ FIELDS_END` and
`(FIELDS_END - FIXED_BYTES) + 16 ≤ 100`, placing `domain` at bytes `96..100` after `96` zeros. -/
theorem init_state_with_fixed_spec (fields_end fixed_bytes : Std.Usize)
    (domain : Aeneas.Std.Array Std.U8 4#usize)
    (h1 : fixed_bytes.val ≤ fields_end.val)
    (h2 : fields_end.val - fixed_bytes.val + 16 ≤ 100) :
    ∃ s, circuit.keccak800.init_state_with_fixed fields_end fixed_bytes domain = .ok s ∧
      s.val = List.replicate 96 0#u8 ++ domain.val := by
  have hloop : ∀ (rem i : ℕ) (hi : i ≤ 4) (_hrem : 4 - i = rem)
      (s : Aeneas.Std.Array Std.U8 100#usize)
      (hs : s.val = List.replicate 96 0#u8 ++ domain.val.take i ++ List.replicate (4 - i) 0#u8),
      ∃ out, circuit.keccak800.init_state_with_fixed_loop domain s
          (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))) = .ok out ∧
        out.val = List.replicate 96 0#u8 ++ domain.val := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem s hs
      have hi4 : i = 4 := by omega
      have hge : ¬ (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega)) : Std.Usize) <
          4#usize := by
        change ¬ i < 4; omega
      have hbody : circuit.keccak800.init_state_with_fixed_loop.body domain s
          (UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))) = .ok (.done s) := by
        simp only [circuit.keccak800.init_state_with_fixed_loop.body, dst.DST_BYTES, hge,
          ↓reduceIte]
      unfold circuit.keccak800.init_state_with_fixed_loop
      rw [loop_done _ _ _ hbody]
      refine ⟨s, rfl, ?_⟩
      rw [hs, hi4, Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le (by rw [domain.property]; decide)]
    | succ rem ih =>
      intro i hi hrem s hs
      have hilt : i < 4 := by omega
      let iU : Std.Usize := UScalar.ofNatCore i (lt_two_pow_usize_of_le_u32 (by omega))
      let i1U : Std.Usize := UScalar.ofNatCore (i + 1) (lt_two_pow_usize_of_le_u32 (by omega))
      let posU : Std.Usize := UScalar.ofNatCore (96 + i) (lt_two_pow_usize_of_le_u32 (by omega))
      have hget := array_index_usize_eq domain iU (by change i < 4; omega)
      have hpos : 96#usize + iU = Result.ok posU :=
        usize_add_eq 96#usize iU posU (by change 96 + i = 96 + i; rfl)
      have hi1 : iU + 1#usize = Result.ok i1U :=
        usize_add_eq iU 1#usize i1U (by change i + 1 = i + 1; rfl)
      obtain ⟨s1, hupd, hs1v⟩ := array_update_eq s posU
        (domain.val[iU.val]'(by rw [domain.property]; change i < 4; omega))
        (by change 96 + i < 100; omega)
      have hbody : circuit.keccak800.init_state_with_fixed_loop.body domain s iU =
          .ok (.cont (s1, i1U)) := by
        simp only [circuit.keccak800.init_state_with_fixed_loop.body, dst.DST_BYTES,
          show iU < 4#usize from hilt, ↓reduceIte, hget, kp800_dst_off_eq, hpos, hupd, hi1,
          bind_ok]
      unfold circuit.keccak800.init_state_with_fixed_loop
      rw [loop_cont _ _ _ hbody]
      apply ih (i + 1) (by omega) (by omega) s1
      rw [hs1v, hs]
      have hpreLen : (List.replicate 96 0#u8 ++ domain.val.take i).length = 96 + i := by
        rw [List.length_append, List.length_replicate, List.length_take, domain.property]
        change 96 + min i 4 = 96 + i; omega
      have hrep : List.replicate (4 - i) 0#u8 = 0#u8 :: List.replicate (4 - (i + 1)) 0#u8 := by
        rw [show 4 - i = (4 - (i + 1)) + 1 by omega, List.replicate_succ]
      rw [hrep, show posU.val = 96 + i from rfl, List.set_append_right (96 + i) _ hpreLen.le,
        hpreLen, Nat.sub_self, List.set_cons_zero]
      have htake1 : domain.val.take (i + 1) =
          domain.val.take i ++ [domain.val[i]'(by rw [domain.property]; change i < 4; omega)] := by
        rw [List.take_succ_eq_append_getElem (by rw [domain.property]; change i < 4; omega)]
      simp only [htake1, show iU.val = i from rfl, List.append_assoc, List.cons_append,
        List.nil_append]
  obtain ⟨diff, hdiff, hdiffv, _⟩ := of_spec (UScalar.sub_spec h1)
  have hle_sum : diff.val + (16#usize).val ≤ UScalar.max .Usize := by
    have := uscalar_max_usize_ge; change diff.val + 16 ≤ _; omega
  obtain ⟨tot, htot, htotv⟩ := of_spec (UScalar.add_spec hle_sum)
  have ha1 : fixed_bytes ≤ fields_end := h1
  have ha2 : tot ≤ 100#usize := by
    change tot.val ≤ 100; rw [htotv, hdiffv]; change fields_end.val - fixed_bytes.val + 16 ≤ 100
    exact h2
  obtain ⟨out, hout, houtv⟩ := hloop 4 0 (by decide) (by decide)
    (Aeneas.Std.Array.repeat 100#usize 0#u8) (by
      simp only [Array.repeat_val, List.take_zero, List.append_nil, Nat.sub_zero,
        show (100#usize).val = 100 from rfl, ← List.replicate_add])
  refine ⟨out, ?_, houtv⟩
  unfold circuit.keccak800.init_state_with_fixed
  rw [circuit.keccak800.MIN_RESERVED_BYTES, circuit.keccak800.STATE_BYTES]
  simp only [massert, ha1, ha2, ↓reduceIte, hdiff, htot, bind_ok]
  exact hout

/-- `circuit.keccak800.init_state` succeeds whenever `FIELDS_END + 16 ≤ 100`, placing `domain`
at bytes `96..100` after `96` zeros. -/
theorem init_state_spec (fields_end : Std.Usize) (domain : Aeneas.Std.Array Std.U8 4#usize)
    (h : fields_end.val + 16 ≤ 100) :
    ∃ s, circuit.keccak800.init_state fields_end domain = .ok s ∧
      s.val = List.replicate 96 0#u8 ++ domain.val := by
  unfold circuit.keccak800.init_state
  exact init_state_with_fixed_spec fields_end 0#usize domain (Nat.zero_le _)
    (by change fields_end.val - 0 + 16 ≤ 100; omega)

private lemma act_com_off_r_eq : act.COM_OFF_R = .ok 8#usize := by
  rw [act.COM_OFF_R, act.COM_OFF_T, act.BALANCE_BYTES]
  exact usize_add_eq 0#usize 8#usize 8#usize rfl

private lemma act_tag_off_x_eq : act.TAG_OFF_X = .ok 32#usize := by
  rw [act.TAG_OFF_X, act.TAG_OFF_C, act.COMMITMENT_BYTES]
  exact usize_add_eq 0#usize 32#usize 32#usize rfl

private lemma act_tag_off_salt_eq : act.TAG_OFF_SALT = .ok 40#usize := by
  rw [act.TAG_OFF_SALT, act_tag_off_x_eq, bind_ok, act.BALANCE_BYTES]
  exact usize_add_eq 32#usize 8#usize 40#usize rfl

private lemma act_tag_off_ctx_eq : act.TAG_OFF_CTX = .ok 56#usize := by
  rw [act.TAG_OFF_CTX, act_tag_off_salt_eq, bind_ok, act.SALT_BYTES]
  exact usize_add_eq 40#usize 16#usize 56#usize rfl

private lemma act_tag_off_init_eq : act.TAG_OFF_INIT = .ok 88#usize := by
  rw [act.TAG_OFF_INIT, act_tag_off_ctx_eq, bind_ok, act.CTX_BYTES]
  exact usize_add_eq 56#usize 32#usize 88#usize rfl

/-- `vole_mole.act.com_state t r` succeeds and equals `VoleMoleLayout.actComState` byte-for-byte. -/
theorem act_com_state_eq (t : Std.U64) (r : Aeneas.Std.Array Std.U8 24#usize) :
    act.com_state t r =
      .ok (fixedBytesToArray 100#usize
        (actComState ⟨u64ToFixedBytesLE t, arrayToFixedBytes r⟩)) := by
  let dstA := fixedBytesToArray 4#usize actDstCom
  let tb := core.num.U64.to_le_bytes t
  obtain ⟨s0, hs0, hs0v⟩ := init_state_spec 32#usize dstA (by decide)
  obtain ⟨_, b0a, _, b0b, hi0a, hi0b, hc0, hv0⟩ := array_copy_at_eq s0 0#usize tb (by decide)
  let s1 := b0a (b0b tb.to_slice)
  obtain ⟨_, b1a, _, b1b, hi1a, hi1b, hc1, hv1⟩ := array_copy_at_eq s1 8#usize r (by decide)
  unfold act.com_state
  rw [dst_act_com_eq, act.COM_OFF_T, act.BALANCE_BYTES, act_com_off_r_eq, act.R_BYTES]
  simp only [hs0, lift, hi0a, hi0b, hc0, hi1a, hi1b, hc1, bind_ok, uncurry_apply_pair,
    Result.ok.injEq, s1, dstA, tb]
  apply array_eq_fixedBytesToArray_of_map
  have hval : (b1a (b1b r.to_slice)).val =
      tb.val ++ r.val ++ List.replicate 64 0#u8 ++ dstA.val := by
    have htb_l : tb.val.length = 8 := tb.property
    have hr_l : r.val.length = 24 := r.property
    rw [hv1]; change patchList s1.val 8 r.val = _
    rw [hv0, hs0v]
    have h0 : patchList ([] ++ List.replicate 96 0#u8 ++ dstA.val) ([] : List Std.U8).length
        tb.val = ([] ++ tb.val) ++ List.replicate (96 - tb.val.length) 0#u8 ++ dstA.val :=
      patchList_prefix_of_zeros [] tb.val dstA.val 0#u8 96 (by omega)
    simp only [List.nil_append, List.length_nil, htb_l] at h0
    change patchList (patchList (List.replicate 96 0#u8 ++ dstA.val) 0 tb.val) 8 r.val = _
    rw [h0]
    have h1 := patchList_prefix_of_zeros tb.val r.val dstA.val 0#u8 88 (by omega)
    rw [htb_l, hr_l] at h1
    exact h1
  rw [hval, actComState, kp800StateWithDst, FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    tb, u64_to_le_bytes_eq, dstA, arrayToFixedBytes_fixedBytesToArray, List.length_append,
    FixedBytes.length_toList, kp800DstOff, List.append_assoc]

/-- `vole_mole.act.tag_state c x salt ctx_cred is_init` succeeds and equals
`VoleMoleLayout.actTagState` byte-for-byte. -/
theorem act_tag_state_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (x : Std.U64)
    (salt : Aeneas.Std.Array Std.U8 16#usize) (ctx_cred : Aeneas.Std.Array Std.U8 32#usize)
    (is_init : Bool) :
    act.tag_state c x salt ctx_cred is_init =
      .ok (fixedBytesToArray 100#usize
        (actTagState ⟨arrayToFixedBytes c, u64ToFixedBytesLE x,
          arrayToFixedBytes salt, arrayToFixedBytes ctx_cred, is_init⟩)) := by
  let dstA := fixedBytesToArray 4#usize actDstTag
  let xb := core.num.U64.to_le_bytes x
  let flag := core.convert.num.FromU8Bool.from is_init
  obtain ⟨s0, hs0, hs0v⟩ :=
    init_state_with_fixed_spec 89#usize 32#usize dstA (by decide) (by decide)
  obtain ⟨_, b0a, _, b0b, hi0a, hi0b, hc0, hv0⟩ := array_copy_at_eq s0 0#usize c (by decide)
  let s1 := b0a (b0b c.to_slice)
  obtain ⟨_, b1a, _, b1b, hi1a, hi1b, hc1, hv1⟩ := array_copy_at_eq s1 32#usize xb (by decide)
  let s2 := b1a (b1b xb.to_slice)
  obtain ⟨_, b2a, _, b2b, hi2a, hi2b, hc2, hv2⟩ := array_copy_at_eq s2 40#usize salt (by decide)
  let s3 := b2a (b2b salt.to_slice)
  obtain ⟨_, b3a, _, b3b, hi3a, hi3b, hc3, hv3⟩ := array_copy_at_eq s3 56#usize ctx_cred (by decide)
  let s4 := b3a (b3b ctx_cred.to_slice)
  obtain ⟨s5, hupd, hv5⟩ := array_update_eq s4 88#usize flag (by decide)
  unfold act.tag_state
  rw [dst_act_tag_eq, act.TAG_OFF_C, act.COMMITMENT_BYTES, act_tag_off_x_eq, act.BALANCE_BYTES,
    act_tag_off_salt_eq, act.SALT_BYTES, act_tag_off_ctx_eq, act.CTX_BYTES, act_tag_off_init_eq]
  simp only [hs0, lift, hi0a, hi0b, hc0, hi1a, hi1b, hc1, hi2a, hi2b, hc2, hi3a, hi3b, hc3,
    bind_ok, uncurry_apply_pair, hupd, Result.ok.injEq, s1, s2, s3, s4, dstA, xb, flag]
  apply array_eq_fixedBytesToArray_of_map
  have hc_l : c.val.length = 32 := c.property
  have hxb_l : xb.val.length = 8 := xb.property
  have hs_l : salt.val.length = 16 := salt.property
  have hctx_l : ctx_cred.val.length = 32 := ctx_cred.property
  have hval4 : s4.val =
      (c.val ++ xb.val ++ salt.val ++ ctx_cred.val) ++ List.replicate 8 0#u8 ++ dstA.val := by
    change (b3a (b3b ctx_cred.to_slice)).val = _
    rw [hv3]; change patchList s3.val 56 ctx_cred.val = _
    rw [hv2]; change patchList (patchList s2.val 40 salt.val) 56 ctx_cred.val = _
    rw [hv1]; change patchList (patchList (patchList s1.val 32 xb.val) 40 salt.val)
      56 ctx_cred.val = _
    rw [hv0, hs0v]
    have h0 := patchList_prefix_of_zeros [] c.val dstA.val 0#u8 96 (by omega)
    simp only [List.nil_append, List.length_nil, hc_l] at h0
    change patchList (patchList (patchList (patchList (List.replicate 96 0#u8 ++ dstA.val)
      0 c.val) 32 xb.val) 40 salt.val) 56 ctx_cred.val = _
    rw [h0]
    have h1 := patchList_prefix_of_zeros c.val xb.val dstA.val 0#u8 64 (by omega)
    rw [hc_l, hxb_l] at h1; rw [h1]
    have h2 := patchList_prefix_of_zeros (c.val ++ xb.val) salt.val dstA.val 0#u8 56 (by omega)
    rw [List.length_append, hc_l, hxb_l, hs_l] at h2; rw [h2]
    have h3 := patchList_prefix_of_zeros (c.val ++ xb.val ++ salt.val) ctx_cred.val dstA.val
      0#u8 40 (by omega)
    rw [List.length_append, List.length_append, hc_l, hxb_l, hs_l, hctx_l] at h3
    exact h3
  have hpre_len : (c.val ++ xb.val ++ salt.val ++ ctx_cred.val).length = 88 := by
    simp only [List.length_append, hc_l, hxb_l, hs_l, hctx_l]
  have hval5 : s5.val =
      (c.val ++ xb.val ++ salt.val ++ ctx_cred.val) ++ [flag] ++ List.replicate 7 0#u8 ++
        dstA.val := by
    rw [hv5, hval4, List.append_assoc]
    have hrep : List.replicate 8 0#u8 ++ dstA.val =
        0#u8 :: (List.replicate 7 0#u8 ++ dstA.val) := rfl
    rw [show (88#usize).val = 88 from rfl, hrep,
      List.set_append_right 88 flag hpre_len.le, hpre_len, Nat.sub_self, List.set_cons_zero]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hflag_map : u8ToByte flag = if is_init then (1 : Cslib.Crypto.Byte) else 0 := by
    cases is_init <;> rfl
  rw [hval5, actTagState, kp800StateWithDst, FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, u8ToByte_zero,
    hflag_map, array_val_map_u8ToByte, xb, u64_to_le_bytes_eq, dstA,
    arrayToFixedBytes_fixedBytesToArray, List.length_append, FixedBytes.length_toList,
    List.length_cons, List.length_nil, kp800DstOff, List.append_assoc]

/-- Corollary: bit `704` of `act.tag_state` equals `is_init` and high bits `705..711` are
`false`. -/
theorem act_tag_state_initBit
    (c : Aeneas.Std.Array Std.U8 32#usize) (x : Std.U64)
    (salt : Aeneas.Std.Array Std.U8 16#usize) (ctx_cred : Aeneas.Std.Array Std.U8 32#usize)
    (is_init : Bool) {s : Aeneas.Std.Array Std.U8 100#usize}
    (hs : act.tag_state c x salt ctx_cred is_init = .ok s) :
    stateBit (arrayToFixedBytes s) ⟨704, by decide⟩ = is_init ∧
      ∀ b : Fin 7, stateBit (arrayToFixedBytes s) ⟨705 + b.val, by omega⟩ = false := by
  rw [act_tag_state_eq, Result.ok.injEq] at hs
  subst hs
  rw [arrayToFixedBytes_fixedBytesToArray]
  exact actTagState_initBit _

private lemma ihat_tag_off_salt_eq : ihat.TAG_OFF_SALT = .ok 32#usize := by
  rw [ihat.TAG_OFF_SALT, ihat.TAG_OFF_C, ihat.COMMITMENT_BYTES]
  exact usize_add_eq 0#usize 32#usize 32#usize rfl

private lemma ihat_tag_off_ctx_eq : ihat.TAG_OFF_CTX_ISS = .ok 48#usize := by
  rw [ihat.TAG_OFF_CTX_ISS, ihat_tag_off_salt_eq, bind_ok, ihat.SALT_BYTES]
  exact usize_add_eq 32#usize 16#usize 48#usize rfl

private lemma ihat_derive_off_ctx_eq : ihat.DERIVE_OFF_CTX_RED = .ok 24#usize := by
  rw [ihat.DERIVE_OFF_CTX_RED, ihat.DERIVE_OFF_R, ihat.R_BYTES]
  exact usize_add_eq 0#usize 24#usize 24#usize rfl

private lemma ihat_derive_off_show_eq : ihat.DERIVE_OFF_SHOW_INDEX = .ok 56#usize := by
  rw [ihat.DERIVE_OFF_SHOW_INDEX, ihat_derive_off_ctx_eq, bind_ok, ihat.CTX_BYTES]
  exact usize_add_eq 24#usize 32#usize 56#usize rfl

/-- `vole_mole.ihat.com_state r` succeeds and equals `VoleMoleLayout.ihatComState` byte-for-byte. -/
theorem ihat_com_state_eq (r : Aeneas.Std.Array Std.U8 24#usize) :
    ihat.com_state r =
      .ok (fixedBytesToArray 100#usize (ihatComState ⟨arrayToFixedBytes r⟩)) := by
  let dstA := fixedBytesToArray 4#usize ihatDstCom
  obtain ⟨s0, hs0, hs0v⟩ := init_state_spec 24#usize dstA (by decide)
  obtain ⟨s1, hp1, hv1⟩ := ihat_put_array_eq s0 0#usize r (by decide)
  unfold ihat.com_state
  rw [dst_ihat_com_eq, ihat.COM_OFF_R]
  simp only [hs0, lift, hp1, bind_ok, Result.ok.injEq, dstA]
  apply array_eq_fixedBytesToArray_of_map
  have hr_l : r.val.length = 24 := r.property
  have hval : s1.val = r.val ++ List.replicate 72 0#u8 ++ dstA.val := by
    rw [hv1, hs0v]
    have h0 := patchList_prefix_of_zeros [] r.val dstA.val 0#u8 96 (by omega)
    simp only [List.nil_append, List.length_nil, hr_l] at h0
    exact h0
  rw [hval, ihatComState, kp800StateWithDst, FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    dstA, arrayToFixedBytes_fixedBytesToArray, FixedBytes.length_toList, kp800DstOff,
    List.append_assoc]

/-- `vole_mole.ihat.tag_state c salt ctx_iss` succeeds and equals `VoleMoleLayout.ihatTagState`
byte-for-byte. -/
theorem ihat_tag_state_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (salt : Aeneas.Std.Array Std.U8 16#usize)
    (ctx_iss : Aeneas.Std.Array Std.U8 32#usize) :
    ihat.tag_state c salt ctx_iss =
      .ok (fixedBytesToArray 100#usize
        (ihatTagState ⟨arrayToFixedBytes c, arrayToFixedBytes salt,
          arrayToFixedBytes ctx_iss⟩)) := by
  let dstA := fixedBytesToArray 4#usize ihatDstTag
  obtain ⟨s0, hs0, hs0v⟩ :=
    init_state_with_fixed_spec 80#usize 32#usize dstA (by decide) (by decide)
  obtain ⟨s1, hp1, hv1⟩ := ihat_put_array_eq s0 0#usize c (by decide)
  obtain ⟨s2, hp2, hv2⟩ := ihat_put_array_eq s1 32#usize salt (by decide)
  obtain ⟨s3, hp3, hv3⟩ := ihat_put_array_eq s2 48#usize ctx_iss (by decide)
  unfold ihat.tag_state
  rw [dst_ihat_tag_eq, ihat.TAG_OFF_C, ihat_tag_off_salt_eq, ihat_tag_off_ctx_eq]
  simp only [hs0, lift, hp1, hp2, hp3, bind_ok, Result.ok.injEq, dstA]
  apply array_eq_fixedBytesToArray_of_map
  have hc_l : c.val.length = 32 := c.property
  have hs_l : salt.val.length = 16 := salt.property
  have hctx_l : ctx_iss.val.length = 32 := ctx_iss.property
  have hval : s3.val = c.val ++ salt.val ++ ctx_iss.val ++ List.replicate 16 0#u8 ++ dstA.val := by
    rw [hv3, hv2, hv1, hs0v]
    have h0 := patchList_prefix_of_zeros [] c.val dstA.val 0#u8 96 (by omega)
    simp only [List.nil_append, List.length_nil, hc_l] at h0
    change patchList (patchList (patchList (List.replicate 96 0#u8 ++ dstA.val) 0 c.val)
      32 salt.val) 48 ctx_iss.val = _
    rw [h0]
    have h1 := patchList_prefix_of_zeros c.val salt.val dstA.val 0#u8 64 (by omega)
    rw [hc_l, hs_l] at h1; rw [h1]
    have h2 := patchList_prefix_of_zeros (c.val ++ salt.val) ctx_iss.val dstA.val 0#u8 48 (by omega)
    rw [List.length_append, hc_l, hs_l, hctx_l] at h2
    exact h2
  rw [hval, ihatTagState, kp800StateWithDst, FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    dstA, arrayToFixedBytes_fixedBytesToArray, List.length_append, FixedBytes.length_toList,
    kp800DstOff, List.append_assoc]

/-- `vole_mole.ihat.derive_state r ctx_red show_index` succeeds and equals
`VoleMoleLayout.ihatDeriveState` byte-for-byte. -/
theorem ihat_derive_state_eq
    (r : Aeneas.Std.Array Std.U8 24#usize) (ctx_red : Aeneas.Std.Array Std.U8 32#usize)
    (show_index : Std.U16) :
    ihat.derive_state r ctx_red show_index =
      .ok (fixedBytesToArray 100#usize
        (ihatDeriveState ⟨arrayToFixedBytes r, arrayToFixedBytes ctx_red,
          u16ToFixedBytesLE show_index⟩)) := by
  let dstA := fixedBytesToArray 4#usize ihatDstDerive
  let sb := core.num.U16.to_le_bytes show_index
  obtain ⟨s0, hs0, hs0v⟩ := init_state_spec 58#usize dstA (by decide)
  obtain ⟨s1, hp1, hv1⟩ := ihat_put_array_eq s0 0#usize r (by decide)
  obtain ⟨s2, hp2, hv2⟩ := ihat_put_array_eq s1 24#usize ctx_red (by decide)
  obtain ⟨s3, hp3, hv3⟩ := ihat_put_array_eq s2 56#usize sb (by decide)
  unfold ihat.derive_state
  rw [dst_ihat_derive_eq, ihat.DERIVE_OFF_R, ihat_derive_off_ctx_eq, ihat_derive_off_show_eq]
  simp only [hs0, lift, hp1, hp2, hp3, bind_ok, Result.ok.injEq, dstA, sb]
  apply array_eq_fixedBytesToArray_of_map
  have hr_l : r.val.length = 24 := r.property
  have hctx_l : ctx_red.val.length = 32 := ctx_red.property
  have hsb_l : sb.val.length = 2 := sb.property
  have hval : s3.val = r.val ++ ctx_red.val ++ sb.val ++ List.replicate 38 0#u8 ++ dstA.val := by
    rw [hv3, hv2, hv1, hs0v]
    have h0 := patchList_prefix_of_zeros [] r.val dstA.val 0#u8 96 (by omega)
    simp only [List.nil_append, List.length_nil, hr_l] at h0
    change patchList (patchList (patchList (List.replicate 96 0#u8 ++ dstA.val) 0 r.val)
      24 ctx_red.val) 56 sb.val = _
    rw [h0]
    have h1 := patchList_prefix_of_zeros r.val ctx_red.val dstA.val 0#u8 72 (by omega)
    rw [hr_l, hctx_l] at h1; rw [h1]
    have h2 := patchList_prefix_of_zeros (r.val ++ ctx_red.val) sb.val dstA.val 0#u8 40 (by omega)
    rw [List.length_append, hr_l, hctx_l, hsb_l] at h2
    exact h2
  rw [hval, ihatDeriveState, kp800StateWithDst, FixedBytes.toList_ofListExact]
  simp only [List.map_append, List.map_replicate, u8ToByte_zero, array_val_map_u8ToByte,
    sb, u16_to_le_bytes_eq, dstA, arrayToFixedBytes_fixedBytesToArray, List.length_append,
    FixedBytes.length_toList, kp800DstOff, List.append_assoc]

/-! ### 4. Witness, response, and UOV sizing constants -/

private lemma small_committed_states_bytes_eq :
    circuit.keccak800.Params.COMMITTED_STATES_BYTES.default
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32 = .ok 100#usize := by
  rw [circuit.keccak800.Params.COMMITTED_STATES_BYTES.default]
  dsimp only [circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32]
  rw [bind_ok, circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES,
    circuit.keccak800.STATE_BYTES]
  exact usize_mul_eq (Array.to_slice (Array.make 1#usize [7#usize])).len 100#usize 100#usize rfl

theorem act_issue_response_bytes_eq : act.ISSUE_RESPONSE_BYTES = .ok 143#usize := by
  rw [act.ISSUE_RESPONSE_BYTES, act.BALANCE_BYTES, act.SALT_BYTES, uov.N,
    usize_add_eq 8#usize 16#usize 24#usize rfl, bind_ok]
  exact usize_add_eq 24#usize 119#usize 143#usize rfl

theorem act_spend_response_bytes_eq : act.spend.SPEND_RESPONSE_BYTES = .ok 143#usize := by
  rw [act.spend.SPEND_RESPONSE_BYTES, act.BALANCE_BYTES, act.SALT_BYTES, uov.N,
    usize_add_eq 8#usize 16#usize 24#usize rfl, bind_ok]
  exact usize_add_eq 24#usize 119#usize 143#usize rfl

theorem act_spend_witness_bytes_eq :
    act.spend.SPEND_WITNESS_BYTES = .ok 556#usize ∧
      (556#usize).val = actSpendWitnessBytes 100 := by
  have h1 : act.spend.SPEND_WIT_OFF_T = .ok 24#usize := by
    rw [act.spend.SPEND_WIT_OFF_T, act.spend.SPEND_WIT_OFF_R, act.R_BYTES]
    exact usize_add_eq 0#usize 24#usize 24#usize rfl
  have h2 : act.spend.SPEND_WIT_OFF_X = .ok 32#usize := by
    rw [act.spend.SPEND_WIT_OFF_X, h1, bind_ok, act.BALANCE_BYTES]
    exact usize_add_eq 24#usize 8#usize 32#usize rfl
  have h3 : act.spend.SPEND_WIT_OFF_C = .ok 40#usize := by
    rw [act.spend.SPEND_WIT_OFF_C, h2, bind_ok, act.BALANCE_BYTES]
    exact usize_add_eq 32#usize 8#usize 40#usize rfl
  have h4 : act.spend.SPEND_WIT_OFF_T_NEXT = .ok 72#usize := by
    rw [act.spend.SPEND_WIT_OFF_T_NEXT, h3, bind_ok, act.COMMITMENT_BYTES]
    exact usize_add_eq 40#usize 32#usize 72#usize rfl
  have h5 : act.spend.SPEND_WIT_OFF_R_NEXT = .ok 80#usize := by
    rw [act.spend.SPEND_WIT_OFF_R_NEXT, h4, bind_ok, act.BALANCE_BYTES]
    exact usize_add_eq 72#usize 8#usize 80#usize rfl
  have h6 : act.spend.SPEND_WIT_OFF_S = .ok 104#usize := by
    rw [act.spend.SPEND_WIT_OFF_S, h5, bind_ok, act.R_BYTES]
    exact usize_add_eq 80#usize 24#usize 104#usize rfl
  have h7 : act.spend.SPEND_WIT_OFF_K1 = .ok 223#usize := by
    rw [act.spend.SPEND_WIT_OFF_K1, h6, bind_ok, uov.N]
    exact usize_add_eq 104#usize 119#usize 223#usize rfl
  have h8 : act.spend.SPEND_WIT_OFF_K2 = .ok 231#usize := by
    rw [act.spend.SPEND_WIT_OFF_K2, h7, bind_ok, act.BALANCE_BYTES]
    exact usize_add_eq 223#usize 8#usize 231#usize rfl
  have h9 : act.spend.SPEND_WIT_OFF_INIT = .ok 239#usize := by
    rw [act.spend.SPEND_WIT_OFF_INIT, h8, bind_ok, act.BALANCE_BYTES]
    exact usize_add_eq 231#usize 8#usize 239#usize rfl
  have h10 : act.spend.SPEND_WIT_OFF_SALT = .ok 240#usize := by
    rw [act.spend.SPEND_WIT_OFF_SALT, h9, bind_ok]
    exact usize_add_eq 239#usize 1#usize 240#usize rfl
  have h11 : act.spend.SPEND_WIT_OFF_COM_STATES = .ok 256#usize := by
    rw [act.spend.SPEND_WIT_OFF_COM_STATES, h10, bind_ok, act.SALT_BYTES]
    exact usize_add_eq 240#usize 16#usize 256#usize rfl
  have hcs : act.COMMITTED_STATES_BYTES = .ok 100#usize := by
    rw [act.COMMITTED_STATES_BYTES, small_committed_states_bytes_eq]
  have h12 : act.spend.SPEND_WIT_OFF_TAG_STATES = .ok 356#usize := by
    rw [act.spend.SPEND_WIT_OFF_TAG_STATES, h11, bind_ok, hcs, bind_ok]
    exact usize_add_eq 256#usize 100#usize 356#usize rfl
  have h13 : act.spend.SPEND_WIT_OFF_COM_NEXT_STATES = .ok 456#usize := by
    rw [act.spend.SPEND_WIT_OFF_COM_NEXT_STATES, h12, bind_ok, hcs, bind_ok]
    exact usize_add_eq 356#usize 100#usize 456#usize rfl
  refine ⟨?_, rfl⟩
  rw [act.spend.SPEND_WITNESS_BYTES, h13, bind_ok, hcs, bind_ok]
  exact usize_add_eq 456#usize 100#usize 556#usize rfl

theorem ihat_issue_response_bytes_eq : ihat.ISSUE_RESPONSE_BYTES = .ok 135#usize := by
  rw [ihat.ISSUE_RESPONSE_BYTES, ihat.SALT_BYTES, uov.N]
  exact usize_add_eq 16#usize 119#usize 135#usize rfl

private lemma ihat_redeem_wit_off_b_eq : ihat.redeem.REDEEM_WIT_OFF_B = .ok 493#usize := by
  have h1 : ihat.redeem.REDEEM_WIT_OFF_SHOW_INDEX = .ok 24#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_SHOW_INDEX, ihat.redeem.REDEEM_WIT_OFF_R, ihat.R_BYTES]
    exact usize_add_eq 0#usize 24#usize 24#usize rfl
  have h2 : ihat.redeem.REDEEM_WIT_OFF_S = .ok 26#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_S, h1, bind_ok, ihat.SHOW_INDEX_BYTES]
    exact usize_add_eq 24#usize 2#usize 26#usize rfl
  have h3 : ihat.redeem.REDEEM_WIT_OFF_C = .ok 145#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_C, h2, bind_ok, uov.N]
    exact usize_add_eq 26#usize 119#usize 145#usize rfl
  have h4 : ihat.redeem.REDEEM_WIT_OFF_SALT = .ok 177#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_SALT, h3, bind_ok, ihat.COMMITMENT_BYTES]
    exact usize_add_eq 145#usize 32#usize 177#usize rfl
  have h5 : ihat.redeem.REDEEM_WIT_OFF_COM_STATES = .ok 193#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_COM_STATES, h4, bind_ok, ihat.SALT_BYTES]
    exact usize_add_eq 177#usize 16#usize 193#usize rfl
  have hcs : ihat.COMMITTED_STATES_BYTES = .ok 100#usize := by
    rw [ihat.COMMITTED_STATES_BYTES, small_committed_states_bytes_eq]
  have h6 : ihat.redeem.REDEEM_WIT_OFF_TAG_STATES = .ok 293#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_TAG_STATES, h5, bind_ok, hcs, bind_ok]
    exact usize_add_eq 193#usize 100#usize 293#usize rfl
  have h7 : ihat.redeem.REDEEM_WIT_OFF_DERIVE_STATES = .ok 393#usize := by
    rw [ihat.redeem.REDEEM_WIT_OFF_DERIVE_STATES, h6, bind_ok, hcs, bind_ok]
    exact usize_add_eq 293#usize 100#usize 393#usize rfl
  rw [ihat.redeem.REDEEM_WIT_OFF_B, h7, bind_ok, hcs, bind_ok]
  exact usize_add_eq 393#usize 100#usize 493#usize rfl

theorem ihat_redeem_wit_off_eq_spec (n : Std.Usize) :
    ∃ off : Std.Usize, ihat.redeem.redeem_wit_off_eq n = .ok off ∧
      off.val = 493 + oneHotSelectorBytes n.val := by
  unfold ihat.redeem.redeem_wit_off_eq
  obtain ⟨sb, hsb, hsbv⟩ := selector_bytes_spec n
  rw [hsb, bind_ok, ihat_redeem_wit_off_b_eq, bind_ok]
  have hmax : (493#usize).val + sb.val ≤ UScalar.max .Usize := by
    have hn : n.val ≤ UScalar.max .Usize := usize_val_le_max n
    have hge := uscalar_max_usize_ge
    rw [hsbv]
    change 493 + (n.val + 7) / 8 ≤ UScalar.max .Usize
    omega
  obtain ⟨off, hoff, hoffv⟩ := of_spec (UScalar.add_spec hmax)
  exact ⟨off, hoff, by rw [hoffv, hsbv]; rfl⟩

/-- For every `n : Std.Usize`, `ihat.redeem.redeem_witness_bytes n` succeeds and equals
`ihatRedeemWitnessBytes 100 n.val = 494 + ⌈n / 8⌉`. -/
theorem ihat_redeem_witness_bytes_eq (n : Std.Usize) :
    ∃ w : Std.Usize, ihat.redeem.redeem_witness_bytes n = .ok w ∧
      w.val = ihatRedeemWitnessBytes 100 n.val := by
  unfold ihat.redeem.redeem_witness_bytes
  obtain ⟨off, hoff, hoffv⟩ := ihat_redeem_wit_off_eq_spec n
  rw [hoff, bind_ok]
  have hmax : off.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hn : n.val ≤ UScalar.max .Usize := usize_val_le_max n
    have hge := uscalar_max_usize_ge
    rw [hoffv]
    unfold oneHotSelectorBytes
    change 493 + (n.val + 7) / 8 + 1 ≤ UScalar.max .Usize
    omega
  obtain ⟨w, hw, hwv⟩ := of_spec (UScalar.add_spec hmax)
  refine ⟨w, hw, ?_⟩
  rw [hwv, hoffv, ihatRedeemWitnessBytes]
  change 493 + oneHotSelectorBytes n.val + 1 = _
  omega

theorem uov_v_eq : uov.V = .ok 74#usize := by
  rw [uov.V, uov.N, uov.M]
  exact usize_sub_eq 119#usize 45#usize 74#usize (by decide) rfl

theorem uov_p1_bytes_eq : uov.P1_BYTES = .ok 124875#usize := by
  rw [uov.P1_BYTES, uov_v_eq, bind_ok, uov.M,
    usize_mul_eq 45#usize 74#usize 3330#usize rfl, bind_ok,
    usize_add_eq 74#usize 1#usize 75#usize rfl, bind_ok,
    usize_mul_eq 3330#usize 75#usize 249750#usize rfl, bind_ok]
  exact usize_div_eq 249750#usize 2#usize 124875#usize (by decide) rfl

theorem uov_p2_bytes_eq : uov.P2_BYTES = .ok 149850#usize := by
  rw [uov.P2_BYTES, uov_v_eq, bind_ok, uov.M, uov.O, uov.M,
    usize_mul_eq 45#usize 74#usize 3330#usize rfl, bind_ok]
  exact usize_mul_eq 3330#usize 45#usize 149850#usize rfl

theorem uov_expanded_public_key_bytes_eq : uov.EXPANDED_PUBLIC_KEY_BYTES = .ok 321300#usize := by
  rw [uov.EXPANDED_PUBLIC_KEY_BYTES, uov.M, uov.N,
    usize_mul_eq 45#usize 119#usize 5355#usize rfl, bind_ok,
    usize_add_eq 119#usize 1#usize 120#usize rfl, bind_ok,
    usize_mul_eq 5355#usize 120#usize 642600#usize rfl, bind_ok]
  exact usize_div_eq 642600#usize 2#usize 321300#usize (by decide) rfl

theorem blind_sign_wit_off_s_eq : blind_sign.WIT_OFF_S = .ok 45#usize := by
  rw [blind_sign.WIT_OFF_S, blind_sign.WIT_OFF_R, uov.M]
  exact usize_add_eq 0#usize 45#usize 45#usize rfl

theorem blind_sign_witness_bytes_eq :
    blind_sign.WITNESS_BYTES = .ok 164#usize ∧
      (164#usize).val = pomfritWitnessBytes := by
  refine ⟨?_, rfl⟩
  rw [blind_sign.WITNESS_BYTES, blind_sign_wit_off_s_eq, bind_ok, uov.N]
  exact usize_add_eq 45#usize 119#usize 164#usize rfl

/-! ### 5. Parametric VOLEitH `Layout.new` and concrete proof/signature sizes -/

private lemma max_qs_degree_eq : voleith.params.MAX_QS_DEGREE = .ok 61#usize := by
  have h64 : UScalar.cast .Usize core.num.U64.BITS = 64#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    change 64 % 2 ^ System.Platform.numBits = 64
    rcases System.Platform.numBits_eq with h | h <;> (rw [h]; decide)
  rw [voleith.params.MAX_QS_DEGREE, voleith.params.VOLE_CHECK_MASKS]
  simp only [lift, h64, usize_sub_eq 4#usize 1#usize 3#usize (by decide) rfl, bind_ok]
  exact usize_sub_eq 64#usize 3#usize 61#usize (by decide) rfl

private lemma n_mult_bytes_eq : voleith.params.N_MULT_BYTES = .ok 39#usize := by
  rw [voleith.params.N_MULT_BYTES, voleith.params.N_MULT]
  obtain ⟨z, hz, hzv⟩ := usize_div_ceil_eq_add_sub_div 312#usize 8#usize (by decide)
  exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq hzv))

/-- Generic refinement for `vole_mole.voleith.params.Layout.new` and `Layout.n_mask`:
for any `ParamSet` with `TAU = tau` (`1 ≤ tau`), `MAX_USED_K = maxK`, and
`OPEN_BYTES = tau * 32 + tOpen * 16`, whenever `L = ⟨witness_bytes, qs_degree, reuse_crt⟩` is
`Valid` and both the padded VOLE row count and `L.proofBytes tau tOpen` fit in `Usize.max`,
`Layout.new` succeeds and matches `VoleithWireLayout.{nMask, corrBytes, labelRowOffset, kosRows,
proofBytes}`. -/
theorem layout_new_eq {P : Type*} (inst : voleith.params.ParamSet P)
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
    ∃ out : voleith.params.Layout,
      voleith.params.Layout.new inst witness_bytes reuse_crt qs_degree = .ok out ∧
      (∃ nm, out.n_mask = .ok nm ∧ nm.val = L.nMask) ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.label_row_offset.val = L.labelRowOffset ∧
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
  have ha1 : 2#usize ≤ qs_degree := hd_lo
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
  have hcrt_nm : voleith.params.crt_num_masks qs_degree = .ok n_mask := by
    simp only [voleith.params.crt_num_masks, voleith.params.VOLE_CHECK_MASKS, hi1, hnm, bind_ok]
  obtain ⟨wrows, hwr, hwrv⟩ := of_spec (UScalar.mul_spec (x := witness_bytes) (y := 8#usize)
    (by rw [hmax_eq]; change witness_bytes.val * 8 ≤ Usize.max; omega))
  have hwrv' : wrows.val = witness_bytes.val * 8 := hwrv
  let lbl : Std.Usize := if reuse_crt then 0#usize else 16#usize
  have hlbl_if : (if reuse_crt = true then Result.ok 0#usize else Result.ok 16#usize) =
      Result.ok lbl := by cases reuse_crt <;> rfl
  have hlbl_val : lbl.val = if reuse_crt then 0 else 16 := by cases reuse_crt <;> rfl
  let lro : Std.Usize := if reuse_crt then 0#usize else wrows
  have hlro_if : (if reuse_crt = true then Result.ok 0#usize else Result.ok wrows) =
      Result.ok lro := by cases reuse_crt <;> rfl
  have hlro_val : lro.val = L.labelRowOffset := by
    have h0 : (0#usize).val = 0 := rfl
    cases hrc : reuse_crt
    · simp only [lro, hrc, VoleithWireLayout.labelRowOffset, Bool.false_eq_true, ↓reduceIte,
        L, hwrv']
      omega
    · simp only [lro, hrc, VoleithWireLayout.labelRowOffset, ↓reduceIte, L, h0]
  obtain ⟨cb, hcb, hcbv⟩ := of_spec (UScalar.add_spec (x := witness_bytes) (y := lbl)
    (by rw [hmax_eq, hlbl_val]; omega))
  have hcbv' : cb.val = L.corrBytes := by rw [hcbv, hlbl_val, hcb_def]
  obtain ⟨crows, hcr, hcrv⟩ := of_spec (UScalar.mul_spec (x := cb) (y := 8#usize)
    (by rw [hmax_eq]; change cb.val * 8 ≤ Usize.max; omega))
  have hcrv' : crows.val = L.corrBytes * 8 := by rw [hcrv, hcbv']; rfl
  obtain ⟨i2, hi2, hi2v⟩ := of_spec (UScalar.mul_spec (x := n_mask) (y := maxK)
    (by rw [hmax_eq, hnmv']; omega))
  have hi2v' : i2.val = L.nMask * maxK.val := by rw [hi2v, hnmv']
  obtain ⟨vrows, hvr, hvrv⟩ := of_spec (UScalar.add_spec (x := crows) (y := i2)
    (by rw [hmax_eq, hcrv', hi2v']; omega))
  have hvrv' : vrows.val = L.corrBytes * 8 + L.nMask * maxK.val := by rw [hvrv, hcrv', hi2v']
  obtain ⟨i3, hi3, hi3v⟩ := usize_div_ceil_eq_add_sub_div vrows 256#usize (by decide)
  have hi3v' : i3.val = (L.corrBytes * 8 + L.nMask * maxK.val + 255) / 256 := by
    rw [hi3v, hvrv']; rfl
  obtain ⟨rpad, hrpad, _⟩ := of_spec (UScalar.mul_spec (x := i3) (y := 256#usize)
    (by rw [hmax_eq, hi3v']; exact hrows_fit))
  obtain ⟨cblk, hcblk, _⟩ := UScalar.div_spec rpad (y := 128#usize) (by decide)
  obtain ⟨i4, hi4, hi4v⟩ := usize_div_ceil_eq_add_sub_div vrows 8#usize (by decide)
  have hi4_ge : cb.val ≤ i4.val := by
    rw [hi4v, hvrv', hcbv']
    change L.corrBytes ≤ (L.corrBytes * 8 + L.nMask * maxK.val + 7) / 8
    omega
  obtain ⟨eb, heb, _⟩ := of_spec (UScalar.sub_spec hi4_ge)
  obtain ⟨i6, hi6, hi6v, _⟩ := of_spec (UScalar.sub_spec (x := tau) (y := 1#usize)
    (by change 1 ≤ tau.val; exact htau_pos))
  have hi6v' : i6.val = tau.val - 1 := hi6v
  obtain ⟨i7, hi7, hi7v⟩ := of_spec (UScalar.mul_spec (x := cb) (y := i6)
    (by rw [hmax_eq, hcbv', hi6v']; omega))
  have hi7v' : i7.val = L.corrBytes * (tau.val - 1) := by rw [hi7v, hcbv', hi6v']
  obtain ⟨ocm, hocm, hocmv⟩ := of_spec (UScalar.add_spec (x := 0#usize) (y := i7)
    (by rw [hmax_eq]; change 0 + i7.val ≤ Usize.max; omega))
  have hocmv' : ocm.val = L.corrBytes * (tau.val - 1) := by
    rw [hocmv, hi7v']; change 0 + _ = _; omega
  obtain ⟨i9, hi9, hi9v⟩ := of_spec (UScalar.mul_spec (x := n_mask) (y := 39#usize)
    (by rw [hmax_eq]; change n_mask.val * 39 ≤ Usize.max; omega))
  have hi9v' : i9.val = L.nMask * 39 := by rw [hi9v, hnmv']; rfl
  obtain ⟨ovc, hovc, hovcv⟩ := of_spec (UScalar.add_spec (x := ocm) (y := i9)
    (by rw [hmax_eq, hocmv', hi9v']; omega))
  obtain ⟨ocor, hocor, hocorv⟩ := of_spec (UScalar.add_spec (x := ovc) (y := 64#usize)
    (by rw [hmax_eq]; change ovc.val + 64 ≤ Usize.max; omega))
  have hocorv' : ocor.val = ovc.val + 64 := hocorv
  obtain ⟨oqs, hoqs, hoqsv⟩ := of_spec (UScalar.add_spec (x := ocor) (y := witness_bytes)
    (by rw [hmax_eq]; omega))
  obtain ⟨i11, hi11, hi11v⟩ := of_spec (UScalar.mul_spec (x := i1) (y := 16#usize)
    (by rw [hmax_eq]; change i1.val * 16 ≤ Usize.max; omega))
  have hi11v' : i11.val = (qs_degree.val - 1) * 16 := by rw [hi11v, hi1v']; rfl
  obtain ⟨oop, hoop, hoopv⟩ := of_spec (UScalar.add_spec (x := oqs) (y := i11)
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
  unfold voleith.params.Layout.new
  rw [max_qs_degree_eq, n_mult_bytes_eq, voleith.params.VOLE_CHECK_PROOF_BYTES, hmaxK_eq,
    htau_eq, hopen_eq]
  simp only [massert, ha1, ha2, ha3, ↓reduceIte, bind_ok, hcrt_nm, hwr, hlbl_if, hlro_if,
    hcb, hcr, hi2, hvr, hi3, hrpad, hcblk, hi4, heb, hi6, hi7, hocm, hi9, hovc, hocor,
    hoqs, hi1, hi11, hoop, hodel, hoiv, hoctr, hpb]
  refine ⟨_, rfl, ⟨n_mask, hcrt_nm, hnmv'⟩, hcbv', hlro_val, ?_, ?_⟩
  · simp only [VoleithWireLayout.kosRows, hcrv', L]; omega
  · dsimp only; omega

private lemma em128f_params_eq :
    let inst : voleith.params.ParamSet _ :=
      voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet
    inst.TAU = .ok 17#usize ∧ inst.MAX_USED_K = .ok 8#usize ∧
      inst.OPEN_BYTES = .ok 2224#usize := by
  dsimp only [voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet]
  rw [voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.TAU,
    voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS,
    voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet.T_OPEN,
    voleith.bavc.HASH_LEN]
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
    let inst : voleith.params.ParamSet _ :=
      voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet
    inst.TAU = .ok 11#usize ∧ inst.MAX_USED_K = .ok 11#usize ∧
      inst.OPEN_BYTES = .ok 2000#usize := by
  dsimp only [voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet]
  rw [voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.TAU,
    voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.DELTA_BITS,
    voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet.T_OPEN,
    voleith.bavc.HASH_LEN]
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

/-- `Layout.new` for `Em128f` (`τ = 17`, `T_OPEN = 105`) matches `VoleithWireLayout`. -/
theorem layout_new_em128f_eq
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hvalid : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid)
    (hfit : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).em128fProofBytes ≤
      Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
    ∃ out : voleith.params.Layout,
      voleith.params.Layout.new
        voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt qs_degree = .ok out ∧
      (∃ nm, out.n_mask = .ok nm ∧ nm.val = L.nMask) ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.label_row_offset.val = L.labelRowOffset ∧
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
  exact layout_new_eq _ 17#usize 8#usize 2224#usize 105 htau (by decide) hmaxK hopen rfl
    witness_bytes reuse_crt qs_degree hvalid hrows hfit

/-- `Layout.new` for `Em128s` (`τ = 11`, `T_OPEN = 103`) matches `VoleithWireLayout`. -/
theorem layout_new_em128s_eq
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hvalid : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid)
    (hfit : (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).em128sProofBytes ≤
      Usize.max) :
    let L := VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt
    ∃ out : voleith.params.Layout,
      voleith.params.Layout.new
        voleith.params.Em128s.Insts.Vole_moleVoleithParamsParamSet
        witness_bytes reuse_crt qs_degree = .ok out ∧
      (∃ nm, out.n_mask = .ok nm ∧ nm.val = L.nMask) ∧
      out.corr_bytes.val = L.corrBytes ∧
      out.label_row_offset.val = L.labelRowOffset ∧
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
  exact layout_new_eq _ 11#usize 11#usize 2000#usize 103 htau (by decide) hmaxK hopen rfl
    witness_bytes reuse_crt qs_degree hvalid hrows hfit

/-- Whenever `VoleithWireLayout.Valid` fails, `Layout.new` fails its assertion guard. -/
theorem layout_new_fail_of_not_valid {P : Type*}
    (inst : voleith.params.ParamSet P)
    (witness_bytes : Std.Usize) (reuse_crt : Bool) (qs_degree : Std.Usize)
    (hinv : ¬ (VoleithWireLayout.mk witness_bytes.val qs_degree.val reuse_crt).Valid) :
    voleith.params.Layout.new inst witness_bytes reuse_crt qs_degree =
      .fail .assertionFailure := by
  unfold voleith.params.Layout.new
  by_cases h1 : 2#usize ≤ qs_degree
  · rw [max_qs_degree_eq]
    by_cases h2 : qs_degree ≤ 61#usize
    · have h3 : (decide (¬ reuse_crt = true) || decide (witness_bytes ≥ 16#usize)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        apply hinv
        refine ⟨h1, h2, fun hrc => ?_⟩
        subst hrc
        simp only [not_true_eq_false, decide_false, Bool.false_or, decide_eq_true_eq] at hc
        exact hc
      obtain ⟨i1, hi1, hi1v, _⟩ := of_spec (UScalar.sub_spec (x := qs_degree) (y := 1#usize)
        (by change 1 ≤ qs_degree.val; have : 2 ≤ qs_degree.val := h1; omega))
      obtain ⟨nm, hnm, _⟩ := of_spec (UScalar.add_spec (x := i1) (y := 4#usize)
        (by
          have := uscalar_max_usize_ge; have : qs_degree.val ≤ 61 := h2
          change i1.val + 4 ≤ UScalar.max .Usize; omega))
      have hcrt : voleith.params.crt_num_masks qs_degree = .ok nm := by
        simp only [voleith.params.crt_num_masks, voleith.params.VOLE_CHECK_MASKS, hi1, hnm, bind_ok]
      simp only [massert, h1, h2, hcrt, h3, Bool.false_eq_true, ↓reduceIte, bind_ok, bind_fail]
    · simp only [massert, h1, h2, ↓reduceIte, bind_ok, bind_fail]
  · simp only [massert, h1, ↓reduceIte, bind_fail]

/-- `blind_sign.PROOF_BYTES` equals `5579` and `blind_sign.SIGNATURE_BYTES` equals
`pomfritSigBytes = 5611`. -/
theorem blind_sign_proof_and_signature_bytes_eq :
    blind_sign.PROOF_BYTES = .ok 5579#usize ∧
      blind_sign.SIGNATURE_BYTES = .ok 5611#usize ∧
      (5611#usize).val = pomfritSigBytes := by
  obtain ⟨out, hout, _, _, _, _, hpb⟩ :=
    layout_new_em128f_eq 164#usize false 2#usize (by decide)
      (by
        have hmax := usize_max_ge_u32
        have hval : (VoleithWireLayout.mk 164 2 false).em128fProofBytes = 5579 := by decide
        change (VoleithWireLayout.mk 164 2 false).em128fProofBytes ≤ Usize.max
        omega)
  have hpb_val : out.proof_bytes = 5579#usize := by
    apply UScalar.eq_of_val_eq
    exact hpb
  have hlayout : blind_sign.PROOF_LAYOUT = .ok out := by
    rw [blind_sign.PROOF_LAYOUT, blind_sign_witness_bytes_eq.1, bind_ok, voleith.layout]
    dsimp only [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f]
    rw [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.REUSE_CRT_WITNESS,
      blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.QS_DEGREE, bind_ok, bind_ok]
    exact hout
  have hproof : blind_sign.PROOF_BYTES = .ok 5579#usize := by
    rw [blind_sign.PROOF_BYTES, hlayout, bind_ok, hpb_val]
  have hsig : blind_sign.SIGNATURE_BYTES = .ok 5611#usize := by
    rw [blind_sign.SIGNATURE_BYTES, blind_sign.SIG_OFF_REFRESHER, blind_sign.SIG_OFF_PROOF,
      hproof, bind_ok, usize_add_eq 0#usize 5579#usize 5579#usize rfl, bind_ok,
      blind_sign.REFRESHER_BYTES]
    exact usize_add_eq 5579#usize 32#usize 5611#usize rfl
  exact ⟨hproof, hsig, pomfritSigBytes_eq.symm⟩

/-- Concrete `Em128f` wire-size corollaries for `ACT` (`Small` = `13637` B, `Fast` = `17472` B)
and 64-Anchor `IHAT` (`Small` = `12719` B, `Fast` = `16554` B). -/
theorem concrete_voleith_proof_bytes_eq :
    (∃ l, voleith.params.Layout.new
      voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet 556#usize true 32#usize = .ok l ∧
      l.proof_bytes.val = 13637) ∧
    (∃ l, voleith.params.Layout.new
      voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet 856#usize true 9#usize = .ok l ∧
      l.proof_bytes.val = 17472) ∧
    (∃ l, voleith.params.Layout.new
      voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet 502#usize true 32#usize = .ok l ∧
      l.proof_bytes.val = 12719) ∧
    (∃ l, voleith.params.Layout.new
      voleith.params.Em128f.Insts.Vole_moleVoleithParamsParamSet 802#usize true 9#usize = .ok l ∧
      l.proof_bytes.val = 16554) := by
  have hmax := usize_max_ge_u32
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, _, _, _, _, hp⟩ := layout_new_em128f_eq 556#usize true 32#usize (by decide)
      (by have : (VoleithWireLayout.mk 556 32 true).em128fProofBytes = 13637 :=
            actSpendProofBytes_small
          change (VoleithWireLayout.mk 556 32 true).em128fProofBytes ≤ Usize.max; omega)
    exact ⟨l, hl, hp.trans actSpendProofBytes_small⟩
  · obtain ⟨l, hl, _, _, _, _, hp⟩ := layout_new_em128f_eq 856#usize true 9#usize (by decide)
      (by have : (VoleithWireLayout.mk 856 9 true).em128fProofBytes = 17472 :=
            actSpendProofBytes_fast
          change (VoleithWireLayout.mk 856 9 true).em128fProofBytes ≤ Usize.max; omega)
    exact ⟨l, hl, hp.trans actSpendProofBytes_fast⟩
  · obtain ⟨l, hl, _, _, _, _, hp⟩ := layout_new_em128f_eq 502#usize true 32#usize (by decide)
      (by have : (VoleithWireLayout.mk 502 32 true).em128fProofBytes = 12719 :=
            ihatRedeemProofBytes_64_small
          change (VoleithWireLayout.mk 502 32 true).em128fProofBytes ≤ Usize.max; omega)
    exact ⟨l, hl, hp.trans ihatRedeemProofBytes_64_small⟩
  · obtain ⟨l, hl, _, _, _, _, hp⟩ := layout_new_em128f_eq 802#usize true 9#usize (by decide)
      (by have : (VoleithWireLayout.mk 802 9 true).em128fProofBytes = 16554 :=
            ihatRedeemProofBytes_64_fast
          change (VoleithWireLayout.mk 802 9 true).em128fProofBytes ≤ Usize.max; omega)
    exact ⟨l, hl, hp.trans ihatRedeemProofBytes_64_fast⟩

end VoleMoleRefinement
