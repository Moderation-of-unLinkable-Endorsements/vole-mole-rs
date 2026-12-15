/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Layout
public import VoleMoleRefinement.KeccakPlain
public import VoleMoleRefinement.KeccakCircuit
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32.Scheme

/-!
# End-to-end protocol refinement for `VOLE-ACT` and `VOLE-IHAT`

Capstone refinement module connecting the Aeneas-extracted Rust primitives and PR #45 proof-free
issuance protocol (`VoleMoleRust` and `VoleMoleRustPR45`) directly to the concrete `CslibFrontier`
specifications (`VoleAct.Scheme` and `VoleIhatD32.Scheme`) instantiated at
`keccakP800Perm keccakRC`:

* **Prefix extraction**: `ihat_prefix_eq` (`vole_mole.ihat.prefix`).
* **ACT / IHAT `KP800` primitives**: `act_commit_eq`, `act_tag_eq` (2-arg PR #46),
  `pr45_act_commit_eq`, `pr45_act_tag_eq` (4-arg PR #45), `ihat_commit_eq`, `ihat_derive_eq`.
* **PR #45 proof-free ACT issuance**: `pr45_issue_request_with_seed_spec`,
  `pr45_issue_response_spec`, `pr45_finalize_issue_spec`, `pr45_finalize_issue_ok_iff`, and
  `pr45_issue_roundtrip`.
* **Prover ↔ circuit ↔ plain `Keccak-p[800, 12]` consistency**: `qs_keccak_matches_keccak_p800`
  combining `encode_committed_states_eq`, `qs_keccak_iff`, and `keccak_p800_eq`.
* **Direct `ActConfig` / `IhatConfig` bridges**: `rust_act_primitives_eq_voleActConfig` and
  `rust_ihat_primitives_eq_voleIhatConfig`, linking the extracted Rust primitives directly to the
  `mint.com`, `mint.tag`, and `deriveNf` fields of `voleActConfig` and `voleIhatConfig`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.MintPresent
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.VoleAct
open Cslib.Crypto.AnonymousToken.VoleIhatD32
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm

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
    vole_mole.circuit.keccak800.keccak_p800 (fixedBytesToArray 100#usize b) =
      .ok (fixedBytesToArray 100#usize (keccakP800Perm keccakRC b)) := by
  obtain ⟨out, hok, hfb⟩ := keccak_p800_eq (fixedBytesToArray 100#usize b)
  rw [arrayToFixedBytes_fixedBytesToArray] at hfb
  have hout : out = fixedBytesToArray 100#usize (keccakP800Perm keccakRC b) := by
    change out = fixedBytesToArray 100#usize (keccakP800Bytes keccakRC b)
    rw [← hfb, fixedBytesToArray_arrayToFixedBytes]
  exact hok.trans (congrArg Result.ok hout)

private lemma kp800StateSplitEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 32 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 32 ≤ 100)⟩) =
      (kp800StateSplitEquiv s).1 := by
  rw [← kp800PrefixEquiv_32_eq]
  funext i; rfl

private lemma uovTargetOutputEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 45 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 45 ≤ 100)⟩) =
      (uovTargetOutputEquiv s).1 := by
  funext i; rfl

private lemma ihatDeriveOutputEquiv_fst_eq (s : FixedBytes 100) :
    (fun i : Fin 24 => s ⟨i.val, lt_of_lt_of_le i.isLt (by decide : 24 ≤ 100)⟩) =
      (ihatDeriveOutputEquiv s).1 := by
  funext i; rfl

/-! ### 1–7. `KP800` primitive refinement (`prefix`, `commit`, `tag`, `derive`) -/

/-- `vole_mole.ihat.prefix K s` succeeds for every `K.val ≤ 100` and returns the leading `K` bytes
of the 100-byte state `s`. -/
theorem ihat_prefix_eq (K : Std.Usize) (s : Aeneas.Std.Array Std.U8 100#usize)
    (hK : K.val ≤ 100) :
    vole_mole.ihat.prefix K s =
      .ok (fixedBytesToArray K
        (fun i => arrayToFixedBytes s ⟨i.val, lt_of_lt_of_le i.isLt hK⟩)) := by
  unfold vole_mole.ihat.prefix
  exact array_prefix_eq K s hK

/-- `vole_mole.act.commit` always succeeds and computes `kp800ActCom (keccakP800Perm keccakRC)`. -/
theorem act_commit_eq
    (nf : Aeneas.Std.Array Std.U8 24#usize) (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    (t : Std.U64) (r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole.act.commit nf ctx_iss t r =
      .ok (fixedBytesToArray 32#usize
        (kp800ActCom (keccakP800Perm keccakRC)
          { nfSec := arrayToFixedBytes nf, ctxIss := arrayToFixedBytes ctx_iss, credit := t.val }
          (arrayToFixedBytes r))) := by
  unfold vole_mole.act.commit
  rw [act_com_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    vole_mole.act.COMMITMENT_BYTES]
  refine (ihat_prefix_eq 32#usize _ (by decide)).trans ?_
  rw [arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800ActCom, u64ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 32#usize) (kp800StateSplitEquiv_fst_eq _)

/-- Two-argument PR #46 `vole_mole.act.tag` always succeeds and computes
`kp800ActTag2 (keccakP800Perm keccakRC)`. -/
theorem act_tag_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (x : Std.U64) :
    vole_mole.act.tag c x =
      .ok (fixedBytesToArray 45#usize
        (kp800ActTag2 (keccakP800Perm keccakRC) (arrayToFixedBytes c)
          { isInit := false, delta := x.val, ctxIss := (0 : FixedBytes 16) })) := by
  unfold vole_mole.act.tag
  rw [act_tag_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok, uov.M, bind_ok]
  refine (ihat_prefix_eq 45#usize _ (by decide)).trans ?_
  rw [arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800ActTag2, u64ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 45#usize) (uovTargetOutputEquiv_fst_eq _)

/-- PR #45 `vole_mole_pr45.act.commit` always succeeds and computes the exact same
`kp800ActCom (keccakP800Perm keccakRC)` as `vole_mole.act.commit`. -/
theorem pr45_act_commit_eq
    (nf : Aeneas.Std.Array Std.U8 24#usize) (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    (t : Std.U64) (r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole_pr45.act.commit nf ctx_iss t r =
      .ok (fixedBytesToArray 32#usize
        (kp800ActCom (keccakP800Perm keccakRC)
          { nfSec := arrayToFixedBytes nf, ctxIss := arrayToFixedBytes ctx_iss, credit := t.val }
          (arrayToFixedBytes r))) := by
  unfold vole_mole_pr45.act.commit
  rw [pr45_act_com_state_eq, bind_ok, circuit.keccak800.keccak_p800,
    keccak_p800_fixedBytes_eq, bind_ok, vole_mole_pr45.act.COMMITMENT_BYTES]
  refine (ihat_prefix_eq 32#usize _ (by decide)).trans ?_
  rw [arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800ActCom, u64ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 32#usize) (kp800StateSplitEquiv_fst_eq _)

/-- Four-argument PR #45 `vole_mole_pr45.act.tag` always succeeds and computes
`kp800ActTag4 (keccakP800Perm keccakRC)`. -/
theorem pr45_act_tag_eq
    (c : Aeneas.Std.Array Std.U8 32#usize) (is_init : Bool) (x : Std.U64)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole_pr45.act.tag c is_init x ctx_iss =
      .ok (fixedBytesToArray 45#usize
        (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes c)
          { isInit := is_init, delta := x.val, ctxIss := arrayToFixedBytes ctx_iss })) := by
  unfold vole_mole_pr45.act.tag
  rw [pr45_act_tag_state_eq, bind_ok, circuit.keccak800.keccak_p800,
    keccak_p800_fixedBytes_eq, bind_ok, uov.M, bind_ok]
  refine (ihat_prefix_eq 45#usize _ (by decide)).trans ?_
  rw [arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800ActTag4, kp800ActTag4OfInput, toActTagInput,
    u64ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 45#usize) (uovTargetOutputEquiv_fst_eq _)

/-- `vole_mole.ihat.commit` always succeeds and computes
`kp800IhatCom (keccakP800Perm keccakRC)`. -/
theorem ihat_commit_eq
    (nf_key ctx_iss r : Aeneas.Std.Array Std.U8 16#usize) :
    vole_mole.ihat.commit nf_key ctx_iss r =
      .ok (fixedBytesToArray 45#usize
        (kp800IhatCom (keccakP800Perm keccakRC)
          { nfKey := arrayToFixedBytes nf_key, ctxIss := arrayToFixedBytes ctx_iss }
          (arrayToFixedBytes r))) := by
  unfold vole_mole.ihat.commit
  rw [ihat_com_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    ihat_prefix_eq 45#usize _ (by decide), arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800IhatCom, kp800IhatComOfInput]
  exact congrArg (fixedBytesToArray 45#usize) (uovTargetOutputEquiv_fst_eq _)

/-- `vole_mole.ihat.derive` always succeeds and computes
`kp800IhatDerive (keccakP800Perm keccakRC)`. -/
theorem ihat_derive_eq
    (nf_key ctx_red : Aeneas.Std.Array Std.U8 16#usize) (show_index : Std.U16) :
    vole_mole.ihat.derive nf_key ctx_red show_index =
      .ok (fixedBytesToArray 24#usize
        (kp800IhatDerive (keccakP800Perm keccakRC)
          (arrayToFixedBytes nf_key) (arrayToFixedBytes ctx_red) show_index.val)) := by
  unfold vole_mole.ihat.derive
  rw [ihat_derive_state_eq, bind_ok, keccak_p800_fixedBytes_eq, bind_ok,
    ihat_prefix_eq 24#usize _ (by decide), arrayToFixedBytes_fixedBytesToArray]
  simp only [Result.ok.injEq, kp800IhatDerive, kp800IhatDeriveBytes, u16ToFixedBytesLE]
  exact congrArg (fixedBytesToArray 24#usize) (ihatDeriveOutputEquiv_fst_eq _)

/-! ### Private helpers for PR #45 proof-free ACT issuance -/

private lemma array_index_usize_ok {N : Std.Usize} (a : Aeneas.Std.Array Std.U8 N)
    (i : Std.Usize) (hi : i.val < N.val) :
    Aeneas.Std.Array.index_usize a i = .ok (a.val[i.val]'(a.property.symm ▸ hi)) := by
  have hi' : i.val < a.val.length := a.property.symm ▸ hi
  obtain ⟨x, hx, rfl⟩ := of_spec (Aeneas.Std.Array.index_usize_spec a i hi')
  exact hx

private lemma pr45_issue_seed_dst_eq :
    vole_mole_pr45.act.ISSUE_SEED_DST =
      .ok (Aeneas.Std.Array.make 7#usize
        [114#u8, 97#u8, 116#u8, 97#u8, 0#u8, 115#u8, 48#u8]) := by
  rw [vole_mole_pr45.act.ISSUE_SEED_DST, vole_mole_pr45.act.VERSION]
  unfold vole_mole_pr45.voleith.make_dst
  rw [array_index_usize_ok _ 0#usize (by decide), bind_ok,
    array_index_usize_ok _ 1#usize (by decide), bind_ok,
    array_index_usize_ok _ 2#usize (by decide), bind_ok,
    array_index_usize_ok _ 3#usize (by decide), bind_ok]
  rfl

private lemma pr45_expand_issue_seed_ok (seed : Aeneas.Std.Array Std.U8 32#usize) :
    ∃ (nf : Aeneas.Std.Array Std.U8 24#usize) (r : Aeneas.Std.Array Std.U8 16#usize),
      vole_mole_pr45.act.expand_issue_seed seed = .ok (nf, r) := by
  unfold vole_mole_pr45.act.expand_issue_seed
  rw [voleith.hash.Shake.new, bind_ok, pr45_issue_seed_dst_eq, bind_ok]
  simp only [lift, voleith.hash.Shake.update, voleith.hash.Shake.squeeze,
    Aeneas.Std.Array.to_slice_mut, bind_ok]
  exact ⟨_, _, rfl⟩

private lemma pr45_issue_response_bytes_eq :
    vole_mole_pr45.act.ISSUE_RESPONSE_BYTES = .ok 127#usize := by
  rw [vole_mole_pr45.act.ISSUE_RESPONSE_BYTES, uov.N, bind_ok, vole_mole_pr45.act.CREDIT_BYTES]
  exact usize_add_eq 8#usize 119#usize 127#usize rfl

private lemma pack_response_spec (tb : Aeneas.Std.Array Std.U8 8#usize)
    (sig : Aeneas.Std.Array Std.U8 119#usize) :
    (do
      let response := Aeneas.Std.Array.repeat 127#usize 0#u8
      let (s, back0) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) response { «end» := 8#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s tb.to_slice
      let response1 := back0 s2
      let (s3, back1) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) response1 { start := 8#usize }
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 sig.to_slice
      (Result.ok (core.result.Result.Ok (back1 s5)) :
        Result (core.result.Result (Aeneas.Std.Array Std.U8 127#usize)
          vole_mole_pr45.act.Error))) ⦃ r =>
      ∃ resp, r = core.result.Result.Ok resp ∧ resp.val = tb.val ++ sig.val ⦄ := by
  have htb_len : tb.val.length = 8 := tb.property
  have hsig_len : sig.val.length = 119 := sig.property
  step as ⟨s, back0, _, hs_len, hback0⟩
  have hlen0 : s.len = tb.to_slice.len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, Aeneas.Std.Array.val_to_slice, htb_len]
    exact hs_len
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, _, hback1⟩
  have hlen1 : s3.len = sig.to_slice.len := by
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, hs3, List.length_drop,
      Aeneas.Std.Array.val_to_slice, (back0 s2).property, hsig_len]
    rfl
  step as ⟨s5, hs5⟩
  refine ⟨back1 s5, rfl, ?_⟩
  have h1 : (back0 s2).val = tb.val ++ List.replicate 119 0#u8 := by
    simp only [hback0, hs2, Aeneas.Std.Array.val_to_slice, Aeneas.Std.Array.repeat_val,
      show (127#usize).val = 127 from rfl, List.setSlice!, List.take_zero, List.nil_append,
      List.length_replicate, Nat.sub_zero, htb_len, show min 8 127 = 8 from rfl,
      List.take_of_length_le htb_len.le, Nat.zero_add, List.drop_replicate,
      show 127 - 8 = 119 from rfl]
  have hdrop_nil : (tb.val ++ List.replicate 119 0#u8).drop (8 + 119) = [] :=
    List.drop_eq_nil_of_le (by
      simp only [List.length_append, htb_len, List.length_replicate, le_refl])
  simp only [hback1, hs5, Aeneas.Std.Array.val_to_slice, h1, List.setSlice!,
    List.length_append, htb_len, List.length_replicate, hsig_len,
    show 8 + 119 - 8 = 119 from rfl, show min 119 119 = 119 from rfl,
    List.take_left' htb_len, List.take_of_length_le hsig_len.le, hdrop_nil, List.append_nil]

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

/-! ### 8–11. PR #45 proof-free `VOLE-ACT` issuance refinement -/

/-- `vole_mole_pr45.act.issue.issue_request_with_seed` always succeeds and returns a pending token
`pt` and proof-free 32-byte request `req` whose payload equals `pt.c`, the exact `kp800ActCom`
commitment to `(pt.nf, ctx_iss, 0)` under opening `pt.r`. -/
theorem pr45_issue_request_with_seed_spec
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize) (seed : Aeneas.Std.Array Std.U8 32#usize) :
    ∃ (pt : vole_mole_pr45.act.PendingToken) (req : alloc.vec.Vec Std.U8),
      vole_mole_pr45.act.issue.issue_request_with_seed ctx_iss seed = .ok (pt, req) ∧
      vole_mole_pr45.act.expand_issue_seed seed = .ok (pt.nf, pt.r) ∧
      pt.ctx_iss = ctx_iss ∧
      pt.c = fixedBytesToArray 32#usize
        (kp800ActCom (keccakP800Perm keccakRC)
          { nfSec := arrayToFixedBytes pt.nf, ctxIss := arrayToFixedBytes ctx_iss, credit := 0 }
          (arrayToFixedBytes pt.r)) ∧
      req.val = pt.c.val ∧
      req.val.length = 32 := by
  obtain ⟨nf, r, hexp⟩ := pr45_expand_issue_seed_ok seed
  let c := fixedBytesToArray 32#usize
    (kp800ActCom (keccakP800Perm keccakRC)
      { nfSec := arrayToFixedBytes nf, ctxIss := arrayToFixedBytes ctx_iss, credit := 0 }
      (arrayToFixedBytes r))
  have hcom : vole_mole_pr45.act.commit nf ctx_iss 0#u64 r = .ok c :=
    pr45_act_commit_eq nf ctx_iss 0#u64 r
  obtain ⟨v, hv, hvs⟩ := of_spec
    (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 c.to_slice (fun _ _ => rfl))
  have hv_val : v.val = c.val := by
    change v.slice.val = c.val
    rw [← hvs, Aeneas.Std.Array.val_to_slice]
  refine ⟨{ nf, r, ctx_iss, c }, v, ?_, hexp, rfl, rfl, hv_val, hv_val ▸ c.property⟩
  unfold vole_mole_pr45.act.issue.issue_request_with_seed
  simp only [hexp, bind_ok, uncurry_apply_pair, hcom, lift, hv]

/-- Exact characterization of `vole_mole_pr45.act.issue.issue_response`:
* returns `.ok (.Err .InvalidRequest)` whenever `req.val.length ≠ 32`;
* when `req.val.length = 32`, invokes `sk.sk.signFn sk.pk` on the exact 4-argument
  `kp800ActTag4` target with `isInit = true`, `delta = t_init.val`, and `ctxIss = ctx_iss`,
  returning `.ok (.Err .SigningFailed)` on `.Err _` and `.ok (.Ok resp)` with
  `resp[0..8] = t_init.to_le_bytes` and `resp[8..127] = sig` on `.Ok sig`. -/
theorem pr45_issue_response_spec
    (sk : vole_mole_pr45.act.SecretKey) (req : Slice Std.U8)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize) (t_init : Std.U64) :
    (req.val.length ≠ 32 →
      vole_mole_pr45.act.issue.issue_response sk req ctx_iss t_init =
        .ok (.Err .InvalidRequest)) ∧
    (∀ hlen : req.val.length = 32,
      let c : Aeneas.Std.Array Std.U8 32#usize := Aeneas.Std.Array.make 32#usize req.val hlen
      let tgt : Aeneas.Std.Array Std.U8 45#usize := fixedBytesToArray 45#usize
        (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes c)
          { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes ctx_iss })
      (∀ e, sk.sk.signFn sk.pk tgt = .Err e →
        vole_mole_pr45.act.issue.issue_response sk req ctx_iss t_init =
          .ok (.Err .SigningFailed)) ∧
      (∀ sig, sk.sk.signFn sk.pk tgt = .Ok sig →
        ∃ resp : Aeneas.Std.Array Std.U8 127#usize,
          vole_mole_pr45.act.issue.issue_response sk req ctx_iss t_init = .ok (.Ok resp) ∧
          resp.val = (core.num.U64.to_le_bytes t_init).val ++ sig.val ∧
          resp.val.take 8 = (core.num.U64.to_le_bytes t_init).val ∧
          resp.val.drop 8 = sig.val)) := by
  constructor
  · intro hne
    have hne' : ¬ req.length = (32#usize).val := hne
    unfold vole_mole_pr45.act.issue.issue_response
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
      unfold vole_mole_pr45.act.issue.issue_response
      simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq]
      rw [pr45_act_tag_eq, bind_ok]
      unfold vole_mole_pr45.act.SecretKey.derive_preimage uov.SecretKey.derive_preimage
      open vole_mole_pr45.act.issue.issue_response.closure.Insts in
      simp only [bind_ok, bind_tc_ok, herr, core.result.Result.map_err_err,
        CoreOpsFunctionFnOnceTupleErrorError,
        CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · intro sig hok
      obtain ⟨_, hpack, resp, rfl, hval⟩ :=
        of_spec (pack_response_spec (core.num.U64.to_le_bytes t_init) sig)
      have htb_len : (core.num.U64.to_le_bytes t_init).val.length = 8 :=
        (core.num.U64.to_le_bytes t_init).property
      refine ⟨resp, ?_, hval, ?_, ?_⟩
      · unfold vole_mole_pr45.act.issue.issue_response
        simp only [core.array.TryFromArrayCopySlice.try_from, hlen', ↓reduceDIte, bind_ok, hc_eq]
        rw [pr45_act_tag_eq, bind_ok]
        unfold vole_mole_pr45.act.SecretKey.derive_preimage uov.SecretKey.derive_preimage
        simp only [bind_ok, hok, core.result.Result.map_err_ok,
          core.result.Result.Insts.CoreOpsTry.branch, vole_mole_pr45.act.CREDIT_BYTES, lift]
        exact hpack
      · rw [hval, List.take_left' htb_len]
      · rw [hval, List.drop_left' htb_len]

/-- Exact characterization of `vole_mole_pr45.act.issue.PendingToken.finalize_issue`:
* returns `.ok (.Err .InvalidResponse)` when `resp.val.length ≠ 127`;
* when `resp.val.length = 127`, decodes `t_init = u64::from_le_bytes(resp[0..8])` and
  `sig = resp[8..127]`, returning `.ok (.Ok { nf := pt.nf, t := 0, r := pt.r, x := t_init,
  is_init := true, s := sig })` if `pk.evalFn sig` equals the 4-argument `kp800ActTag4` target,
  and `.ok (.Err .InvalidResponse)` otherwise. -/
theorem pr45_finalize_issue_spec
    (pt : vole_mole_pr45.act.PendingToken) (pk : vole_mole_pr45.act.PublicKey)
    (resp : Slice Std.U8) :
    (resp.val.length ≠ 127 →
      vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp =
        .ok (.Err .InvalidResponse)) ∧
    (∀ hlen : resp.val.length = 127,
      let t_init := core.num.U64.from_le_bytes
        (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
          (by rw [List.length_take, hlen]; rfl))
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 8)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
          { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes pt.ctx_iss })
      (pk.evalFn sig = tgt →
        vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp =
          .ok (.Ok { nf := pt.nf, t := 0#u64, r := pt.r, x := t_init,
                     is_init := true, s := sig })) ∧
      (pk.evalFn sig ≠ tgt →
        vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp =
          .ok (.Err .InvalidResponse))) := by
  constructor
  · intro hne
    unfold vole_mole_pr45.act.issue.PendingToken.finalize_issue
    rw [pr45_issue_response_bytes_eq, bind_ok]
    have hbne : (Slice.len resp != 127#usize) = true := by
      rw [bne_iff_ne]
      intro heq
      have hv := congrArg UScalar.val heq
      simp only [Slice.len_val, Slice.length] at hv
      exact hne hv
    simp only [hbne, ↓reduceIte]
  · intro hlen
    dsimp only
    have hbeq : (Slice.len resp != 127#usize) = false := by
      have heq : Slice.len resp = 127#usize := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val, Slice.length, hlen]; rfl
      simp only [heq, bne_self_eq_false]
    have htake_idx := slice_index_to_eq 8#usize resp (by change 8 ≤ resp.val.length; omega)
    have hdrop_idx := slice_index_from_eq 8#usize resp (by change 8 ≤ resp.val.length; omega)
    have htake_len : (Slice.from (resp.val.take (8#usize).val) (by
        rw [List.length_take]; have := resp.property; omega)).val.length = (8#usize).val := by
      rw [Slice.from_val, List.length_take, hlen]; rfl
    have hdrop_len : (Slice.from (resp.val.drop (8#usize).val) (by
        rw [List.length_drop]; have := resp.property; omega)).val.length = (119#usize).val := by
      rw [Slice.from_val, List.length_drop, hlen]; rfl
    have hreduce :
        vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp =
          let t_init := core.num.U64.from_le_bytes
            (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
              (by rw [List.length_take, hlen]; rfl))
          let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 8)
            (by rw [List.length_drop, hlen]; rfl)
          let tgt := fixedBytesToArray 45#usize
            (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
              { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes pt.ctx_iss })
          if decide (pk.evalFn sig ≠ tgt) then
            .ok (.Err .InvalidResponse)
          else
            .ok (.Ok { nf := pt.nf, t := 0#u64, r := pt.r, x := t_init,
                       is_init := true, s := sig }) := by
      unfold vole_mole_pr45.act.issue.PendingToken.finalize_issue
      rw [pr45_issue_response_bytes_eq, bind_ok, hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, vole_mole_pr45.act.CREDIT_BYTES]
      rw [htake_idx, bind_ok, try_from_slice_ok 8#usize _ htake_len, bind_ok]
      simp only [core.result.Result.unwrap, lift, bind_ok, Slice.from_val]
      rw [hdrop_idx, bind_ok, try_from_slice_ok 119#usize _ hdrop_len, bind_ok]
      simp only [bind_ok, Slice.from_val,
        vole_mole_pr45.act.PublicKey.uov, uov.PublicKey.eval]
      rw [pr45_act_tag_eq, bind_ok, partialEqArray_u8_ne_eq, bind_ok]
      rfl
    refine ⟨fun heq => ?_, fun hne => ?_⟩
    · rw [hreduce]; dsimp only
      simp only [ne_eq, heq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    · rw [hreduce]; dsimp only
      simp only [decide_eq_true hne, ↓reduceIte]

/-- If-and-only-if acceptance form of `pr45_finalize_issue_spec`. -/
theorem pr45_finalize_issue_ok_iff
    (pt : vole_mole_pr45.act.PendingToken) (pk : vole_mole_pr45.act.PublicKey)
    (resp : Slice Std.U8) (tok : vole_mole_pr45.act.Token) :
    vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp = .ok (.Ok tok) ↔
      ∃ hlen : resp.val.length = 127,
        let t_init := core.num.U64.from_le_bytes
          (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
            (by rw [List.length_take, hlen]; rfl))
        let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 8)
          (by rw [List.length_drop, hlen]; rfl)
        pk.evalFn sig = fixedBytesToArray 45#usize
          (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
            { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes pt.ctx_iss }) ∧
        tok = { nf := pt.nf, t := 0#u64, r := pt.r, x := t_init,
                is_init := true, s := sig } := by
  obtain ⟨hbad_len, hgood_len⟩ := pr45_finalize_issue_spec pt pk resp
  constructor
  · intro hok
    by_cases hlen : resp.val.length = 127
    · obtain ⟨hacc, hrej⟩ := hgood_len hlen
      refine ⟨hlen, ?_⟩
      let t_init := core.num.U64.from_le_bytes
        (Aeneas.Std.Array.make 8#usize (resp.val.take 8)
          (by rw [List.length_take, hlen]; rfl))
      let sig := Aeneas.Std.Array.make 119#usize (resp.val.drop 8)
        (by rw [List.length_drop, hlen]; rfl)
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
          { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes pt.ctx_iss })
      by_cases hev : pk.evalFn sig = tgt
      · rw [hacc hev] at hok
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
        exact ⟨hev, hok.symm⟩
      · rw [hrej hev, Result.ok.injEq] at hok
        cases hok
    · rw [hbad_len hlen, Result.ok.injEq] at hok
      cases hok
  · rintro ⟨hlen, hev, rfl⟩
    exact (hgood_len hlen).1 hev

/-- Honest PR #45 issuance round-trip (`issue_request_with_seed` → `issue_response` →
`finalize_issue`): `issue_request_with_seed` always succeeds, and whenever the UOV signer produces
a valid preimage `sig` for the resulting 4-argument `kp800ActTag4` target (`sk.sk.signFn sk.pk tgt
= .Ok sig` and `pk.evalFn sig = tgt`), both `issue_response` and `finalize_issue` succeed and
yield a token with `t = 0#u64`, `x = t_init`, `is_init = true`, and matching `kp800ActCom` and
`kp800ActTag4`. -/
theorem pr45_issue_roundtrip
    (sk : vole_mole_pr45.act.SecretKey) (pk : vole_mole_pr45.act.PublicKey)
    (ctx_iss : Aeneas.Std.Array Std.U8 16#usize)
    (seed : Aeneas.Std.Array Std.U8 32#usize) (t_init : Std.U64) :
    ∃ (pt : vole_mole_pr45.act.PendingToken) (req : alloc.vec.Vec Std.U8),
      vole_mole_pr45.act.issue.issue_request_with_seed ctx_iss seed = .ok (pt, req) ∧
      let tgt := fixedBytesToArray 45#usize
        (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
          { isInit := true, delta := t_init.val, ctxIss := arrayToFixedBytes ctx_iss })
      ∀ (sig : Aeneas.Std.Array Std.U8 119#usize),
        sk.sk.signFn sk.pk tgt = .Ok sig →
        pk.evalFn sig = tgt →
        ∃ (resp : Aeneas.Std.Array Std.U8 127#usize) (tok : vole_mole_pr45.act.Token),
          vole_mole_pr45.act.issue.issue_response sk (alloc.vec.Vec.deref req) ctx_iss t_init =
            .ok (.Ok resp) ∧
          vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp.to_slice =
            .ok (.Ok tok) ∧
          tok.nf = pt.nf ∧ tok.r = pt.r ∧ tok.t = 0#u64 ∧ tok.x = t_init ∧
          tok.is_init = true ∧ tok.s = sig ∧
          pt.c = fixedBytesToArray 32#usize
            (kp800ActCom (keccakP800Perm keccakRC)
              { nfSec := arrayToFixedBytes tok.nf, ctxIss := arrayToFixedBytes ctx_iss,
                credit := 0 }
              (arrayToFixedBytes tok.r)) ∧
          pk.evalFn tok.s = tgt := by
  obtain ⟨pt, req, hreq, _, hctx, hc, hreq_val, hreq_len⟩ :=
    pr45_issue_request_with_seed_spec ctx_iss seed
  refine ⟨pt, req, hreq, fun sig hsign heval => ?_⟩
  have hderef_len : (alloc.vec.Vec.deref req).val.length = 32 := by
    simp only [alloc.vec.Vec.deref, Slice.from_val, hreq_len]
  have hc_make :
      Aeneas.Std.Array.make 32#usize (alloc.vec.Vec.deref req).val hderef_len = pt.c := by
    apply Aeneas.Std.Array.ext
    simp only [Aeneas.Std.Array.make_val, alloc.vec.Vec.deref, Slice.from_val, hreq_val]
  have hresp_branch := (pr45_issue_response_spec sk (alloc.vec.Vec.deref req) ctx_iss t_init).2
    hderef_len
  dsimp only at hresp_branch
  rw [hc_make] at hresp_branch
  obtain ⟨resp, hresp_ok, _, hresp_take, hresp_drop⟩ := hresp_branch.2 sig hsign
  have hresp_len : resp.to_slice.val.length = 127 := by
    rw [Aeneas.Std.Array.val_to_slice]; exact resp.property
  have htb_eq :
      Aeneas.Std.Array.make 8#usize (resp.to_slice.val.take 8)
        (by rw [List.length_take, hresp_len]; rfl) = core.num.U64.to_le_bytes t_init := by
    apply Aeneas.Std.Array.ext
    simp only [Aeneas.Std.Array.make_val, Aeneas.Std.Array.val_to_slice, hresp_take]
  have hsig_eq :
      Aeneas.Std.Array.make 119#usize (resp.to_slice.val.drop 8)
        (by rw [List.length_drop, hresp_len]; rfl) = sig := by
    apply Aeneas.Std.Array.ext
    simp only [Aeneas.Std.Array.make_val, Aeneas.Std.Array.val_to_slice, hresp_drop]
  have hfin_branch := (pr45_finalize_issue_spec pt pk resp.to_slice).2 hresp_len
  dsimp only at hfin_branch
  rw [htb_eq, u64_from_le_bytes_to_le_bytes, hsig_eq, hctx] at hfin_branch
  exact ⟨resp, { nf := pt.nf, t := 0#u64, r := pt.r, x := t_init, is_init := true, s := sig },
    hresp_ok, hfin_branch.1 heval, rfl, rfl, rfl, rfl, rfl, rfl, hc, heval⟩

/-! ### 12. End-to-end Rust-prover ↔ Rust-circuit ↔ Rust-plain `Keccak-p[800, 12]` consistency -/

/-- End-to-end consistency of the three Aeneas-extracted `Keccak-p[800, 12]` functions:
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
      vole_mole.circuit.keccak800.encode_committed_states buf inp = .ok buf' ∧
      vole_mole.circuit.keccak800.keccak_p800 inp = .ok plainOut ∧
      ∃ hbuf' : buf'.val.length = buf.val.length,
        ∀ {Q Mac : Type} {inst : vole_mole.voleith.qs.Qs Q Mac}
          (S : QsSemantics inst (ZMod 2)) {q : Q} (_hq : S.inv q)
          (_hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
          (_hdeg : 32 ≤ S.maxDeg)
          (state : Slice (vole_mole.voleith.qs.QsBit Mac 1#usize))
          (hstate : state.val.length = 800)
          (_hinp : listToKState S.bitVal state.val hstate =
            fixedBytes100ToKState (arrayToFixedBytes inp))
          (wit_off n_out : Std.Usize)
          (_hwit : 8 * wit_off.val + 800 ≤ S.witLen)
          (_hbound : 8 * wit_off.val + 799 ≤ Usize.max)
          (hnout : n_out.val ≤ 800),
          ∃ (out : alloc.vec.Vec (vole_mole.voleith.qs.QsBit Mac 32#usize))
            (q' : Q) (newC : List (ZMod 2)),
            vole_mole.circuit.keccak800.qs_keccak inst q state wit_off n_out = .ok (out, q') ∧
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

/-! ### 13. Direct `voleActConfig` and `voleIhatConfig` bridge theorems -/

/-- Direct bridge from the Aeneas-extracted ACT primitives (`vole_mole_pr45.act.commit`,
`vole_mole.act.commit`, and `vole_mole_pr45.act.tag`) to the `mint.com.eval`, `mint.tag`, and
`deriveNf` fields of `voleActConfig (keccakP800Perm keccakRC)`. Consequently, the correctness,
circuit-equivalence, and necessity-ablation theorems in
`CslibFrontier.Crypto.Protocols.AnonymousToken.VoleAct.Scheme` (as well as any downstream
`voleActConfig` / `voleActScheme` security reductions) apply directly to the extracted Rust
primitives. -/
theorem rust_act_primitives_eq_voleActConfig {PK SK Sig SpendProof : Type}
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (spendSys : PresentationSystem (VoleActSpendStmt PK) (VoleActSpendWit Sig) SpendProof)
    (hRel : ∀ stmt wit, spendSys.rel stmt wit ↔
      ActSpendRel (C := voleActCarriers PK SK Sig SpendProof) u64Max true id
        (voleActBlindCom (keccakP800Perm keccakRC)) (kp800ActTag4 (keccakP800Perm keccakRC))
        sig stmt wit) :
    let cfg := voleActConfig (keccakP800Perm keccakRC) sig spendSys hRel
    (∀ nf ctx_iss t r,
      vole_mole_pr45.act.commit nf ctx_iss t r =
        .ok (fixedBytesToArray 32#usize
          (cfg.mint.com.eval
            { nfSec := arrayToFixedBytes nf, ctxIss := arrayToFixedBytes ctx_iss, credit := t.val }
            (arrayToFixedBytes r)))) ∧
    (∀ nf ctx_iss t r,
      vole_mole.act.commit nf ctx_iss t r =
        .ok (fixedBytesToArray 32#usize
          (cfg.mint.com.eval
            { nfSec := arrayToFixedBytes nf, ctxIss := arrayToFixedBytes ctx_iss, credit := t.val }
            (arrayToFixedBytes r)))) ∧
    (∀ c is_init x ctx_iss,
      vole_mole_pr45.act.tag c is_init x ctx_iss =
        .ok (fixedBytesToArray 45#usize
          (cfg.mint.tag (arrayToFixedBytes c)
            { isInit := is_init, delta := x.val, ctxIss := arrayToFixedBytes ctx_iss }))) ∧
    cfg.deriveNf = id ∧ cfg.proofFreeIssue = true :=
  ⟨pr45_act_commit_eq, act_commit_eq, pr45_act_tag_eq, rfl, rfl⟩

/-- Direct bridge from the Aeneas-extracted IHAT primitives (`vole_mole.ihat.commit` and
`vole_mole.ihat.derive`) to the `mint.com.eval`, `mint.tag`, and `deriveNf` fields of
`voleIhatConfig (keccakP800Perm keccakRC)`. Consequently, the correctness and circuit-equivalence
theorems in `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleIhatD32.Scheme` (as well as any
downstream `voleIhatConfig` / `voleIhatScheme` security reductions) apply directly to the extracted
Rust primitives. -/
theorem rust_ihat_primitives_eq_voleIhatConfig {PK SK Sig IssueProof RedeemProof : Type}
    [DecidableEq PK]
    (sig : Signature.Scheme PK SK (FixedBytes 45) Sig)
    (issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit IssueProof)
    (redeemSys : PresentationSystem (VoleIhatRedeemStmt PK) (VoleIhatRedeemWit Sig) RedeemProof)
    (hIssRel : ∀ stmt wit, issueSys.rel stmt wit ↔
      IhatIssueRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        false (voleIhatBlindCom (keccakP800Perm keccakRC)) stmt wit)
    (hRedRel : ∀ stmt wit, redeemSys.rel stmt wit ↔
      IhatRedeemRel (C := voleIhatCarriers PK SK Sig IssueProof RedeemProof)
        (some ihatMaxShows) (some ihatMaxAnchors) (kp800IhatDerive (keccakP800Perm keccakRC))
        (voleIhatBlindCom (keccakP800Perm keccakRC)) (fun c _ => c) sig stmt wit) :
    let cfg := voleIhatConfig (keccakP800Perm keccakRC) sig issueSys redeemSys hIssRel hRedRel
    (∀ nf_key ctx_iss r,
      vole_mole.ihat.commit nf_key ctx_iss r =
        .ok (fixedBytesToArray 45#usize
          (cfg.mint.com.eval
            { nfKey := arrayToFixedBytes nf_key, ctxIss := arrayToFixedBytes ctx_iss }
            (arrayToFixedBytes r)))) ∧
    (∀ c attr, cfg.mint.tag c attr = c) ∧
    (∀ nf_key ctx_red show_index,
      vole_mole.ihat.derive nf_key ctx_red show_index =
        .ok (fixedBytesToArray 24#usize
          (cfg.deriveNf (arrayToFixedBytes nf_key) (arrayToFixedBytes ctx_red)
            show_index.val))) ∧
    cfg.proofFreeIssue = false :=
  ⟨ihat_commit_eq, fun _ _ => rfl, ihat_derive_eq, rfl⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/-- Non-vacuity: PR #45 issuance succeeds end-to-end for a concrete prefix-embedding keypair, and
rejects malformed request/response lengths and failing signers with the expected `act.Error`. -/
private example :
    let pk : uov.PublicKey :=
      { evalFn := fun s => Aeneas.Std.Array.make 45#usize (s.val.take 45) (by
          have hs : s.val.length = 119 := s.property
          rw [List.length_take, hs]; rfl) }
    let goodSk : vole_mole_pr45.act.SecretKey :=
      { pk := pk
        sk := { signFn := fun _ tgt => .Ok (Aeneas.Std.Array.make 119#usize
          (tgt.val ++ List.replicate 74 0#u8) (by
            have ht : tgt.val.length = 45 := tgt.property
            simp only [List.length_append, ht, List.length_replicate]; rfl)) } }
    let failSk : vole_mole_pr45.act.SecretKey :=
      { pk := pk, sk := { signFn := fun _ _ => .Err () } }
    let ctx := Aeneas.Std.Array.repeat 16#usize 0#u8
    let seed := Aeneas.Std.Array.repeat 32#usize 0#u8
    let emptySlice : Slice Std.U8 := Slice.from [] (Nat.zero_le _)
    (∃ pt req resp tok,
      vole_mole_pr45.act.issue.issue_request_with_seed ctx seed = .ok (pt, req) ∧
      vole_mole_pr45.act.issue.issue_response goodSk (alloc.vec.Vec.deref req) ctx 42#u64 =
        .ok (.Ok resp) ∧
      vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk resp.to_slice = .ok (.Ok tok) ∧
      vole_mole_pr45.act.issue.PendingToken.finalize_issue pt pk emptySlice =
        .ok (.Err .InvalidResponse) ∧
      tok.t = 0#u64 ∧ tok.x = 42#u64 ∧ tok.is_init = true) ∧
    vole_mole_pr45.act.issue.issue_response goodSk emptySlice ctx 42#u64 =
      .ok (.Err .InvalidRequest) ∧
    vole_mole_pr45.act.issue.issue_response failSk seed.to_slice ctx 42#u64 =
      .ok (.Err .SigningFailed) ∧
    vole_mole.act.tag seed 42#u64 = vole_mole_pr45.act.tag seed false 42#u64 ctx := by
  intro pk goodSk failSk ctx seed emptySlice
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨pt, req, hreq, hcont⟩ := pr45_issue_roundtrip goodSk pk ctx seed 42#u64
    let tgt := fixedBytesToArray 45#usize
      (kp800ActTag4 (keccakP800Perm keccakRC) (arrayToFixedBytes pt.c)
        { isInit := true, delta := (42#u64).val, ctxIss := arrayToFixedBytes ctx })
    let sig : Aeneas.Std.Array Std.U8 119#usize :=
      Aeneas.Std.Array.make 119#usize (tgt.val ++ List.replicate 74 0#u8) (by
        have ht : tgt.val.length = 45 := tgt.property
        simp only [List.length_append, ht, List.length_replicate]; rfl)
    have heval : pk.evalFn sig = tgt := by
      apply Aeneas.Std.Array.ext
      have ht : tgt.val.length = 45 := tgt.property
      simp only [pk, sig, Aeneas.Std.Array.make_val, List.take_left' ht]
    obtain ⟨resp, tok, hresp, hfin, _, _, ht0, hx, hinit, _, _, _⟩ := hcont sig rfl heval
    have hbad_resp := (pr45_finalize_issue_spec pt pk emptySlice).1 (by
      simp only [emptySlice, Slice.from_val, List.length_nil]; decide)
    exact ⟨pt, req, resp, tok, hreq, hresp, hfin, hbad_resp, ht0, hx, hinit⟩
  · exact (pr45_issue_response_spec goodSk emptySlice ctx 42#u64).1 (by
      simp only [emptySlice, Slice.from_val, List.length_nil]; decide)
  · have hlen : seed.to_slice.val.length = 32 := by
      rw [Aeneas.Std.Array.val_to_slice]; exact seed.property
    exact ((pr45_issue_response_spec failSk seed.to_slice ctx 42#u64).2 hlen).1 () rfl
  · rw [act_tag_eq, pr45_act_tag_eq, kp800ActTag2_eq_kp800ActTag4]
    have hctx : arrayToFixedBytes ctx = (0 : FixedBytes 16) := by
      funext i
      simp only [ctx, arrayToFixedBytes_apply, Aeneas.Std.Array.repeat_val,
        List.getElem_replicate]
      rfl
    rw [hctx]

/-- Non-vacuity: `rust_act_primitives_eq_voleActConfig` and `rust_ihat_primitives_eq_voleIhatConfig`
are inhabited with the concrete `VoleActSpendCircuit`, `VoleIhatIssueCircuit`, and
`VoleIhatRedeemCircuit` relations at `keccakRC`. -/
private example :
    let sig : Signature.Scheme Unit Unit (FixedBytes 45) Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
    let spendSys : PresentationSystem (VoleActSpendStmt Unit) (VoleActSpendWit Unit) Unit :=
      { rel := fun stmt wit => ∃ aux, VoleActSpendCircuit keccakRC sig stmt wit aux
        prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
    let issueSys : PresentationSystem VoleIhatIssueStmt VoleIhatIssueWit Unit :=
      { rel := fun stmt wit => ∃ s7, VoleIhatIssueCircuit keccakRC stmt wit s7
        prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
    let redeemSys : PresentationSystem (VoleIhatRedeemStmt Unit) (VoleIhatRedeemWit Unit) Unit :=
      { rel := fun stmt wit => ∃ aux, VoleIhatRedeemCircuit keccakRC sig stmt wit aux
        prove := fun _ _ => pure (), verify := fun _ _ => true, simProve := fun _ => pure () }
    (voleActConfig (keccakP800Perm keccakRC) sig spendSys
      (voleActSpendCircuit_iff keccakRC sig)).proofFreeIssue = true ∧
    (voleIhatConfig (keccakP800Perm keccakRC) sig issueSys redeemSys
      (voleIhatIssueCircuit_iff keccakRC)
      (voleIhatRedeemCircuit_iff keccakRC sig)).proofFreeIssue = false := by
  intro sig spendSys issueSys redeemSys
  obtain ⟨_, _, _, _, hActPF⟩ := rust_act_primitives_eq_voleActConfig sig spendSys
    (voleActSpendCircuit_iff keccakRC sig)
  obtain ⟨_, _, _, hIhatPF⟩ := rust_ihat_primitives_eq_voleIhatConfig sig issueSys redeemSys
    (voleIhatIssueCircuit_iff keccakRC) (voleIhatRedeemCircuit_iff keccakRC sig)
  exact ⟨hActPF, hIhatPF⟩

end VoleMoleRefinement
