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
# Refinement of `VOLE-ACT` and `VOLE-IHAT` algebraic circuit gadgets

Proves panic-freedom, QuickSilver degree compliance, and exact semantic equivalence between the
Aeneas-extracted Rust circuit builders in `VoleMoleRust` and
`CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.VoleMoleCircuits`:

1. **Shared circuit helpers (`src/circuit/mod.rs`)**: `add_bit_constraints_spec`,
   `add_output_constraints_spec`.
2. **Ripple-carry 64-bit balance adder (`src/act/spend.rs`)**: `carries_eq_rippleCarries` and
   `add_balances_spec` (matching `rippleSumBits` and `rippleCarryConstraints` in
   `Circuits.VoleMoleCircuits`).
3. **Degree-9 `eq_hi` 16-bit strict range check (`src/ihat/redeem.rs`)**: `cmp_pair_spec`,
   `add_range_constraints_spec`, and `add_range_constraints_iff` (exact `show_index < max_shows`
   over `u16`).
4. **One-hot Anchor selector (`src/ihat/mod.rs`)**: `selector_bytes_spec`, `encode_selector_spec`,
   `add_selector_constraints_spec`, and `add_selector_constraints_iff` (exact one-hot uniqueness
   over any characteristic-2 integral domain `F`).
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto
open Cslib.Crypto.AnonymousToken.Circuits.VoleMoleCircuits
open vole_mole

/-! ### Private scalar, range, and loop helpers -/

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

private lemma usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

private lemma usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) usize_numBits_ge) 1

private lemma usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val :=
  spec_elim (Usize.add_spec h)

private lemma usize_sub_ok {x y : Std.Usize} (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, x - y = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := spec_elim (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

private lemma usize_mul_ok {x y : Std.Usize} (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x * y = Result.ok z ∧ z.val = x.val * y.val :=
  spec_elim (Usize.mul_spec h)

private lemma usize_div_ok (x : Std.Usize) {y : Std.Usize} (h : y.val ≠ 0) :
    ∃ z : Std.Usize, x / y = Result.ok z ∧ z.val = x.val / y.val :=
  spec_elim (Usize.div_spec x h)

private lemma usize_rem_ok (x : Std.Usize) {y : Std.Usize} (h : y.val ≠ 0) :
    ∃ z : Std.Usize, x % y = Result.ok z ∧ z.val = x.val % y.val :=
  spec_elim (Usize.rem_spec x h)

private lemma range_next_some (r : core.ops.range.Range Std.Usize)
    (hlt : r.start.val < r.«end».val) :
    ∃ r', core.iter.range.IteratorRange.next core.iter.range.StepUsize r =
      .ok (some r.start, r') ∧ r'.start.val = r.start.val + 1 ∧ r'.«end» = r.«end» := by
  have hle : r.start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have he := r.«end».hmax
    rw [UScalar.max_def]
    change r.start.val + 1 ≤ 2 ^ UScalarTy.Usize.numBits - 1
    omega
  refine ⟨{ start := UScalar.ofNatCore (r.start.val + 1) (by have := r.«end».hmax; omega),
            «end» := r.«end» }, ?_, rfl, rfl⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    core.clone.CloneUsize, core.clone.impls.CloneUsize.clone, liftFun1, liftFun2,
    core.iter.range.UScalarStep.forward_checked, hlt, decide_true, bind_ok, ↓reduceIte,
    hle, ↓reduceDIte]
  rfl

private lemma range_next_none (r : core.ops.range.Range Std.Usize)
    (hge : r.«end».val ≤ r.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = .ok (none, r) := by
  have hlt : ¬ r.start.val < r.«end».val := by omega
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    liftFun2, hlt, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | 0 => Or.inl rfl
  | 1 => Or.inr rfl

private lemma slice_index_ok {α : Type*} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (Slice.index_usize_spec s i h)
  exact hx

private lemma array_index_ok {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_usize a i = .ok a.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec a i h)
  exact hx

private lemma vec_index_ok {α : Type*} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  unfold alloc.vec.Vec.index
  exact slice_index_ok v.slice i h

private lemma vec_push_ok {α : Type*} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  obtain ⟨v', hv', hv'v⟩ := spec_elim (alloc.vec.Vec.push_spec v x h)
  exact ⟨v', hv', hv'v⟩

private lemma equivFin_u16ToBitString (x : Std.U16) :
    (Cslib.BitString.equivFin 16 (u16ToBitString x) : ℕ) = x.val := by
  have hx : x.val < 2 ^ 16 := x.hmax
  have heq : u16ToBitString x = (Cslib.BitString.equivFin 16).symm ⟨x.val, hx⟩ := by
    funext i
    simp only [u16ToBitString, Cslib.BitString.equivFin_symm_apply]
  rw [heq, Equiv.apply_symm_apply]

/-! ### 1. Shared circuit helpers: `add_bit_constraints` and `add_output_constraints` -/

/-- `circuit.add_bit_constraints` appends `w_i * (w_i + 1)` for `i = 0 .. n - 1`. -/
theorem add_bit_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (n : Std.Usize) (hn : n.val ≤ S.witLen) (hdeg : 2 ≤ S.maxDeg) :
    ∃ q', circuit.add_bit_constraints inst q n = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        List.ofFn (fun i : Fin n.val => S.wit q i.val * (S.wit q i.val + 1)) := by
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q),
        iter.«end» = n → iter.start.val ≤ n.val → n.val - iter.start.val = rem → S.inv cur →
        S.wit cur = S.wit q →
        ∃ q', circuit.add_bit_constraints_loop inst iter cur = .ok q' ∧
          S.inv q' ∧ S.wit q' = S.wit q ∧
          S.constraints q' = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun i => S.wit q i * (S.wit q i + 1)) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur hend hle hrem hinv hwit
      have hbody : circuit.add_bit_constraints_loop.body inst iter cur = .ok (.done cur) := by
        simp only [circuit.add_bit_constraints_loop.body,
          range_next_none iter (by rw [hend]; omega), bind_ok, uncurry_apply_pair]
      unfold circuit.add_bit_constraints_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, hinv, hwit, by simp⟩
    | succ rem ih =>
      intro iter cur hend hle hrem hinv hwit
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; omega
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨b, hb, hbv⟩ := S.witness_bit_spec hinv (i := iter.start) (by rw [hend] at hlt; omega)
      obtain ⟨cur1, hcur1, hinv1, hwit1, hc1⟩ := S.add_bit_constraint_spec b hinv hdeg
      have hbody : circuit.add_bit_constraints_loop.body inst iter cur =
          .ok (.cont (iter1, cur1)) := by
        simp only [circuit.add_bit_constraints_loop.body, hnext, bind_ok, uncurry_apply_pair,
          hb, hcur1]
      unfold circuit.add_bit_constraints_loop
      rw [loop_cont _ _ _ hbody]
      obtain ⟨q', hq', hinv', hwit', hc'⟩ :=
        ih iter1 cur1 (hend1.trans hend) (by omega) (by omega) hinv1 (hwit1.trans hwit)
      refine ⟨q', hq', hinv', hwit', ?_⟩
      rw [hc', hc1, hbv, hwit, hst1, List.range'_succ, List.map_cons, List.append_assoc,
        List.singleton_append]
  obtain ⟨q', hq', hinv', hwit', hc'⟩ :=
    hloop n.val { start := 0#usize, «end» := n } q rfl (Nat.zero_le _) (Nat.sub_zero _) hq rfl
  refine ⟨q', hq', hinv', hwit', ?_⟩
  rw [hc']
  congr 1
  apply List.ext_getElem <;> simp

/-- `circuit.add_output_constraints` appends `out[i] + bit_i(bytes)` for `i < 8 * bytes.len`. -/
theorem add_output_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (hdeg : D.val ≤ S.maxDeg)
    (out : Slice (voleith.qs.QsBit Mac D)) (bytes : Slice Std.U8)
    (hlen : 8 * bytes.val.length ≤ out.val.length)
    (hmax : 8 * bytes.val.length ≤ Usize.max) :
    ∃ q', circuit.add_output_constraints inst q out bytes = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        List.ofFn (fun i : Fin (8 * bytes.val.length) =>
          S.bitVal (out.val[i.val]'(by omega)) +
            boolToRing F ((bytes.val[i.val / 8]'(by omega)).val.testBit (i.val % 8))) := by
  obtain ⟨endU, hendU, hendUv⟩ := usize_mul_ok (x := 8#usize) (y := bytes.len)
    (by change 8 * bytes.val.length ≤ _; exact hmax)
  have hend_eq : endU.val = 8 * bytes.val.length := hendUv
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q),
        iter.«end» = endU → iter.start.val ≤ endU.val → endU.val - iter.start.val = rem →
        S.inv cur → S.wit cur = S.wit q →
        ∃ q', circuit.add_output_constraints_loop inst iter cur out bytes = .ok q' ∧
          S.inv q' ∧ S.wit q' = S.wit q ∧
          S.constraints q' = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun i =>
              if hi : i < 8 * bytes.val.length then
                S.bitVal (out.val[i]'(by omega)) +
                  boolToRing F ((bytes.val[i / 8]'(by omega)).val.testBit (i % 8))
              else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur hend hle hrem hinv hwit
      have hbody : circuit.add_output_constraints_loop.body inst out bytes iter cur =
          .ok (.done cur) := by
        simp only [circuit.add_output_constraints_loop.body,
          range_next_none iter (by rw [hend]; omega), bind_ok, uncurry_apply_pair]
      unfold circuit.add_output_constraints_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, hinv, hwit, by simp⟩
    | succ rem ih =>
      intro iter cur hend hle hrem hinv hwit
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; omega
      have hlt8 : iter.start.val < 8 * bytes.val.length := by rw [hend, hend_eq] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨q8, hq8, hq8v⟩ := usize_div_ok iter.start (y := 8#usize) (by decide)
      have hq8v' : q8.val = iter.start.val / 8 := hq8v
      obtain ⟨r8, hr8, hr8v⟩ := usize_rem_ok iter.start (y := 8#usize) (by decide)
      have hr8v' : r8.val = iter.start.val % 8 := hr8v
      have hb_get := slice_index_ok bytes q8 (by omega)
      have hr8_lt : r8.val < UScalarTy.U8.numBits := by
        change r8.val < 8; omega
      have hshr : (bytes.val[q8.val]'(by omega)) >>> r8 =
          .ok (UScalar.mk ((bytes.val[q8.val]'(by omega)).bv.ushiftRight r8.val)) := by
        change UScalar.shiftRight _ r8.val = _
        simp only [UScalar.shiftRight, hr8_lt, ↓reduceIte]
      set shifted : Std.U8 := UScalar.mk ((bytes.val[q8.val]'(by omega)).bv.ushiftRight r8.val)
      have hbit_iff : (shifted &&& 1#u8) = 1#u8 ↔
          (bytes.val[iter.start.val / 8]'(by omega)).val.testBit (iter.start.val % 8) = true := by
        have hv : (shifted &&& 1#u8).val =
            ((bytes.val[iter.start.val / 8]'(by omega)).val / 2 ^ (iter.start.val % 8)) % 2 := by
          rw [UScalar.val_and]
          change (shifted.bv.toNat) &&& 1 = _
          dsimp only [shifted]
          rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.and_one_is_mod]
          have hbq : bytes.val[q8.val]'(by omega) = bytes.val[iter.start.val / 8]'(by omega) := by
            congr 1
          change ((bytes.val[q8.val]'(by omega)).val / 2 ^ r8.val) % 2 = _
          rw [hbq, hr8v']
        constructor
        · intro h
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hv, h]; rfl
        · intro h
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
          apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
      have ho_get := slice_index_ok out iter.start (by omega)
      have hbranch :
          ∃ x, (if (shifted &&& 1#u8) = 1#u8 then do
                let qb ← Slice.index_usize out iter.start
                inst.bit_add_one cur qb
              else Slice.index_usize out iter.start) = .ok x ∧
            S.bitVal x = S.bitVal (out.val[iter.start.val]'(by omega)) +
              boolToRing F ((bytes.val[iter.start.val / 8]'(by omega)).val.testBit
                (iter.start.val % 8)) := by
        by_cases hcond : (shifted &&& 1#u8) = 1#u8
        · obtain ⟨x, hx, hxv⟩ := S.bit_add_one_spec (out.val[iter.start.val]'(by omega)) hinv
          refine ⟨x, by rw [ite_eq_left hcond, ho_get, bind_ok, hx], ?_⟩
          rw [hxv, hbit_iff.mp hcond]; rfl
        · refine ⟨out.val[iter.start.val]'(by omega), by rw [ite_eq_right hcond, ho_get], ?_⟩
          have hfalse : (bytes.val[iter.start.val / 8]'(by omega)).val.testBit
              (iter.start.val % 8) = false := by
            cases hb : (bytes.val[iter.start.val / 8]'(by omega)).val.testBit (iter.start.val % 8)
            · rfl
            · exact absurd (hbit_iff.mpr hb) hcond
          rw [hfalse]; simp [boolToRing]
      obtain ⟨x, hx, hxv⟩ := hbranch
      obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec x hinv
      obtain ⟨cur1, hcur1, hinv1, hwit1, hc1⟩ := S.add_constraint_spec v hinv hdeg
      have hbody : circuit.add_output_constraints_loop.body inst out bytes iter cur =
          .ok (.cont (iter1, cur1)) := by
        simp only [circuit.add_output_constraints_loop.body, hnext, bind_ok, uncurry_apply_pair,
          hq8, hb_get, hr8, hshr, lift, hx, hv, hcur1]
      unfold circuit.add_output_constraints_loop
      rw [loop_cont _ _ _ hbody]
      obtain ⟨q', hq', hinv', hwit', hc'⟩ :=
        ih iter1 cur1 (hend1.trans hend) (by omega) (by omega) hinv1 (hwit1.trans hwit)
      refine ⟨q', hq', hinv', hwit', ?_⟩
      rw [hc', hc1, hvv, hxv, hst1, List.range'_succ, List.map_cons, dite_eq_left hlt8,
        List.append_assoc, List.singleton_append]
  obtain ⟨q', hq', hinv', hwit', hc'⟩ :=
    hloop endU.val { start := 0#usize, «end» := endU } q rfl (Nat.zero_le _) (Nat.sub_zero _) hq rfl
  refine ⟨q', ?_, hinv', hwit', ?_⟩
  · unfold circuit.add_output_constraints
    dsimp only
    rw [hendU, bind_ok]
    exact hq'
  · rw [hc']
    congr 1
    apply List.ext_getElem
    · simp [hend_eq]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul, List.getElem_ofFn]
      have hilt : i < 8 * bytes.val.length := by
        simp only [List.length_ofFn] at hi2; exact hi2
      have hlen_lt : (0#usize).val + i < 8 * bytes.val.length := by change 0 + i < _; omega
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_add, dite_eq_left hilt]

/-! ### 2. Full 64-bit ripple-carry adder (`act::spend::{carries, add_balances}`) -/

private lemma u64_shr_and_one (x : Std.U64) (i : Std.Usize) (hi : i.val < 64) :
    ∃ z : Std.U64, (do let s ← x >>> i; lift (s &&& 1#u64)) = .ok z ∧
      z.val = (x.val.testBit i.val).toNat := by
  have hi' : i.val < UScalarTy.U64.numBits := hi
  have hshr : x >>> i = .ok (UScalar.mk (ty := .U64) (x.bv.ushiftRight i.val)) := by
    change UScalar.shiftRight x i.val = _
    simp only [UScalar.shiftRight, hi', ↓reduceIte]
  refine ⟨UScalar.mk (ty := .U64) (x.bv.ushiftRight i.val) &&& 1#u64, by simp [hshr, lift], ?_⟩
  rw [UScalar.val_and]
  change ((x.bv.ushiftRight i.val).toNat) &&& 1 = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  have hmod : x.val / 2 ^ i.val % 2 < 2 := Nat.mod_lt _ (by decide)
  change (x.val / 2 ^ i.val) % 2 = (decide (x.val / 2 ^ i.val % 2 = 1)).toNat
  by_cases h1 : x.val / 2 ^ i.val % 2 = 1
  · simp [h1]
  · simp only [h1, decide_false, Bool.toNat_false]; omega

private lemma maj_u64_val (ai bi ki : Std.U64) (a b c : Bool)
    (ha : ai.val = a.toNat) (hb : bi.val = b.toNat) (hk : ki.val = c.toNat) :
    (((ai &&& bi) ||| (ai &&& ki)) ||| (bi &&& ki)).val =
      ((a && b) || (a && c) || (b && c)).toNat := by
  simp only [UScalar.val_or, UScalar.val_and, ha, hb, hk]
  cases a <;> cases b <;> cases c <;> decide

/-- `act.spend.carries a b` succeeds for all `u64` inputs and sets bit `i < 64` to the exact
ripple-carry bit `rippleCarries (u64ToBits a) (u64ToBits b) i`. -/
theorem carries_eq_rippleCarries (a b : Std.U64) :
    ∃ out, act.spend.carries a b = .ok out ∧
      u64ToBits out = rippleCarries (u64ToBits a) (u64ToBits b) := by
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (k out : Std.U64),
        iter.«end» = 64#usize → (hle : iter.start.val ≤ 64) → 64 - iter.start.val = rem →
        k.val = (if h0 : 0 < iter.start.val then
          (rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val - 1, by omega⟩).val else 0) →
        (∀ j : Fin 64, j.val < iter.start.val →
          u64ToBits out j = rippleCarries (u64ToBits a) (u64ToBits b) j) →
        (∀ j : Fin 64, iter.start.val ≤ j.val → out.val.testBit j.val = false) →
        ∃ res, act.spend.carries_loop iter a b k out = .ok res ∧
          u64ToBits res = rippleCarries (u64ToBits a) (u64ToBits b) := by
    intro rem
    induction rem with
    | zero =>
      intro iter k out hend hle hrem hk hout_lt _
      have hbody : act.spend.carries_loop.body a b iter k out = .ok (.done out) := by
        simp only [act.spend.carries_loop.body,
          range_next_none iter (by rw [hend]; change 64 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold act.spend.carries_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨out, rfl, funext fun j => hout_lt j (by omega)⟩
    | succ rem ih =>
      intro iter k out hend hle hrem hk hout_lt hout_ge
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 64; omega
      have hi64 : iter.start.val < 64 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨ai, hai, haiv⟩ := u64_shr_and_one a iter.start hi64
      obtain ⟨bi, hbi, hbiv⟩ := u64_shr_and_one b iter.start hi64
      let kBool : Bool :=
        if h0 : 0 < iter.start.val then
          decide ((rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val - 1, by omega⟩) = 1)
        else false
      have hk_bool : k.val = kBool.toNat := by
        rw [hk]
        dsimp only [kBool]
        split_ifs with h0
        · rcases zmod2_eq_zero_or_one
            (rippleCarries (u64ToBits a) (u64ToBits b)
              ⟨iter.start.val - 1, by omega⟩) with h | h <;>
            (rw [h]; decide)
        · rfl
      let k1 : Std.U64 := ((ai &&& bi) ||| (ai &&& k)) ||| (bi &&& k)
      have hk1_val : k1.val =
          (rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val, hi64⟩).val := by
        rw [maj_u64_val ai bi k (a.val.testBit iter.start.val) (b.val.testBit iter.start.val)
          kBool haiv hbiv hk_bool]
        by_cases hi0 : iter.start.val = 0
        · have hfin : (⟨iter.start.val, hi64⟩ : Fin 64) = ⟨0, by decide⟩ := Fin.ext hi0
          rw [hfin, rippleCarries_zero]
          simp only [kBool, hi0, lt_irrefl, ↓reduceDIte, Bool.and_false, Bool.or_false, u64ToBits]
          cases a.val.testBit 0 <;> cases b.val.testBit 0 <;> decide
        · let m := iter.start.val - 1
          have hm : iter.start.val = m + 1 := by omega
          have hrc := rippleCarries_succ (u64ToBits a) (u64ToBits b) (j := m) (by omega)
          have hfin : (⟨iter.start.val, hi64⟩ : Fin 64) = ⟨m + 1, by omega⟩ := Fin.ext hm
          rw [hfin, hrc]
          have hkb :
              kBool = decide (rippleCarries (u64ToBits a) (u64ToBits b) ⟨m, by omega⟩ = 1) := by
            simp only [kBool, show 0 < iter.start.val by omega, ↓reduceDIte]
            rfl
          rw [hkb, hm]
          simp only [u64ToBits]
          rcases zmod2_eq_zero_or_one
            (rippleCarries (u64ToBits a) (u64ToBits b) ⟨m, by omega⟩) with hp | hp <;>
            cases a.val.testBit (m + 1) <;> cases b.val.testBit (m + 1) <;>
            (rw [hp]; decide)
      have hshl :
          k1 <<< iter.start = .ok (UScalar.mk (ty := .U64) (k1.bv.shiftLeft iter.start.val)) := by
        change UScalar.shiftLeft k1 iter.start.val = _
        have hi' : iter.start.val < UScalarTy.U64.numBits := hi64
        simp only [UScalar.shiftLeft, hi', ↓reduceIte]
      let out1 : Std.U64 := out ||| UScalar.mk (ty := .U64) (k1.bv.shiftLeft iter.start.val)
      have hbody : act.spend.carries_loop.body a b iter k out =
          .ok (.cont (iter1, k1, out1)) := by
        have ha1 :
            a >>> iter.start = .ok (UScalar.mk (ty := .U64) (a.bv.ushiftRight iter.start.val)) := by
          change UScalar.shiftRight a iter.start.val = _
          have hi' : iter.start.val < UScalarTy.U64.numBits := hi64
          simp only [UScalar.shiftRight, hi', ↓reduceIte]
        have hb1 :
            b >>> iter.start = .ok (UScalar.mk (ty := .U64) (b.bv.ushiftRight iter.start.val)) := by
          change UScalar.shiftRight b iter.start.val = _
          have hi' : iter.start.val < UScalarTy.U64.numBits := hi64
          simp only [UScalar.shiftRight, hi', ↓reduceIte]
        have hai_eq : ai = UScalar.mk (ty := .U64) (a.bv.ushiftRight iter.start.val) &&& 1#u64 := by
          simp only [ha1, lift, bind_tc_ok, Result.ok.injEq] at hai; exact hai.symm
        have hbi_eq : bi = UScalar.mk (ty := .U64) (b.bv.ushiftRight iter.start.val) &&& 1#u64 := by
          simp only [hb1, lift, bind_tc_ok, Result.ok.injEq] at hbi; exact hbi.symm
        simp only [act.spend.carries_loop.body, hnext, bind_ok, uncurry_apply_pair, ha1, lift,
          ← hai_eq, hb1, ← hbi_eq]
        dsimp only [k1, out1] at hshl ⊢
        rw [hshl, bind_ok]
      unfold act.spend.carries_loop
      rw [loop_cont _ _ _ hbody]
      have hout1_tb : ∀ j : Fin 64,
          out1.val.testBit j.val =
            (out.val.testBit j.val ||
              (decide (j.val = iter.start.val) &&
                decide (rippleCarries (u64ToBits a) (u64ToBits b)
                  ⟨iter.start.val, hi64⟩ = 1))) := by
        intro j
        have htb : out1.val.testBit j.val =
            (out.val.testBit j.val || (k1.bv.shiftLeft iter.start.val).toNat.testBit j.val) := by
          rw [UScalar.val_or, Nat.testBit_or]; rfl
        rw [htb]
        congr 1
        rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow,
          show decide (j.val < 64) = true from decide_eq_true j.isLt, Bool.true_and,
          Nat.testBit_mul_two_pow]
        by_cases hji : j.val = iter.start.val
        · rw [hji, decide_eq_true (le_refl _), decide_eq_true rfl, Nat.sub_self, Bool.true_and,
            Bool.true_and]
          change k1.val.testBit 0 = _
          rw [hk1_val]
          rcases zmod2_eq_zero_or_one
            (rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val, hi64⟩) with h | h <;>
            (rw [h]; decide)
        · rw [decide_eq_false hji, Bool.false_and]
          by_cases hle' : iter.start.val ≤ j.val
          · rw [decide_eq_true hle', Bool.true_and]
            change k1.val.testBit (j.val - iter.start.val) = false
            have hlt2 : k1.val < 2 := by
              rw [hk1_val]
              exact (rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val, hi64⟩).val_lt
            have hpos : 1 ≤ j.val - iter.start.val := by omega
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt2
              (by calc (2 : ℕ) = 2 ^ 1 := rfl
                    _ ≤ 2 ^ (j.val - iter.start.val) := Nat.pow_le_pow_right (by decide) hpos))
          · rw [decide_eq_false hle', Bool.false_and]
      apply ih iter1 k1 out1 (hend1.trans hend) (by omega) (by omega)
      · simp only [hst1, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
        exact hk1_val
      · intro j hj
        by_cases hji : j.val = iter.start.val
        · have hjeq : j = ⟨iter.start.val, hi64⟩ := Fin.ext hji
          rw [hjeq, u64ToBits, hout1_tb, hout_ge ⟨iter.start.val, hi64⟩ (le_refl _)]
          simp only [Bool.false_or, decide_true, Bool.true_and]
          rcases zmod2_eq_zero_or_one
            (rippleCarries (u64ToBits a) (u64ToBits b) ⟨iter.start.val, hi64⟩) with h | h <;>
            (rw [h]; decide)
        · rw [u64ToBits, hout1_tb, decide_eq_false hji, Bool.false_and, Bool.or_false]
          exact hout_lt j (by omega)
      · intro j hj
        rw [hout1_tb, hout_ge j (by omega), decide_eq_false (by omega), Bool.false_and,
          Bool.false_or]
  unfold act.spend.carries
  rw [act.BALANCE_BITS]
  exact hloop 64 { start := 0#usize, «end» := 64#usize } 0#u64 0#u64 rfl (by decide) (by decide)
    rfl (fun _ hj => by change _ < 0 at hj; omega) (fun j _ => by simp)

/-- `act.spend.add_balances` returns 65 degree-1 sum wires (`rippleSumBit`) and appends the 64
degree-2 majority carry-consistency residuals (`rippleCarryResidual`) over any `QsSemantics`. -/
theorem add_balances_spec {Q Mac F T1 T2 : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (fnA : core.ops.function.Fn T1 (Q × Std.Usize) (voleith.qs.QsBit Mac 1#usize))
    (fnB : core.ops.function.Fn T2 (Q × Std.Usize) (voleith.qs.QsBit Mac 1#usize))
    (a : T1) (b : T2) (aVal bVal : Fin 64 → F)
    (ha : ∀ (cur : Q) (i : Std.Usize) (hi : i.val < 64), S.inv cur → S.wit cur = S.wit q →
      ∃ r, fnA.call a (cur, i) = .ok r ∧ S.bitVal r = aVal ⟨i.val, hi⟩)
    (hb : ∀ (cur : Q) (i : Std.Usize) (hi : i.val < 64), S.inv cur → S.wit cur = S.wit q →
      ∃ r, fnB.call b (cur, i) = .ok r ∧ S.bitVal r = bVal ⟨i.val, hi⟩)
    (wit_off_carries : Std.Usize)
    (hwit : 8 * wit_off_carries.val + 64 ≤ S.witLen)
    (hbound : 8 * wit_off_carries.val + 63 ≤ Usize.max)
    (hdeg : 2 ≤ S.maxDeg) :
    let kVal : Fin 64 → F := fun i => S.wit q (8 * wit_off_carries.val + i.val)
    ∃ sum q', act.spend.add_balances inst fnA fnB q a b wit_off_carries = .ok (sum, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        List.ofFn (fun i : Fin 64 => rippleCarryResidual aVal bVal kVal i) ∧
      ∃ hlen : sum.val.length = 65,
        ∀ i : Fin 65, S.bitVal (sum.val[i.val]'(by omega)) = rippleSumBit aVal bVal kVal i := by
  dsimp only
  let kVal : Fin 64 → F := fun i => S.wit q (8 * wit_off_carries.val + i.val)
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q)
        (sum : alloc.vec.Vec (voleith.qs.QsBit Mac 1#usize)) (k : voleith.qs.QsBit Mac 1#usize),
        iter.«end» = 64#usize → (hle : iter.start.val ≤ 64) → 64 - iter.start.val = rem →
        S.inv cur → S.wit cur = S.wit q →
        (hslen : sum.val.length = iter.start.val) →
        (∀ (j : ℕ) (hj : j < iter.start.val),
          S.bitVal (sum.val[j]'(by omega)) = rippleSumBit aVal bVal kVal ⟨j, by omega⟩) →
        S.bitVal k = (if h0 : 0 < iter.start.val then kVal ⟨iter.start.val - 1, by omega⟩ else 0) →
        ∃ q1 sum1 k1,
          act.spend.add_balances_loop inst fnA fnB iter cur a b wit_off_carries sum k =
            .ok (q1, sum1, k1) ∧
          S.inv q1 ∧ S.wit q1 = S.wit q ∧
          S.constraints q1 = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun i =>
              if hi : i < 64 then rippleCarryResidual aVal bVal kVal ⟨i, hi⟩ else 0) ∧
          (∃ hs1len : sum1.val.length = 64,
            ∀ (j : ℕ) (hj : j < 64),
              S.bitVal (sum1.val[j]'(by omega)) = rippleSumBit aVal bVal kVal ⟨j, by omega⟩) ∧
          S.bitVal k1 = kVal ⟨63, by decide⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur sum k hend hle hrem hinv hwit hslen hsum hk
      have hst64 : iter.start.val = 64 := by omega
      have hbody :
          act.spend.add_balances_loop.body inst fnA fnB a b wit_off_carries iter cur sum k =
          .ok (.done (cur, sum, k)) := by
        simp only [act.spend.add_balances_loop.body,
          range_next_none iter (by rw [hend]; change 64 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold act.spend.add_balances_loop
      rw [loop_done _ _ _ hbody]
      refine ⟨cur, sum, k, rfl, hinv, hwit, by simp, ⟨by omega,
        fun j hj => hsum j (by omega)⟩, ?_⟩
      rw [hk, dite_eq_left (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    | succ rem ih =>
      intro iter cur sum k hend hle hrem hinv hwit hslen hsum hk
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 64; omega
      have hi64 : iter.start.val < 64 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨ai, hai, haiv⟩ := ha cur iter.start hi64 hinv hwit
      obtain ⟨bi, hbi, hbiv⟩ := hb cur iter.start hi64 hinv hwit
      obtain ⟨qb, hqb, hqbv⟩ := S.bit_add_spec ai bi hinv
      obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_add_spec qb k hinv
      obtain ⟨sum1, hsum1, hsum1v⟩ := vec_push_ok sum qb1 (by have := usize_max_ge; omega)
      obtain ⟨m8, hm8, hm8v⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_carries)
        (by change 8 * wit_off_carries.val ≤ _; omega)
      have hm8v' : m8.val = 8 * wit_off_carries.val := hm8v
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := m8) (y := iter.start) (by omega)
      obtain ⟨nxt, hnxt, hnxtv⟩ := S.witness_bit_spec hinv (i := idx) (by omega)
      obtain ⟨ab, hab, habv⟩ := S.bit_mul_spec 2#usize ai bi hinv (by decide)
      obtain ⟨ak, hak, hakv⟩ := S.bit_mul_spec 2#usize ai k hinv (by decide)
      obtain ⟨bk, hbk, hbkv⟩ := S.bit_mul_spec 2#usize bi k hinv (by decide)
      obtain ⟨qb2, hqb2, hqb2v⟩ := S.bit_add_spec ab ak hinv
      obtain ⟨maj, hmaj, hmajv⟩ := S.bit_add_spec qb2 bk hinv
      obtain ⟨qb3, hqb3, hqb3v⟩ := S.bit_lift_spec 2#usize nxt hinv (by decide)
      obtain ⟨x, hx, hxv⟩ := S.bit_add_spec maj qb3 hinv
      obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec x hinv
      obtain ⟨cur1, hcur1, hinv1, hwit1, hc1⟩ := S.add_constraint_spec v hinv hdeg
      have hbody :
          act.spend.add_balances_loop.body inst fnA fnB a b wit_off_carries iter cur sum k =
          .ok (.cont (iter1, cur1, sum1, nxt)) := by
        simp only [act.spend.add_balances_loop.body, hnext, bind_ok, uncurry_apply_pair,
          hai, hbi, hqb, hqb1, hsum1, hm8, hidx, hnxt, hab, hak, hbk, hqb2, hmaj, hqb3, hx, hv,
          hcur1]
      unfold act.spend.add_balances_loop
      rw [loop_cont _ _ _ hbody]
      have hnxt_eq : S.bitVal nxt = kVal ⟨iter.start.val, hi64⟩ := by
        rw [hnxtv, hwit, hidxv, hm8v']
      have hk_eq : S.bitVal k = rippleCarryIn kVal ⟨iter.start.val, hi64⟩ := by
        rw [hk]; rfl
      obtain ⟨q1, sum2, k1, hres, hinv', hwit', hc', ⟨hs2len, hs2v⟩, hk1v⟩ :=
        ih iter1 cur1 sum1 nxt (hend1.trans hend) (by omega) (by omega) hinv1 (hwit1.trans hwit)
          (by rw [hsum1v, List.length_append, hslen]; simp [hst1])
          (fun j hj => by
            by_cases hji : j < iter.start.val
            · have hlt_s : j < sum.val.length := by omega
              have hget : sum1.val[j]'(by rw [hsum1v, List.length_append, List.length_cons,
                  List.length_nil, hslen]; omega) = sum.val[j]'hlt_s := by
                simp only [hsum1v, List.getElem_append_left hlt_s]
              rw [hget]
              exact hsum j hji
            · have hjeq : j = iter.start.val := by omega
              subst hjeq
              have hge : sum.val.length ≤ iter.start.val := by omega
              have hget : sum1.val[iter.start.val]'(by rw [hsum1v, List.length_append,
                  List.length_cons, List.length_nil, hslen]; omega) = qb1 := by
                simp only [hsum1v, List.getElem_append_right hge, hslen, Nat.sub_self,
                  List.getElem_cons_zero]
              rw [hget, hqb1v, hqbv, haiv, hbiv, hk_eq]
              simp only [rippleSumBit, hi64, ↓reduceDIte])
          (by simp only [hst1, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]; exact hnxt_eq)
      refine ⟨q1, sum2, k1, hres, hinv', hwit', ?_, ⟨hs2len, hs2v⟩, hk1v⟩
      rw [hc', hc1, hvv, hxv, hmajv, hqb2v, habv, hakv, hbkv, hqb3v, haiv, hbiv, hk_eq, hnxt_eq,
        hst1, List.range'_succ, List.map_cons, dite_eq_left hi64, List.append_assoc,
        List.singleton_append]
      simp only [rippleCarryResidual]
  obtain ⟨k0, hk0, hk0v⟩ := S.bit_const_spec (q := q) (D := 1#usize) (b := false) hq
  obtain ⟨q1, sum1, k1, hloop_ok, hinv1, hwit1, hc1, ⟨hs1len, hs1v⟩, hk1v⟩ :=
    hloop 64 { start := 0#usize, «end» := 64#usize } q
      (alloc.vec.Vec.with_capacity (voleith.qs.QsBit Mac 1#usize) 65#usize) k0
      rfl (by decide) (by decide) hq rfl (by simp [alloc.vec.Vec.with_capacity])
      (fun _ hj => by change _ < 0 at hj; omega) (by rw [hk0v]; rfl)
  obtain ⟨sum2, hsum2, hsum2v⟩ := vec_push_ok sum1 k1 (by have := usize_max_ge; omega)
  have hsum2_len : sum2.val.length = 65 := by
    rw [hsum2v, List.length_append, List.length_cons, List.length_nil, hs1len]
  refine ⟨sum2, q1, ?_, hinv1, hwit1, ?_, hsum2_len, fun i => ?_⟩
  · have h65 : (64#usize + 1#usize : Result Std.Usize) = .ok 65#usize := by
      obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := 64#usize) (y := 1#usize)
        (by have := usize_max_ge; change 64 + 1 ≤ _; omega)
      exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
    simp only [act.spend.add_balances, act.BALANCE_BITS, h65, hk0, hloop_ok, hsum2, bind_ok,
      uncurry_apply_pair]
  · rw [hc1]
    congr 1
  · by_cases hi : i.val < 64
    · have hlt1 : i.val < sum1.val.length := by omega
      have hget : sum2.val[i.val]'(by omega) = sum1.val[i.val]'hlt1 := by
        simp only [hsum2v, List.getElem_append_left hlt1]
      rw [hget]
      exact hs1v i.val hi
    · have hi64 : i.val = 64 := by omega
      have hge : sum1.val.length ≤ i.val := by omega
      have hget : sum2.val[i.val]'(by omega) = k1 := by
        simp only [hsum2v]
        rw [List.getElem_append_right hge]
        simp only [hs1len, hi64, Nat.sub_self, List.getElem_cons_zero]
      rw [hget, hk1v]
      simp only [rippleSumBit, dite_eq_right hi]
      rfl

/-! ### 3. Degree-9 `eq_hi` 16-bit strict range check (`ihat::redeem`) -/

/-- `ihat.redeem.cmp_pair` computes `VoleMoleCircuits.cmpPair` at output degree `E = 2 * D`. -/
theorem cmp_pair_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (E : Std.Usize) (hE : E.val = D.val + D.val)
    (hi lo : voleith.qs.QsBit Mac D × voleith.qs.QsBit Mac D) :
    ∃ r, ihat.redeem.cmp_pair E inst q hi lo = .ok r ∧
      S.bitVal r.1 =
        (cmpPair ⟨S.bitVal hi.1, S.bitVal hi.2⟩ ⟨S.bitVal lo.1, S.bitVal lo.2⟩).lt ∧
      S.bitVal r.2 =
        (cmpPair ⟨S.bitVal hi.1, S.bitVal hi.2⟩ ⟨S.bitVal lo.1, S.bitVal lo.2⟩).eq := by
  rcases hi with ⟨hi1, hi2⟩
  rcases lo with ⟨lo1, lo2⟩
  obtain ⟨eqW, heqW, heqWv⟩ := S.bit_mul_spec E hi2 lo2 hq hE
  obtain ⟨hiLift, hhiLift, hhiLiftv⟩ := S.bit_lift_spec E hi1 hq (by omega)
  obtain ⟨prod, hprod, hprodv⟩ := S.bit_mul_spec E hi2 lo1 hq hE
  obtain ⟨ltW, hltW, hltWv⟩ := S.bit_add_spec hiLift prod hq
  refine ⟨(ltW, eqW), ?_, ?_, ?_⟩
  · simp only [ihat.redeem.cmp_pair, heqW, hhiLift, hprod, hltW, bind_ok, uncurry_apply_pair]
  · rw [hltWv, hhiLiftv, hprodv, cmpPair_lt]
  · rw [heqWv, cmpPair_eq]

private lemma from_fn_spec.{u} {α Env : Type u} {n : Std.Usize}
    (fnInst : core.ops.function.FnMut Env Std.Usize α) (env : Env)
    (P : ℕ → α → Prop)
    (hstep : ∀ (k : ℕ) (hk : k < n.val),
      ∃ x, fnInst.call_mut env (UScalar.ofNatCore k (by have := n.hmax; omega)) = .ok (x, env) ∧
        P k x) :
    ∃ arr : Aeneas.Std.Array α n,
      core.array.from_fn n fnInst env = .ok arr ∧
      ∀ (k : ℕ) (hk : k < n.val),
        P k (arr.val[k]'(by rw [arr.property]; exact hk)) := by
  obtain ⟨arr, harr, hv⟩ := from_fn_stateless_spec fnInst env P (fun i hi => by
    obtain ⟨x, hx, hPx⟩ := hstep i.val hi
    have hi_eq : UScalar.ofNatCore i.val (by have := n.hmax; omega) = i :=
      UScalar.eq_of_val_eq rfl
    rw [hi_eq] at hx
    exact ⟨x, hx, hPx⟩)
  exact ⟨arr, harr, fun k hk => hv ⟨k, hk⟩⟩

/-- `ihat.redeem.add_range_constraints` appends `[e*(e+1), eqByte[1], ..., eqByte[7],
rangeCheck16Deg9EqRes, rangeCheck16Deg9LtRes]` over any `QsSemantics` with `9 ≤ maxDeg`. -/
theorem add_range_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (wit_off_show_index wit_off_eq : Std.Usize) (max_shows : Std.U16)
    (hwit_show : 8 * wit_off_show_index.val + 16 ≤ S.witLen)
    (hbound_show : 8 * wit_off_show_index.val + 15 ≤ Usize.max)
    (hwit_eq : 8 * wit_off_eq.val + 8 ≤ S.witLen)
    (hbound_eq : 8 * wit_off_eq.val + 7 ≤ Usize.max)
    (hdeg : 9 ≤ S.maxDeg) :
    let c : Fin 16 → F := fun i => S.wit q (8 * wit_off_show_index.val + i.val)
    let m : Cslib.BitString 16 := u16ToBitString max_shows
    let eqByte : Fin 8 → F := fun i => S.wit q (8 * wit_off_eq.val + i.val)
    ∃ q',
      ihat.redeem.add_range_constraints inst q wit_off_show_index wit_off_eq max_shows = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        [eqByte 0 * (eqByte 0 + 1),
         eqByte 1, eqByte 2, eqByte 3, eqByte 4, eqByte 5, eqByte 6, eqByte 7,
         rangeCheck16Deg9EqRes c m (eqByte 0),
         rangeCheck16Deg9LtRes c m (eqByte 0)] := by
  dsimp only
  let c : Fin 16 → F := fun i => S.wit q (8 * wit_off_show_index.val + i.val)
  let m : Cslib.BitString 16 := u16ToBitString max_shows
  let eqByte : Fin 8 → F := fun i => S.wit q (8 * wit_off_eq.val + i.val)
  -- Level 1 (16 leaves)
  open ihat.redeem.add_range_constraints.closure.Insts in
  obtain ⟨lvl1, hlvl1, hlvl1v⟩ := from_fn_spec (n := 16#usize)
    (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac1QsBitClause0_Mac1 inst)
    (q, wit_off_show_index, max_shows)
    (fun k p =>
      ∀ hk : k < 16,
        S.bitVal p.1 = (cmpLeaf (c ⟨k, hk⟩) (m ⟨k, hk⟩)).lt ∧
        S.bitVal p.2 = (cmpLeaf (c ⟨k, hk⟩) (m ⟨k, hk⟩)).eq)
    (fun k hk => by
      have hk16 : k < 16 := hk
      let kU : Std.Usize := UScalar.ofNatCore k (by have := (16#usize).hmax; omega)
      obtain ⟨m8, hm8, hm8v⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_show_index)
        (by change 8 * wit_off_show_index.val ≤ _; omega)
      have hm8v' : m8.val = 8 * wit_off_show_index.val := hm8v
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := m8) (y := kU)
        (by change m8.val + k ≤ _; omega)
      have hidxv' : idx.val = 8 * wit_off_show_index.val + k := by
        change idx.val = m8.val + k at hidxv; omega
      obtain ⟨cw, hcw, hcwv⟩ := S.witness_bit_spec hq (i := idx) (by omega)
      have hcw_eq : S.bitVal cw = c ⟨k, hk16⟩ := by
        rw [hcwv, hidxv']
      have hshr :
          max_shows >>> kU = .ok (UScalar.mk (ty := .U16) (max_shows.bv.ushiftRight k)) := by
        change UScalar.shiftRight max_shows k = _
        have hk' : k < UScalarTy.U16.numBits := hk16
        simp only [UScalar.shiftRight, hk', ↓reduceIte]
      set sh : Std.U16 := UScalar.mk (ty := .U16) (max_shows.bv.ushiftRight k)
      have hbit_iff : (sh &&& 1#u16) = 1#u16 ↔ m ⟨k, hk16⟩ = true := by
        have hv : (sh &&& 1#u16).val = (max_shows.val / 2 ^ k) % 2 := by
          rw [UScalar.val_and]
          change sh.bv.toNat &&& 1 = _
          dsimp only [sh]
          rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.and_one_is_mod]; rfl
        constructor
        · intro h
          rw [show m ⟨k, hk16⟩ = max_shows.val.testBit k from rfl,
            Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hv, h]; rfl
        · intro h
          rw [show m ⟨k, hk16⟩ = max_shows.val.testBit k from rfl,
            Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
          apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
      by_cases hcond : (sh &&& 1#u16) = 1#u16
      · obtain ⟨c1, hc1, hc1v⟩ := S.bit_add_one_spec cw hq
        refine ⟨(c1, cw), ?_, fun _ => ?_⟩
        · dsimp only [kU] at hidx hshr
          open ihat.redeem.add_range_constraints.closure.Insts in
          simp only [
            CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac1QsBitClause0_Mac1.call_mut,
            hm8, hidx, hcw, hshr, lift, hcond, ↓reduceIte, hc1, bind_ok, uncurry_apply_pair]
        · rw [hbit_iff.mp hcond, cmpLeaf_true, hc1v, hcw_eq]; exact ⟨rfl, rfl⟩
      · obtain ⟨z0, hz0, hz0v⟩ := S.bit_const_spec (q := q) (D := 1#usize) (b := false) hq
        obtain ⟨c1, hc1, hc1v⟩ := S.bit_add_one_spec cw hq
        refine ⟨(z0, c1), ?_, fun _ => ?_⟩
        · dsimp only [kU] at hidx hshr
          open ihat.redeem.add_range_constraints.closure.Insts in
          simp only [
            CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac1QsBitClause0_Mac1.call_mut,
            hm8, hidx, hcw, hshr, lift, hcond, ↓reduceIte, hz0, hc1, bind_ok, uncurry_apply_pair]
        · have hfalse : m ⟨k, hk16⟩ = false := by
            cases hm : m ⟨k, hk16⟩
            · rfl
            · exact absurd (hbit_iff.mpr hm) hcond
          rw [hfalse, cmpLeaf_false, hz0v, hc1v, hcw_eq]; exact ⟨rfl, rfl⟩)
  -- Level 2 (8 pairs of 2 bits)
  open ihat.redeem.add_range_constraints.closure_1.Insts in
  obtain ⟨lvl2, hlvl2, hlvl2v⟩ := from_fn_spec (n := 8#usize)
    (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac2QsBitClause0_Mac2 inst)
    (q, lvl1)
    (fun k p =>
      ∀ hk : k < 8,
        let node := cmpTree 1 (fun j => c ⟨2 * k + j.val, by omega⟩)
          (fun j => m ⟨2 * k + j.val, by omega⟩)
        S.bitVal p.1 = node.lt ∧ S.bitVal p.2 = node.eq)
    (fun k hk => by
      have hk8 : k < 8 := hk
      let kU : Std.Usize := UScalar.ofNatCore k (by have := (8#usize).hmax; omega)
      obtain ⟨m2, hm2, hm2v⟩ := usize_mul_ok (x := 2#usize) (y := kU)
        (by have := usize_max_ge; change 2 * k ≤ _; omega)
      have hm2v' : m2.val = 2 * k := hm2v
      obtain ⟨m21, hm21, hm21v⟩ := usize_add_ok (x := m2) (y := 1#usize)
        (by have := usize_max_ge; change m2.val + 1 ≤ _; omega)
      have hm21v' : m21.val = 2 * k + 1 := by change m21.val = m2.val + 1 at hm21v; omega
      have hhi := array_index_ok lvl1 m21 (by rw [lvl1.property]; change m21.val < 16; omega)
      have hlo := array_index_ok lvl1 m2 (by rw [lvl1.property]; change m2.val < 16; omega)
      obtain ⟨r, hr, hr1, hr2⟩ := cmp_pair_spec S hq 2#usize (by decide)
        (lvl1.val[m21.val]'(by rw [lvl1.property]; change m21.val < 16; omega))
        (lvl1.val[m2.val]'(by rw [lvl1.property]; change m2.val < 16; omega))
      refine ⟨r, ?_, fun _ => ?_⟩
      · dsimp only [kU] at hm2
        open ihat.redeem.add_range_constraints.closure_1.Insts in
        simp only [
          CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac2QsBitClause0_Mac2.call_mut,
          hm2, hm21, hhi, hlo, hr, bind_ok, uncurry_apply_pair]
      · have hhi_v := hlvl1v m21.val (by change m21.val < 16; omega) (by omega)
        have hlo_v := hlvl1v m2.val (by change m2.val < 16; omega) (by omega)
        rw [hr1, hr2, hhi_v.1, hhi_v.2, hlo_v.1, hlo_v.2, cmpTree_succ, cmpTree_zero, cmpTree_zero]
        have hf1 :
            (⟨m21.val, by omega⟩ : Fin 16) = ⟨2 * k + (2 ^ 0 + (0 : Fin 1).val), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hf0 : (⟨m2.val, by omega⟩ : Fin 16) = ⟨2 * k + (0 : Fin 1).val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hf1, hf0]; exact ⟨rfl, rfl⟩)
  -- Level 4 (4 pairs of 4 bits)
  open ihat.redeem.add_range_constraints.closure_2.Insts in
  obtain ⟨lvl4, hlvl4, hlvl4v⟩ := from_fn_spec (n := 4#usize)
    (CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac4QsBitClause0_Mac4 inst)
    (q, lvl2)
    (fun k p =>
      ∀ hk : k < 4,
        let node := cmpTree 2 (fun j => c ⟨4 * k + j.val, by omega⟩)
          (fun j => m ⟨4 * k + j.val, by omega⟩)
        S.bitVal p.1 = node.lt ∧ S.bitVal p.2 = node.eq)
    (fun k hk => by
      have hk4 : k < 4 := hk
      let kU : Std.Usize := UScalar.ofNatCore k (by have := (4#usize).hmax; omega)
      obtain ⟨m2, hm2, hm2v⟩ := usize_mul_ok (x := 2#usize) (y := kU)
        (by have := usize_max_ge; change 2 * k ≤ _; omega)
      have hm2v' : m2.val = 2 * k := hm2v
      obtain ⟨m21, hm21, hm21v⟩ := usize_add_ok (x := m2) (y := 1#usize)
        (by have := usize_max_ge; change m2.val + 1 ≤ _; omega)
      have hm21v' : m21.val = 2 * k + 1 := by change m21.val = m2.val + 1 at hm21v; omega
      have hhi := array_index_ok lvl2 m21 (by rw [lvl2.property]; change m21.val < 8; omega)
      have hlo := array_index_ok lvl2 m2 (by rw [lvl2.property]; change m2.val < 8; omega)
      obtain ⟨r, hr, hr1, hr2⟩ := cmp_pair_spec S hq 4#usize (by decide)
        (lvl2.val[m21.val]'(by rw [lvl2.property]; change m21.val < 8; omega))
        (lvl2.val[m2.val]'(by rw [lvl2.property]; change m2.val < 8; omega))
      refine ⟨r, ?_, fun _ => ?_⟩
      · dsimp only [kU] at hm2
        open ihat.redeem.add_range_constraints.closure_2.Insts in
        simp only [
          CoreOpsFunctionFnMutTupleUsizePairQsBitClause0_Mac4QsBitClause0_Mac4.call_mut,
          hm2, hm21, hhi, hlo, hr, bind_ok, uncurry_apply_pair]
      · have hhi_v := hlvl2v m21.val (by change m21.val < 8; omega) (by omega)
        have hlo_v := hlvl2v m2.val (by change m2.val < 8; omega) (by omega)
        dsimp only at hhi_v hlo_v ⊢
        rw [hr1, hr2, hhi_v.1, hhi_v.2, hlo_v.1, hlo_v.2]
        have ht1 :
            cmpTree 1 (fun j : Fin (2 ^ 1) => c ⟨2 * m21.val + j.val, by omega⟩)
              (fun j : Fin (2 ^ 1) => m ⟨2 * m21.val + j.val, by omega⟩) =
            cmpTree 1 (fun j : Fin (2 ^ 1) => c ⟨4 * k + (2 ^ 1 + j.val), by omega⟩)
              (fun j : Fin (2 ^ 1) => m ⟨4 * k + (2 ^ 1 + j.val), by omega⟩) := by
          congr 1 <;> funext j <;> (congr 1; exact Fin.ext (by dsimp only; omega))
        have ht0 :
            cmpTree 1 (fun j : Fin (2 ^ 1) => c ⟨2 * m2.val + j.val, by omega⟩)
              (fun j : Fin (2 ^ 1) => m ⟨2 * m2.val + j.val, by omega⟩) =
            cmpTree 1 (fun j : Fin (2 ^ 1) => c ⟨4 * k + j.val, by omega⟩)
              (fun j : Fin (2 ^ 1) => m ⟨4 * k + j.val, by omega⟩) := by
          congr 1 <;> funext j <;> (congr 1; exact Fin.ext (by dsimp only; omega))
        rw [ht1, ht0]
        constructor <;> (conv_rhs => rw [cmpTree_succ]))
  -- High and low bytes
  have hl4_3 := array_index_ok lvl4 3#usize (by rw [lvl4.property]; decide)
  have hl4_2 := array_index_ok lvl4 2#usize (by rw [lvl4.property]; decide)
  have hl4_1 := array_index_ok lvl4 1#usize (by rw [lvl4.property]; decide)
  have hl4_0 := array_index_ok lvl4 0#usize (by rw [lvl4.property]; decide)
  obtain ⟨⟨lt_hi, eq_hi⟩, hhi_ok, hlt_hi_v, heq_hi_v⟩ := cmp_pair_spec S hq 8#usize (by decide)
    (lvl4.val[3]'(by rw [lvl4.property]; decide)) (lvl4.val[2]'(by rw [lvl4.property]; decide))
  obtain ⟨qb2, hqb2, hqb2v⟩ := S.bit_lift_spec 8#usize
    (lvl4.val[1]'(by rw [lvl4.property]; decide)).1 hq (by decide)
  obtain ⟨qb4, hqb4, hqb4v⟩ := S.bit_mul_spec 8#usize
    (lvl4.val[1]'(by rw [lvl4.property]; decide)).2
    (lvl4.val[0]'(by rw [lvl4.property]; decide)).1 hq (by decide)
  obtain ⟨lt_lo, hlt_lo, hlt_lo_v⟩ := S.bit_add_spec qb2 qb4 hq
  -- eq_hi witness bit + 7 zero padding bits
  obtain ⟨eq_off, heq_off, heq_offv⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_eq)
    (by change 8 * wit_off_eq.val ≤ _; omega)
  have heq_offv' : eq_off.val = 8 * wit_off_eq.val := heq_offv
  obtain ⟨e, he, hev⟩ := S.witness_bit_spec hq (i := eq_off) (by omega)
  obtain ⟨q1, hq1, hinv1, hwit1, hc1⟩ := S.add_bit_constraint_spec e hq (by omega)
  have hpad :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q),
        iter.«end» = 8#usize → iter.start.val ≤ 8 → 8 - iter.start.val = rem →
        S.inv cur → S.wit cur = S.wit q →
        ∃ q2, ihat.redeem.add_range_constraints_loop inst iter cur wit_off_eq = .ok q2 ∧
          S.inv q2 ∧ S.wit q2 = S.wit q ∧
          S.constraints q2 = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun j =>
              if hj : j < 8 then eqByte ⟨j, hj⟩ else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur hend hle hrem hinv hwit
      have hbody : ihat.redeem.add_range_constraints_loop.body inst wit_off_eq iter cur =
          .ok (.done cur) := by
        simp only [ihat.redeem.add_range_constraints_loop.body,
          range_next_none iter (by rw [hend]; change 8 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold ihat.redeem.add_range_constraints_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, hinv, hwit, by simp⟩
    | succ rem ih =>
      intro iter cur hend hle hrem hinv hwit
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 8; omega
      have hj8 : iter.start.val < 8 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := eq_off) (y := iter.start) (by omega)
      obtain ⟨z, hz, hzv⟩ := S.witness_bit_spec hinv (i := idx) (by omega)
      obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec z hinv
      obtain ⟨cur1, hcur1, hinv', hwit', hc'⟩ :=
        S.add_constraint_spec v hinv (by change 1 ≤ S.maxDeg; omega)
      have hbody : ihat.redeem.add_range_constraints_loop.body inst wit_off_eq iter cur =
          .ok (.cont (iter1, cur1)) := by
        simp only [ihat.redeem.add_range_constraints_loop.body, hnext, bind_ok, uncurry_apply_pair,
          heq_off, hidx, hz, hv, hcur1]
      unfold ihat.redeem.add_range_constraints_loop
      rw [loop_cont _ _ _ hbody]
      obtain ⟨q2, hq2, hinv2, hwit2, hc2⟩ :=
        ih iter1 cur1 (hend1.trans hend) (by omega) (by omega) hinv' (hwit'.trans hwit)
      refine ⟨q2, hq2, hinv2, hwit2, ?_⟩
      rw [hc2, hc', hvv, hzv, hwit, hidxv, heq_offv', hst1, List.range'_succ, List.map_cons,
        dite_eq_left hj8, List.append_assoc, List.singleton_append]
  obtain ⟨q2, hq2, hinv2, hwit2, hc2⟩ :=
    hpad 7 { start := 1#usize, «end» := 8#usize } q1 rfl (by decide) (by decide) hinv1 hwit1
  -- Final degree-8 and degree-9 constraints
  obtain ⟨qb5, hqb5, hqb5v⟩ := S.bit_lift_spec 8#usize e hinv2 (by decide)
  obtain ⟨eq_err, heq_err, heq_errv⟩ := S.bit_add_spec eq_hi qb5 hinv2
  obtain ⟨v0, hv0, hv0v⟩ := S.bit_to_val_spec eq_err hinv2
  obtain ⟨q3, hq3, hinv3, hwit3, hc3⟩ :=
    S.add_constraint_spec v0 hinv2 (by change 8 ≤ S.maxDeg; omega)
  obtain ⟨qb6, hqb6, hqb6v⟩ := S.bit_lift_spec 9#usize lt_hi hinv3 (by decide)
  obtain ⟨qb7, hqb7, hqb7v⟩ := S.bit_mul_spec 9#usize e lt_lo hinv3 (by decide)
  obtain ⟨ltW, hltW, hltWv⟩ := S.bit_add_spec qb6 qb7 hinv3
  obtain ⟨lt_err, hlt_err, hlt_errv⟩ := S.bit_add_one_spec ltW hinv3
  obtain ⟨v1, hv1, hv1v⟩ := S.bit_to_val_spec lt_err hinv3
  obtain ⟨q4, hq4, hinv4, hwit4, hc4⟩ := S.add_constraint_spec v1 hinv3 hdeg
  have hhi_tree : S.bitVal lt_hi = (cmpTree 3 (hiByte c) (hiByte m)).lt ∧
      S.bitVal eq_hi = (cmpTree 3 (hiByte c) (hiByte m)).eq := by
    have h3 := hlvl4v 3 (by decide) (by decide)
    have h2 := hlvl4v 2 (by decide) (by decide)
    dsimp only at h3 h2
    rw [hlt_hi_v, heq_hi_v, h3.1, h3.2, h2.1, h2.2]
    have ht3 :
        cmpTree 2 (fun j : Fin (2 ^ 2) => c ⟨4 * 3 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => m ⟨4 * 3 + j.val, by omega⟩) =
        cmpTree 2 (fun j : Fin (2 ^ 2) => hiByte c ⟨2 ^ 2 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => hiByte m ⟨2 ^ 2 + j.val, by omega⟩) := by
      congr 1 <;> funext j <;> (dsimp only [hiByte]; congr 1; exact Fin.ext (by dsimp only; omega))
    have ht2 :
        cmpTree 2 (fun j : Fin (2 ^ 2) => c ⟨4 * 2 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => m ⟨4 * 2 + j.val, by omega⟩) =
        cmpTree 2 (fun j : Fin (2 ^ 2) => hiByte c ⟨j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => hiByte m ⟨j.val, by omega⟩) := by
      congr 1
    rw [ht3, ht2]
    constructor <;> (conv_rhs => rw [cmpTree_succ])
  have hlo_tree : S.bitVal lt_lo = (cmpTree 3 (loByte c) (loByte m)).lt := by
    have h1 := hlvl4v 1 (by decide) (by decide)
    have h0 := hlvl4v 0 (by decide) (by decide)
    dsimp only at h1 h0
    rw [hlt_lo_v, hqb2v, hqb4v, h1.1, h1.2, h0.1]
    have ht1 :
        cmpTree 2 (fun j : Fin (2 ^ 2) => c ⟨4 * 1 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => m ⟨4 * 1 + j.val, by omega⟩) =
        cmpTree 2 (fun j : Fin (2 ^ 2) => loByte c ⟨2 ^ 2 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => loByte m ⟨2 ^ 2 + j.val, by omega⟩) := by
      congr 1
    have ht0 :
        cmpTree 2 (fun j : Fin (2 ^ 2) => c ⟨4 * 0 + j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => m ⟨4 * 0 + j.val, by omega⟩) =
        cmpTree 2 (fun j : Fin (2 ^ 2) => loByte c ⟨j.val, by omega⟩)
          (fun j : Fin (2 ^ 2) => loByte m ⟨j.val, by omega⟩) := by
      congr 1
      · funext j; dsimp only [loByte]; congr 1; exact Fin.ext (by dsimp only; omega)
      · funext j; dsimp only [loByte]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [ht1, ht0]
    conv_rhs => rw [cmpTree_succ, cmpPair_lt]
  have he_eq : S.bitVal e = eqByte 0 := by
    rw [hev, heq_offv']; simp only [eqByte, Fin.val_zero, Nat.add_zero]
  refine ⟨q4, ?_, hinv4, hwit4.trans (hwit3.trans hwit2), ?_⟩
  · have hl4_3' : lvl4.index_usize 3#usize = .ok (lvl4.val[3]'(by rw [lvl4.property]; decide)) :=
      hl4_3
    have hl4_2' : lvl4.index_usize 2#usize = .ok (lvl4.val[2]'(by rw [lvl4.property]; decide)) :=
      hl4_2
    have hl4_1' : lvl4.index_usize 1#usize = .ok (lvl4.val[1]'(by rw [lvl4.property]; decide)) :=
      hl4_1
    have hl4_0' : lvl4.index_usize 0#usize = .ok (lvl4.val[0]'(by rw [lvl4.property]; decide)) :=
      hl4_0
    rcases h1p : (lvl4.val[1]'(by rw [lvl4.property]; decide)) with ⟨qb, qb1⟩
    rcases h0p : (lvl4.val[0]'(by rw [lvl4.property]; decide)) with ⟨qb3, qb3'⟩
    rw [h1p] at hl4_1' hqb2 hqb4
    rw [h0p] at hl4_0' hqb4
    simp only [ihat.redeem.add_range_constraints, hlvl1, hlvl2, hlvl4, hl4_3', hl4_2', hhi_ok,
      hl4_1', hqb2, hl4_0', hqb4, hlt_lo, heq_off, he, hq1, hq2, hqb5, heq_err, hv0, hq3,
      hqb6, hqb7, hltW, hlt_err, hv1, hq4, bind_ok, uncurry_apply_pair]
  · rw [hc4, hc3, hc2, hc1, hv1v, hlt_errv, hltWv, hqb6v, hqb7v, hv0v, heq_errv, hqb5v,
      hhi_tree.1, hhi_tree.2, hlo_tree, he_eq]
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, rangeCheck16Deg9EqRes,
      rangeCheck16Deg9LtRes]
    rfl

/-- Exact `ZMod 2` equivalence of `ihat.redeem.add_range_constraints`: the 10 emitted constraints
all vanish iff `bitsToNat 16 c < max_shows.val` AND
`eqByte = encodeEqHi c (u16ToBitString max_shows)`. -/
theorem add_range_constraints_iff {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q} (hq : S.inv q)
    (wit_off_show_index wit_off_eq : Std.Usize) (max_shows : Std.U16)
    (hwit_show : 8 * wit_off_show_index.val + 16 ≤ S.witLen)
    (hbound_show : 8 * wit_off_show_index.val + 15 ≤ Usize.max)
    (hwit_eq : 8 * wit_off_eq.val + 8 ≤ S.witLen)
    (hbound_eq : 8 * wit_off_eq.val + 7 ≤ Usize.max)
    (hdeg : 9 ≤ S.maxDeg) :
    let c : Fin 16 → ZMod 2 := fun i => S.wit q (8 * wit_off_show_index.val + i.val)
    let eqByte : Fin 8 → ZMod 2 := fun i => S.wit q (8 * wit_off_eq.val + i.val)
    ∃ q' newC,
      ihat.redeem.add_range_constraints inst q wit_off_show_index wit_off_eq max_shows = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ v ∈ newC, v = 0) ↔
        bitsToNat 16 c < max_shows.val ∧ eqByte = encodeEqHi c (u16ToBitString max_shows)) := by
  dsimp only
  let c : Fin 16 → ZMod 2 := fun i => S.wit q (8 * wit_off_show_index.val + i.val)
  let eqByte : Fin 8 → ZMod 2 := fun i => S.wit q (8 * wit_off_eq.val + i.val)
  obtain ⟨q', hok, hinv', hwit', hc'⟩ :=
    add_range_constraints_spec S hq wit_off_show_index wit_off_eq max_shows
      hwit_show hbound_show hwit_eq hbound_eq hdeg
  refine ⟨q', _, hok, hinv', hwit', hc', ?_⟩
  rw [← equivFin_u16ToBitString max_shows,
    ← rangeCheck16Deg9_iff c (u16ToBitString max_shows) eqByte]
  simp only [rangeCheck16Deg9, flagByteConstraints_iff, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, heq, hlt⟩
    refine ⟨⟨zmod2_eq_zero_or_one _, fun i hi => ?_⟩, heq, hlt⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  · rintro ⟨⟨_, hpad⟩, heq, hlt⟩
    refine ⟨?_, hpad 1 (by decide), hpad 2 (by decide), hpad 3 (by decide),
      hpad 4 (by decide), hpad 5 (by decide), hpad 6 (by decide), hpad 7 (by decide), heq, hlt⟩
    change eqByte 0 * (eqByte 0 + 1) = 0
    rcases zmod2_eq_zero_or_one (eqByte 0) with h | h <;> rw [h] <;> decide

/-! ### 4. One-hot Anchor selector (`ihat::{selector_bytes, encode_selector, ...}`) -/

/-- `ihat.selector_bytes n` equals `oneHotSelectorBytes n.val = (n.val + 7) / 8`. -/
theorem selector_bytes_spec (n : Std.Usize) :
    ∃ z, ihat.selector_bytes n = .ok z ∧ z.val = oneHotSelectorBytes n.val := by
  unfold ihat.selector_bytes
  obtain ⟨z, hz, hlo, hhi⟩ := spec_elim (core.num.Usize.div_ceil.spec_bounds n 8#usize (by decide))
  refine ⟨z, hz, ?_⟩
  unfold oneHotSelectorBytes
  change z.val * 8 < n.val + 8 at hhi
  change n.val ≤ z.val * 8 at hlo
  omega

/-- `ihat.encode_selector b num_anchors idx` (for zero-initialized `b` of length
`≥ ⌈num_anchors / 8⌉` and `idx < num_anchors`) sets exactly bit `idx` and leaves all other bits
(including padding bits) zero, matching `encodeOneHot`. -/
theorem encode_selector_spec (b : Slice Std.U8) (num_anchors idx : Std.Usize)
    (hlen : oneHotSelectorBytes num_anchors.val ≤ b.val.length)
    (hidx : idx.val < num_anchors.val)
    (hzero : ∀ j : Fin b.val.length, b.val[j.val] = 0#u8) :
    ∃ b', ihat.encode_selector b num_anchors idx = .ok b' ∧
      ∃ hlen' : b'.val.length = b.val.length,
      ∀ (u : Fin (8 * oneHotSelectorBytes num_anchors.val)),
        (if (b'.val[u.val / 8]'(by omega)).val.testBit (u.val % 8) then (1 : ZMod 2) else 0) =
          encodeOneHot num_anchors.val idx.val u := by
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Slice Std.U8),
        iter.«end» = num_anchors → iter.start.val ≤ num_anchors.val →
        num_anchors.val - iter.start.val = rem → cur.val.length = b.val.length →
        (∀ (k : ℕ) (hk : k < 8 * cur.val.length),
          (cur.val[k / 8]'(by omega)).val.testBit (k % 8) =
            decide (k < iter.start.val ∧ k = idx.val)) →
        ∃ b', ihat.encode_selector_loop iter cur idx = .ok b' ∧
          b'.val.length = b.val.length ∧
          ∀ (k : ℕ) (hk : k < 8 * b'.val.length),
            (b'.val[k / 8]'(by omega)).val.testBit (k % 8) =
              decide (k < num_anchors.val ∧ k = idx.val) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur hend hle hrem hclen hcur
      have hst : iter.start.val = num_anchors.val := by omega
      have hbody : ihat.encode_selector_loop.body idx iter cur = .ok (.done cur) := by
        simp only [ihat.encode_selector_loop.body,
          range_next_none iter (by rw [hend]; omega), bind_ok, uncurry_apply_pair]
      unfold ihat.encode_selector_loop
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, hclen, fun k hk => by rw [hcur k hk, hst]⟩
    | succ rem ih =>
      intro iter cur hend hle hrem hclen hcur
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; omega
      have hult : iter.start.val < num_anchors.val := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨r8, hr8, hr8v⟩ := usize_rem_ok iter.start (y := 8#usize) (by decide)
      have hr8v' : r8.val = iter.start.val % 8 := hr8v
      obtain ⟨q8, hq8, hq8v⟩ := usize_div_ok iter.start (y := 8#usize) (by decide)
      have hq8v' : q8.val = iter.start.val / 8 := hq8v
      have hshl : 1#u8 <<< r8 = .ok (UScalar.mk (ty := .U8) ((1#u8).bv.shiftLeft r8.val)) := by
        change UScalar.shiftLeft 1#u8 r8.val = _
        have hrlt : r8.val < UScalarTy.U8.numBits := by
          change r8.val < 8; omega
        simp only [UScalar.shiftLeft, hrlt, ↓reduceIte]
      have hq8_lt : q8.val < cur.val.length := by
        have : oneHotSelectorBytes num_anchors.val = (num_anchors.val + 7) / 8 := rfl
        omega
      have hget := slice_index_ok cur q8 hq8_lt
      have hcast_eq : (UScalar.cast .U64 iter.start == UScalar.cast .U64 idx) =
          decide (iter.start.val = idx.val) := by
        have hnb : UScalarTy.Usize.numBits ≤ 64 := by
          change System.Platform.numBits ≤ 64
          rcases System.Platform.numBits_eq with h | h <;> omega
        have h1 : (UScalar.cast .U64 iter.start : Std.U64).val = iter.start.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le iter.start.hmax
            (Nat.pow_le_pow_right (by decide) hnb))
        have h2 : (UScalar.cast .U64 idx : Std.U64).val = idx.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le idx.hmax
            (Nat.pow_le_pow_right (by decide) hnb))
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq]
        constructor
        · intro h; have := congrArg UScalar.val h; omega
        · intro h; apply UScalar.eq_of_val_eq; omega
      let mask : Std.U8 :=
        if decide (iter.start.val = idx.val) then
          UScalar.mk (ty := .U8) ((1#u8).bv.shiftLeft r8.val)
        else 0#u8
      let cur1 := cur.set q8 ((cur.val[q8.val]'hq8_lt) ||| mask)
      have hupd : Slice.update cur q8 ((cur.val[q8.val]'hq8_lt) ||| mask) = .ok cur1 := by
        obtain ⟨z, hz, rfl⟩ := spec_elim (Slice.update_spec cur q8 _ hq8_lt)
        exact hz
      have hbody : ihat.encode_selector_loop.body idx iter cur = .ok (.cont (iter1, cur1)) := by
        simp only [ihat.encode_selector_loop.body, hnext, bind_ok, uncurry_apply_pair, lift,
          U64.Insts.SubtleConstantTimeEq.ct_eq, hcast_eq, hr8, hshl,
          U8.Insts.SubtleConditionallySelectable.conditional_select, hq8, hget]
        dsimp only [mask, cur1] at hupd ⊢
        rw [hupd, bind_ok]
      unfold ihat.encode_selector_loop
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 cur1 (hend1.trans hend) (by omega) (by omega)
        (by rw [Slice.set_val_eq, List.length_set]; exact hclen)
      intro k hk
      have hk_cur : k < 8 * cur.val.length := by
        rw [Slice.set_val_eq, List.length_set] at hk; exact hk
      by_cases hbyte : k / 8 = q8.val
      · have hset : (cur1.val[k / 8]'(by omega)) = (cur.val[q8.val]'hq8_lt) ||| mask := by
          simp only [cur1, Slice.set_val_eq, List.getElem_set, hbyte, ↓reduceIte]
        rw [hset, UScalar.val_or, Nat.testBit_or]
        have hcur_k : (cur.val[q8.val]'hq8_lt).val.testBit (k % 8) =
            decide (k < iter.start.val ∧ k = idx.val) := by
          have := hcur k hk_cur
          rwa [show cur.val[k / 8]'(by omega) = cur.val[q8.val]'hq8_lt by congr 1] at this
        rw [hcur_k]
        by_cases hkeq : k = iter.start.val
        · subst hkeq
          have hbit_mask : mask.val.testBit (iter.start.val % 8) =
              decide (iter.start.val = idx.val) := by
            dsimp only [mask]
            split_ifs with heq
            · rw [heq]
              change ((1#u8).bv.shiftLeft r8.val).toNat.testBit (iter.start.val % 8) = true
              rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                Nat.testBit_mod_two_pow]
              change (decide (iter.start.val % 8 < 8) &&
                (1 * 2 ^ r8.val).testBit (iter.start.val % 8)) = true
              rw [decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
                Nat.testBit_mul_two_pow, hr8v', decide_eq_true (le_refl _), Nat.sub_self]
              decide
            · rw [Bool.eq_false_iff.mpr heq]; simp
          rw [hbit_mask]
          have h1 : decide (iter.start.val < iter.start.val ∧ iter.start.val = idx.val) = false :=
            decide_eq_false (by omega)
          have h2 : decide (iter.start.val < iter1.start.val ∧ iter.start.val = idx.val) =
              decide (iter.start.val = idx.val) := by
            rw [hst1]; apply Bool.eq_iff_iff.mpr; simp
          rw [h1, h2, Bool.false_or]
        · have hmod_ne : k % 8 ≠ iter.start.val % 8 := by omega
          have hbit_mask : mask.val.testBit (k % 8) = false := by
            dsimp only [mask]
            split_ifs with heq
            · change ((1#u8).bv.shiftLeft r8.val).toNat.testBit (k % 8) = false
              rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                Nat.testBit_mod_two_pow]
              change (decide (k % 8 < 8) && (1 * 2 ^ r8.val).testBit (k % 8)) = false
              rw [decide_eq_true (Nat.mod_lt _ (by decide)), Bool.true_and,
                Nat.testBit_mul_two_pow, hr8v']
              by_cases hle' : iter.start.val % 8 ≤ k % 8
              · rw [decide_eq_true hle', Bool.true_and]
                have hpos : 1 ≤ k % 8 - iter.start.val % 8 := by omega
                exact Nat.testBit_lt_two_pow (by
                  calc 1 < 2 ^ 1 := by decide
                    _ ≤ 2 ^ (k % 8 - iter.start.val % 8) := Nat.pow_le_pow_right (by decide) hpos)
              · rw [decide_eq_false hle', Bool.false_and]
            · simp
          rw [hbit_mask, Bool.or_false]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, hst1]; omega
      · have hset : (cur1.val[k / 8]'(by omega)) = cur.val[k / 8]'(by omega) := by
          simp only [cur1, Slice.set_val_eq, List.getElem_set, show q8.val ≠ k / 8 by omega,
            ↓reduceIte]
        rw [hset, hcur k hk_cur]
        have hkne : k ≠ iter.start.val := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, hst1]; omega
  obtain ⟨b', hb', hlen', hbits'⟩ :=
    hloop num_anchors.val { start := 0#usize, «end» := num_anchors } b rfl (Nat.zero_le _)
      (Nat.sub_zero _) rfl (fun k hk => by
        rw [hzero ⟨k / 8, by omega⟩]; simp)
  refine ⟨b', hb', hlen', fun u => ?_⟩
  rw [hbits' u.val (by omega)]
  unfold encodeOneHot
  by_cases heq : u.val = idx.val
  · simp [heq, hidx]
  · simp [heq]

/-- `ihat.add_selector_constraints` returns the `num_anchors` selector wires and appends:
1. `b_u * (b_u + 1)` for `u < num_anchors`,
2. `b_u` for padding bits `num_anchors ≤ u < 8 * ⌈num_anchors / 8⌉`,
3. `prefixXor b u * b_{u+1}` for `u < num_anchors - 1`,
4. `prefixXor b (num_anchors - 1) + 1`. -/
theorem add_selector_constraints_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (num_anchors wit_off_b : Std.Usize) (hpos : 0 < num_anchors.val)
    (hwit : 8 * wit_off_b.val + 8 * oneHotSelectorBytes num_anchors.val ≤ S.witLen)
    (hbound : 8 * wit_off_b.val + 8 * oneHotSelectorBytes num_anchors.val ≤ Usize.max)
    (hdeg : 2 ≤ S.maxDeg) :
    let tot := 8 * oneHotSelectorBytes num_anchors.val
    let bAll : Fin tot → F := fun u => S.wit q (8 * wit_off_b.val + u.val)
    let bN : Fin num_anchors.val → F := fun u => bAll ⟨u.val, by
      dsimp only [tot]; exact lt_of_lt_of_le u.isLt (by unfold oneHotSelectorBytes; omega)⟩
    ∃ bVec q', ihat.add_selector_constraints inst q num_anchors wit_off_b = .ok (bVec, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      (∃ hlen : bVec.val.length = num_anchors.val,
        ∀ u : Fin num_anchors.val, S.bitVal (bVec.val[u.val]'(by omega)) = bN u) ∧
      S.constraints q' = S.constraints q ++
        (List.ofFn (fun u : Fin num_anchors.val => bN u * (bN u + 1))) ++
        (List.range' num_anchors.val (tot - num_anchors.val)).map
          (fun u => S.wit q (8 * wit_off_b.val + u)) ++
        (List.ofFn (fun u : Fin (num_anchors.val - 1) =>
          prefixXor bN ⟨u.val, by omega⟩ * bN ⟨u.val + 1, by omega⟩)) ++
        [prefixXor bN ⟨num_anchors.val - 1, by omega⟩ + 1] := by
  dsimp only
  let tot := 8 * oneHotSelectorBytes num_anchors.val
  let bAll : Fin tot → F := fun u => S.wit q (8 * wit_off_b.val + u.val)
  let bN : Fin num_anchors.val → F := fun u => bAll ⟨u.val, by
    dsimp only [tot]; exact lt_of_lt_of_le u.isLt (by unfold oneHotSelectorBytes; omega)⟩
  obtain ⟨sb, hsb, hsbv⟩ := selector_bytes_spec num_anchors
  obtain ⟨totU, htotU, htotUv⟩ := usize_mul_ok (x := 8#usize) (y := sb)
    (by change 8 * sb.val ≤ _; omega)
  have htot_eq : totU.val = tot := by change totU.val = 8 * sb.val at htotUv; omega
  obtain ⟨boff, hboff, hboffv⟩ := usize_mul_ok (x := 8#usize) (y := wit_off_b)
    (by change 8 * wit_off_b.val ≤ _; omega)
  have hboffv' : boff.val = 8 * wit_off_b.val := hboffv
  -- Loop 0: collect b[0..num_anchors] with bit constraints
  have hloop0 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q)
        (b : alloc.vec.Vec (voleith.qs.QsBit Mac 1#usize)),
        iter.«end» = num_anchors → (hle : iter.start.val ≤ num_anchors.val) →
        num_anchors.val - iter.start.val = rem → S.inv cur → S.wit cur = S.wit q →
        (hblen : b.val.length = iter.start.val) →
        (∀ (j : ℕ) (hj : j < iter.start.val),
          S.bitVal (b.val[j]'(by omega)) = bN ⟨j, by omega⟩) →
        ∃ q1 b1, ihat.add_selector_constraints_loop0 inst iter cur wit_off_b b = .ok (q1, b1) ∧
          S.inv q1 ∧ S.wit q1 = S.wit q ∧
          (∃ hb1len : b1.val.length = num_anchors.val,
            ∀ u : Fin num_anchors.val, S.bitVal (b1.val[u.val]'(by omega)) = bN u) ∧
          S.constraints q1 = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun u =>
              if hu : u < num_anchors.val then bN ⟨u, hu⟩ * (bN ⟨u, hu⟩ + 1) else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur b hend hle hrem hinv hwit hblen hbv
      have hst : iter.start.val = num_anchors.val := by omega
      have hbody : ihat.add_selector_constraints_loop0.body inst wit_off_b iter cur b =
          .ok (.done (cur, b)) := by
        simp only [ihat.add_selector_constraints_loop0.body,
          range_next_none iter (by rw [hend]; omega), bind_ok, uncurry_apply_pair]
      unfold ihat.add_selector_constraints_loop0
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, b, rfl, hinv, hwit, ⟨by omega, fun u => hbv u.val (by omega)⟩, by simp⟩
    | succ rem ih =>
      intro iter cur b hend hle hrem hinv hwit hblen hbv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; omega
      have hult : iter.start.val < num_anchors.val := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := boff) (y := iter.start) (by
        have : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
        omega)
      obtain ⟨bu, hbu, hbuv⟩ := S.witness_bit_spec hinv (i := idx) (by
        have : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
        omega)
      obtain ⟨cur1, hcur1, hinv1, hwit1, hc1⟩ := S.add_bit_constraint_spec bu hinv hdeg
      obtain ⟨b1, hb1, hb1v⟩ := vec_push_ok b bu (by
        have : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
        omega)
      have hbody : ihat.add_selector_constraints_loop0.body inst wit_off_b iter cur b =
          .ok (.cont (iter1, cur1, b1)) := by
        simp only [ihat.add_selector_constraints_loop0.body, hnext, bind_ok, uncurry_apply_pair,
          hboff, hidx, hbu, hcur1, hb1]
      unfold ihat.add_selector_constraints_loop0
      rw [loop_cont _ _ _ hbody]
      have hbu_eq : S.bitVal bu = bN ⟨iter.start.val, hult⟩ := by
        rw [hbuv, hwit, hidxv, hboffv']
      obtain ⟨q1, b2, hres, hinv', hwit', ⟨hb2len, hb2v⟩, hc'⟩ :=
        ih iter1 cur1 b1 (hend1.trans hend) (by omega) (by omega) hinv1 (hwit1.trans hwit)
          (by rw [hb1v, List.length_append, hblen]; simp [hst1])
          (fun j hj => by
            by_cases hji : j < iter.start.val
            · have hlt_b : j < b.val.length := by omega
              simp only [hb1v, List.getElem_append_left hlt_b]
              exact hbv j hji
            · have hjeq : j = iter.start.val := by omega
              subst hjeq
              have hge : b.val.length ≤ iter.start.val := by omega
              simp only [hb1v, List.getElem_append_right hge, hblen, Nat.sub_self,
                List.getElem_cons_zero]
              exact hbu_eq)
      refine ⟨q1, b2, hres, hinv', hwit', ⟨hb2len, hb2v⟩, ?_⟩
      rw [hc', hc1, hbu_eq, hst1, List.range'_succ, List.map_cons, dite_eq_left hult,
        List.append_assoc, List.singleton_append]
  -- Loop 1: zero-padding bits num_anchors..tot
  have hloop1 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q),
        iter.«end» = totU → iter.start.val ≤ tot → tot - iter.start.val = rem →
        S.inv cur → S.wit cur = S.wit q →
        ∃ q2, ihat.add_selector_constraints_loop1 inst iter cur wit_off_b = .ok q2 ∧
          S.inv q2 ∧ S.wit q2 = S.wit q ∧
          S.constraints q2 = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun u => S.wit q (8 * wit_off_b.val + u)) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur hend hle hrem hinv hwit
      have hbody : ihat.add_selector_constraints_loop1.body inst wit_off_b iter cur =
          .ok (.done cur) := by
        simp only [ihat.add_selector_constraints_loop1.body,
          range_next_none iter (by rw [hend, htot_eq]; omega), bind_ok, uncurry_apply_pair]
      unfold ihat.add_selector_constraints_loop1
      rw [loop_done _ _ _ hbody]
      exact ⟨cur, rfl, hinv, hwit, by simp⟩
    | succ rem ih =>
      intro iter cur hend hle hrem hinv hwit
      have hlt : iter.start.val < iter.«end».val := by rw [hend, htot_eq]; omega
      have hult : iter.start.val < tot := by rw [hend, htot_eq] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := boff) (y := iter.start) (by omega)
      obtain ⟨bu, hbu, hbuv⟩ := S.witness_bit_spec hinv (i := idx) (by omega)
      obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec bu hinv
      obtain ⟨cur1, hcur1, hinv1, hwit1, hc1⟩ :=
        S.add_constraint_spec v hinv (by change 1 ≤ S.maxDeg; omega)
      have hbody : ihat.add_selector_constraints_loop1.body inst wit_off_b iter cur =
          .ok (.cont (iter1, cur1)) := by
        simp only [ihat.add_selector_constraints_loop1.body, hnext, bind_ok, uncurry_apply_pair,
          hboff, hidx, hbu, hv, hcur1]
      unfold ihat.add_selector_constraints_loop1
      rw [loop_cont _ _ _ hbody]
      obtain ⟨q2, hq2, hinv', hwit', hc'⟩ :=
        ih iter1 cur1 (hend1.trans hend) (by omega) (by omega) hinv1 (hwit1.trans hwit)
      refine ⟨q2, hq2, hinv', hwit', ?_⟩
      rw [hc', hc1, hvv, hbuv, hwit, hidxv, hboffv', hst1, List.range'_succ, List.map_cons,
        List.append_assoc, List.singleton_append]
  -- Loop 2: prefix-XOR pairwise exclusion
  obtain ⟨q1, b1, hl0, hinv1, hwit1, ⟨hb1len, hb1v⟩, hc1⟩ :=
    hloop0 num_anchors.val { start := 0#usize, «end» := num_anchors } q
      (alloc.vec.Vec.with_capacity (voleith.qs.QsBit Mac 1#usize) num_anchors)
      rfl (Nat.zero_le _) (Nat.sub_zero _) hq rfl (by simp [alloc.vec.Vec.with_capacity])
      (fun _ hj => by change _ < 0 at hj; omega)
  have hle_tot : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
  obtain ⟨q2, hl1, hinv2, hwit2, hc2⟩ :=
    hloop1 (tot - num_anchors.val) { start := num_anchors, «end» := totU } q1
      rfl hle_tot rfl hinv1 hwit1
  obtain ⟨nm1, hnm1, hnm1v⟩ := usize_sub_ok (x := num_anchors) (y := 1#usize)
    (by change 1 ≤ num_anchors.val; omega)
  have hnm1v' : nm1.val = num_anchors.val - 1 := hnm1v
  have hloop2 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (cur : Q)
        (pre : voleith.qs.QsBit Mac 1#usize),
        iter.«end» = nm1 → (hle : iter.start.val ≤ num_anchors.val - 1) →
        (num_anchors.val - 1) - iter.start.val = rem → S.inv cur → S.wit cur = S.wit q →
        S.bitVal pre = prefixXor bN ⟨iter.start.val, by omega⟩ →
        ∃ q3 pre1, ihat.add_selector_constraints_loop2 inst iter cur b1 pre = .ok (q3, pre1) ∧
          S.inv q3 ∧ S.wit q3 = S.wit q ∧
          S.bitVal pre1 = prefixXor bN ⟨num_anchors.val - 1, by omega⟩ ∧
          S.constraints q3 = S.constraints cur ++
            (List.range' iter.start.val rem).map (fun u =>
              if hu : u + 1 < num_anchors.val then
                prefixXor bN ⟨u, by omega⟩ * bN ⟨u + 1, hu⟩
              else 0) := by
    intro rem
    induction rem with
    | zero =>
      intro iter cur pre hend hle hrem hinv hwit hpre
      have hst : iter.start.val = num_anchors.val - 1 := by omega
      have hbody : ihat.add_selector_constraints_loop2.body inst b1 iter cur pre =
          .ok (.done (cur, pre)) := by
        simp only [ihat.add_selector_constraints_loop2.body,
          range_next_none iter (by rw [hend, hnm1v']; omega), bind_ok, uncurry_apply_pair]
      unfold ihat.add_selector_constraints_loop2
      rw [loop_done _ _ _ hbody]
      refine ⟨cur, pre, rfl, hinv, hwit, ?_, by simp⟩
      rw [hpre]; congr 1; exact Fin.ext hst
    | succ rem ih =>
      intro iter cur pre hend hle hrem hinv hwit hpre
      have hlt : iter.start.val < iter.«end».val := by rw [hend, hnm1v']; omega
      have hu1 : iter.start.val + 1 < num_anchors.val := by rw [hend, hnm1v'] at hlt; omega
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨up1, hup1, hup1v⟩ := usize_add_ok (x := iter.start) (y := 1#usize)
        (by
          have hna : num_anchors.val ≤ Usize.max := by
            rw [Usize.max_def, Usize.numBits_eq]
            have h := num_anchors.hmax
            change num_anchors.val < 2 ^ System.Platform.numBits at h
            omega
          change iter.start.val + 1 ≤ Usize.max; omega)
      have hup1v' : up1.val = iter.start.val + 1 := by
        change up1.val = iter.start.val + 1 at hup1v; exact hup1v
      have hb_get := vec_index_ok b1 up1 (by rw [hb1len]; omega)
      obtain ⟨p, hp, hpv⟩ :=
        S.bit_mul_spec 2#usize pre (b1.val[up1.val]'(by omega)) hinv (by decide)
      obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec p hinv
      obtain ⟨cur1, hcur1, hinv', hwit', hc'⟩ := S.add_constraint_spec v hinv hdeg
      obtain ⟨pre1, hpre1, hpre1v⟩ := S.bit_add_spec pre (b1.val[up1.val]'(by omega)) hinv'
      have hbody : ihat.add_selector_constraints_loop2.body inst b1 iter cur pre =
          .ok (.cont (iter1, cur1, pre1)) := by
        simp only [ihat.add_selector_constraints_loop2.body, hnext, bind_ok, uncurry_apply_pair,
          hup1, hb_get, hp, hv, hcur1, hpre1]
      unfold ihat.add_selector_constraints_loop2
      rw [loop_cont _ _ _ hbody]
      have hbu1 : S.bitVal (b1.val[up1.val]'(by omega)) = bN ⟨iter.start.val + 1, hu1⟩ := by
        have := hb1v ⟨up1.val, by omega⟩
        rw [this]; congr 1; exact Fin.ext hup1v'
      have hpre1_eq : S.bitVal pre1 = prefixXor bN ⟨iter1.start.val, by omega⟩ := by
        rw [hpre1v, hpre, hbu1]
        have hfin : (⟨iter1.start.val, by omega⟩ : Fin num_anchors.val) =
            ⟨iter.start.val + 1, hu1⟩ := Fin.ext hst1
        rw [hfin, prefixXor_succ bN hu1]
      obtain ⟨q3, pre2, hres, hinv3, hwit3, hpre2v, hc3⟩ :=
        ih iter1 cur1 pre1 (hend1.trans hend) (by omega) (by omega) hinv' (hwit'.trans hwit)
          hpre1_eq
      refine ⟨q3, pre2, hres, hinv3, hwit3, hpre2v, ?_⟩
      rw [hc3, hc', hvv, hpv, hpre, hbu1, hst1, List.range'_succ, List.map_cons, dite_eq_left hu1,
        List.append_assoc, List.singleton_append]
  have hb0_get := vec_index_ok b1 0#usize (by change 0 < b1.val.length; omega)
  have hpre0 : S.bitVal (b1.val[0]'(by omega)) = prefixXor bN ⟨0, hpos⟩ := by
    rw [hb1v ⟨0, hpos⟩]
    unfold prefixXor
    rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin num_anchors.val)]
    · simp
    · intro j _ hne
      have hnot : ¬ j ≤ ⟨0, hpos⟩ := by
        intro hle; apply hne; exact Fin.ext (Nat.eq_zero_of_le_zero hle)
      simp [hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  obtain ⟨q3, pre1, hl2, hinv3, hwit3, hpre1v, hc3⟩ :=
    hloop2 (num_anchors.val - 1) { start := 0#usize, «end» := nm1 } q2 (b1.val[0]'(by omega))
      rfl (Nat.zero_le _) (Nat.sub_zero _) hinv2 hwit2 hpre0
  obtain ⟨w, hw, hwv⟩ := S.bit_add_one_spec pre1 hinv3
  obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec w hinv3
  obtain ⟨q4, hq4, hinv4, hwit4, hc4⟩ :=
    S.add_constraint_spec v hinv3 (by change 1 ≤ S.maxDeg; omega)
  refine ⟨b1, q4, ?_, hinv4, hwit4.trans hwit3, ⟨hb1len, hb1v⟩, ?_⟩
  · have hb0_get' :
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (voleith.qs.QsBit Mac 1#usize))
          b1 0#usize = .ok (b1.val[0]'(by omega)) := hb0_get
    simp only [ihat.add_selector_constraints, hsb, htotU, hl0, hl1, hb0_get', hnm1, hl2, hw, hv,
      hq4, bind_ok, uncurry_apply_pair]
  · rw [hc4, hc3, hc2, hc1, hvv, hwv, hpre1v]
    have hmap0 :
        (List.range' 0 num_anchors.val).map (fun u =>
          if hu : u < num_anchors.val then bN ⟨u, hu⟩ * (bN ⟨u, hu⟩ + 1) else 0) =
        List.ofFn (fun u : Fin num_anchors.val => bN u * (bN u + 1)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
          List.getElem_ofFn]
        have hi' : i < num_anchors.val := by simp only [List.length_ofFn] at hi2; exact hi2
        rw [dite_eq_left hi']
    have hmap2 :
        (List.range' 0 (num_anchors.val - 1)).map (fun u =>
          if hu : u + 1 < num_anchors.val then prefixXor bN ⟨u, by omega⟩ * bN ⟨u + 1, hu⟩
          else 0) =
        List.ofFn (fun u : Fin (num_anchors.val - 1) =>
          prefixXor bN ⟨u.val, by omega⟩ * bN ⟨u.val + 1, by omega⟩) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
          List.getElem_ofFn]
        have hi' : i + 1 < num_anchors.val := by simp only [List.length_ofFn] at hi2; omega
        rw [dite_eq_left hi']
    simp only [show (0#usize).val = 0 from rfl, hmap0, hmap2]
    rfl

/-- Exact characteristic-2 domain equivalence of `ihat.add_selector_constraints`: over ANY
characteristic-2 integral domain `F` (`ZMod 2`, `GF128`, etc.), the emitted constraints vanish iff
the padded selector witness is one-hot at a unique Anchor index `idx < num_anchors`. -/
theorem add_selector_constraints_iff {Q Mac F : Type} [CommRing F] [NoZeroDivisors F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (num_anchors wit_off_b : Std.Usize) (hpos : 0 < num_anchors.val)
    (hwit : 8 * wit_off_b.val + 8 * oneHotSelectorBytes num_anchors.val ≤ S.witLen)
    (hbound : 8 * wit_off_b.val + 8 * oneHotSelectorBytes num_anchors.val ≤ Usize.max)
    (hdeg : 2 ≤ S.maxDeg) :
    let tot := 8 * oneHotSelectorBytes num_anchors.val
    let bAll : Fin tot → F := fun u => S.wit q (8 * wit_off_b.val + u.val)
    ∃ bVec q' newC,
      ihat.add_selector_constraints inst q num_anchors wit_off_b = .ok (bVec, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      ((∀ c ∈ newC, c = 0) ↔
        ∃ idx : Fin num_anchors.val, ∀ u : Fin tot,
          bAll u = if u.val = idx.val then 1 else 0) := by
  dsimp only
  let tot := 8 * oneHotSelectorBytes num_anchors.val
  let bAll : Fin tot → F := fun u => S.wit q (8 * wit_off_b.val + u.val)
  obtain ⟨bVec, q', hok, hinv', hwit', _, hc'⟩ :=
    add_selector_constraints_spec S hq num_anchors wit_off_b hpos hwit hbound hdeg
  rw [List.append_assoc, List.append_assoc, List.append_assoc] at hc'
  refine ⟨bVec, q', _, hok, hinv', hwit', hc', ?_⟩
  rw [← oneHotSelectorConstraints_iff num_anchors.val hpos bAll]
  unfold oneHotSelectorConstraints bitConstraint
  simp only [List.mem_append, List.mem_ofFn, List.mem_map, List.mem_range', List.mem_singleton]
  constructor
  · intro hall
    refine ⟨fun u => hall _ (Or.inl ⟨u, rfl⟩), fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hmem : ∃ a, (∃ i < tot - num_anchors.val, a = num_anchors.val + 1 * i) ∧
          S.wit q (8 * wit_off_b.val + a) = bAll u :=
        ⟨u.val, ⟨u.val - num_anchors.val, by
          have := u.isLt
          have : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
          omega, by omega⟩, rfl⟩
      exact hall _ (Or.inr (Or.inl hmem))
    · exact hall _ (Or.inr (Or.inr (Or.inl ⟨⟨u, by omega⟩, rfl⟩)))
    · exact hall _ (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ⟨hbit, hpad, hpair, hsum⟩ c hc
    rcases hc with ⟨u, rfl⟩ | ⟨a, ⟨i, hi, rfl⟩, rfl⟩ | ⟨u, rfl⟩ | rfl
    · exact hbit u
    · have hlt : num_anchors.val + 1 * i < tot := by
        have : num_anchors.val ≤ tot := by dsimp only [tot]; unfold oneHotSelectorBytes; omega
        omega
      exact hpad ⟨num_anchors.val + 1 * i, hlt⟩ (by dsimp only; omega)
    · exact hpair u.val (by omega)
    · exact hsum

end VoleMoleRefinement
