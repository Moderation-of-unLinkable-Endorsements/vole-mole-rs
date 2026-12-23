/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Gf128AndPolyMul
public import VoleMoleRefinement.VoleMoleCircuits
public import VoleMoleRefinement.Layout
public import CslibFrontier.Crypto.Protocols.AnonymousToken.PoMFRIT.Scheme
import all Aeneas.Std.Alloc.Vec.IntoIter
import Mathlib.Tactic.Ring

/-!
# Refinement of `UOV` RLC and `PoMFRIT` `SigRelation` (`Combination`, `fold_monomials`)

Proves exact equivalence between the Aeneas-extracted Rust UOV RLC and `PoMFRIT` constraint code
in `VoleMoleRust` (`src/uov/mod.rs`, `src/circuit/uov.rs`, `src/blind_sign/mod.rs`) and
`CslibFrontier.Crypto.Protocols.AnonymousToken.{Circuits.UovRlc, PoMFRIT.Scheme}`:

1. **Lookup-table random linear combiner (`src/circuit/uov.rs`)**:
   - `combination_from_coeffs_spec`: `Combination::from_coeffs` builds all `45 × 256` lookup entries
     matching `combineTableEntry (blockToGF128 l[k]) a = blockToGF128 l[k] * embedByte a`.
   - `combination_coeff_spec` and `combination_combine_spec`: `Combination::combine a` computes
     `combineBytes (blockToGF128 ∘ l) (arrayToFixedBytes a)`.
   - `combination_new_spec`: `Combination::new chal2 domain` derives `l` from SHAKE128 on
     `dstHashFrame domain chal2` via `Block::load` and satisfies `CombinationValid`.
2. **Expanded `OV(256, 119, 45)` public-key traversal (`src/uov/mod.rs`)**:
   - `uovMonomialOffset` and `ExpandedUovPublicKey P pk` specify the exact pqov `(P1, P2, P3)`
     `321300`-byte upper-triangular layout.
   - `fold_monomials_spec`: `uov::fold_monomials` visits every upper-triangular pair `(i, j)`
     (`0 ≤ i ≤ j < 119`) in strict row-major order with exact `45`-byte coefficient slice
     `fun k => f256EquivByte (P k i j)`.
3. **Row-factored QuickSilver UOV evaluator (`src/circuit/uov.rs`)**:
   - `qs_eval_combined_public_map_spec`: over any `GF128`-algebra `QsFieldSemantics inst F`
     (including both `GF128` and `MvPolynomial σ GF128`), `qs_eval_combined_public_map` returns a
     degree-`2` wire evaluating to `qsEvalCombinedPublicMap P l s`.
4. **`PoMFRIT` `SigRelation` (`src/blind_sign/mod.rs`)**:
   - `eval_sig_constraint_spec`, `eval_sig_constraint_gf128_eq_pomfritUovRlcResidual`,
     `pomfrit_sig_relation_constraints_gf128_spec`, `pomfrit_sig_relation_hash_instance_spec`,
     and `pomfrit_sig_relation_metadata`, directly connecting the extracted Rust
     `SigRelation::constraints` to `PoMFRIT.pomfritUovRlcResidual` (and hence to
     `pomfritUovRlc_complete` and the `2^-128` soundness error `pomfritUovRlc_soundness_error`).
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.UOV
open Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open Cslib.Crypto.AnonymousToken.PoMFRIT
open vole_mole
open scoped BigOperators

/-! ### Private WP, scalar, range, and loop helpers -/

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

private lemma usize_add_ok {x y : Std.Usize} (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x + y = Result.ok z ∧ z.val = x.val + y.val :=
  spec_elim (Usize.add_spec h)

private lemma usize_mul_ok {x y : Std.Usize} (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Std.Usize, x * y = Result.ok z ∧ z.val = x.val * y.val :=
  spec_elim (Usize.mul_spec h)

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

private lemma array_index_ok {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_usize a i = .ok a.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec a i h)
  exact hx

private lemma vec_index_ok {α : Type*} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  unfold alloc.vec.Vec.index
  obtain ⟨x, hx, rfl⟩ := spec_elim (Slice.index_usize_spec v.slice i h)
  exact hx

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

/-! ### 1. `Combination` lookup-table construction and `combine` refinement -/

/-- Semantic validity invariant for a `circuit.uov.Combination`: `tables` has length `45` and every
entry `(k, a)` equals `blockToGF128 l[k] * embedByte a`. -/
structure CombinationValid (comb : circuit.uov.Combination) : Prop where
  /-- Table list has one `256`-entry table per output equation (`M = 45`). -/
  len : comb.tables.val.length = 45
  /-- Entry `(k, a)` equals `blockToGF128 l[k] * embedByte a`. -/
  entry : ∀ (k : Fin 45) (a : Cslib.Crypto.Byte),
    blockToGF128 ((comb.tables.val[k.val]'(by rw [len]; exact k.isLt)).val[a.val]'(by
      rw [(comb.tables.val[k.val]'(by rw [len]; exact k.isLt)).property]; exact a.isLt)) =
      blockToGF128 (comb.l.val[k.val]'(by rw [comb.l.property]; exact k.isLt)) * embedByte a

/-- Vector of `GF128` RLC coefficients carried by a `circuit.uov.Combination`. -/
@[expose] noncomputable def combinationCoeffs (comb : circuit.uov.Combination) : Fin 45 → GF128 :=
  fun k => blockToGF128 (comb.l.val[k.val]'(by rw [comb.l.property]; exact k.isLt))

private lemma or_two_pow_of_lt {a b : ℕ} (ha : a < 2 ^ b) : a ||| 2 ^ b = a + 2 ^ b := by
  induction b generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    have hdiv : (a ||| 2 ^ (b + 1)) / 2 = (a / 2) ||| 2 ^ b := by
      apply Nat.eq_of_testBit_eq
      intro i
      change ((a ||| 2 ^ (b + 1)) / 2 ^ 1).testBit i = ((a / 2 ^ 1) ||| 2 ^ b).testBit i
      rw [Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two_pow,
        Nat.testBit_two_pow, Nat.testBit_two_pow]
      simp only [show b + 1 = i + 1 ↔ b = i by omega]
    have hmod : (a ||| 2 ^ (b + 1)) % 2 = a % 2 := by
      have ht0 : (a ||| 2 ^ (b + 1)).testBit 0 = a.testBit 0 := by
        rw [Nat.testBit_or, Nat.testBit_two_pow,
          decide_eq_false (by omega : b + 1 ≠ 0), Bool.or_false]
      have hiff : (a ||| 2 ^ (b + 1)) % 2 = 1 ↔ a % 2 = 1 :=
        iff_of_eq (by
          have := congrArg (· = true) ht0
          simpa only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
            decide_eq_true_eq] using this)
      omega
    have hih := ih (a := a / 2) (by rw [Nat.pow_succ] at ha; omega)
    have hdiv2 : (a + 2 ^ (b + 1)) / 2 = a / 2 + 2 ^ b := by rw [Nat.pow_succ]; omega
    have hmod2 : (a + 2 ^ (b + 1)) % 2 = a % 2 := by rw [Nat.pow_succ]; omega
    omega

private lemma combineTableEntry_add_two_pow (lk : GF128) (a b : ℕ) (hb : b < 8)
    (ha : a < 2 ^ b) :
    combineTableEntry lk ⟨a + 2 ^ b, by
      have hpow : 2 ^ b + 2 ^ b ≤ 2 ^ 8 := by
        calc 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
          _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide) (by omega)
      omega⟩ =
      combineTableEntry lk ⟨a, lt_of_lt_of_le ha
        (Nat.pow_le_pow_right (n := 2) (i := b) (j := 8) (by decide) (by omega))⟩ +
        lk * embedBasis ⟨b, hb⟩ := by
  have htb : ∀ j : Fin 8,
      (a + 2 ^ b).testBit j.val = (a.testBit j.val || decide (b = j.val)) := by
    intro j
    rw [← or_two_pow_of_lt ha, Nat.testBit_or, Nat.testBit_two_pow]
  have ha_b : a.testBit b = false := Nat.testBit_lt_two_pow ha
  unfold combineTableEntry
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b, hb⟩ : Fin 8)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b, hb⟩ : Fin 8))]
  have htb_b : (a + 2 ^ b).testBit b = true := by
    simp [htb ⟨b, hb⟩, ha_b]
  simp only [htb_b, ha_b, ↓reduceIte, Bool.false_eq_true, zero_add]
  have hrest :
      ∑ x ∈ Finset.univ.erase (⟨b, hb⟩ : Fin 8),
        (if (a + 2 ^ b).testBit x.val = true then lk * embedBasis x else 0) =
      ∑ x ∈ Finset.univ.erase (⟨b, hb⟩ : Fin 8),
        (if a.testBit x.val = true then lk * embedBasis x else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : b ≠ x.val := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h.symm)
    rw [htb x]
    simp only [decide_eq_false hne, Bool.or_false]
  rw [hrest, add_comm]

open circuit.uov.Combination.from_coeffs.closure.Insts in
private lemma combination_table_build_spec (lk : _root_.voleith.block.Block) :
    ∃ t : Aeneas.Std.Array _root_.voleith.block.Block 256#usize,
      CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut () lk = .ok (t, ()) ∧
      ∀ a : Cslib.Crypto.Byte,
        blockToGF128 (t.val[a.val]'(by rw [t.property]; exact a.isLt)) =
          blockToGF128 lk * embedByte a := by
  obtain ⟨emb, hemb, hembv⟩ := embed_basis_spec
  have hinner :
      ∀ (b : ℕ) (hb : b < 8) (p : _root_.voleith.block.Block)
        (hp : blockToGF128 p = blockToGF128 lk * embedBasis ⟨b, hb⟩)
        (bit : Std.Usize) (hbit : bit.val = 2 ^ b)
        (rem : ℕ) (iter : core.ops.range.Range Std.Usize)
        (t : Aeneas.Std.Array _root_.voleith.block.Block 256#usize),
        iter.«end» = bit → (hle : iter.start.val ≤ 2 ^ b) → 2 ^ b - iter.start.val = rem →
        (∀ (x : ℕ) (hx : x < 2 ^ b + iter.start.val),
          blockToGF128 (t.val[x]'(by
            rw [t.property]
            have : 2 ^ b + 2 ^ b ≤ 2 ^ 8 := by
              calc 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
                _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide)
                  (by omega)
            change x < 256; omega)) =
          combineTableEntry (blockToGF128 lk) ⟨x, by
            have : 2 ^ b + 2 ^ b ≤ 2 ^ 8 := by
              calc 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
                _ ≤ 2 ^ 8 := Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide)
                  (by omega)
            omega⟩) →
        ∃ t',
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0
            iter t p bit = .ok t' ∧
          ∀ (x : ℕ) (hx : x < 2 ^ (b + 1)),
            blockToGF128 (t'.val[x]'(by
              rw [t'.property]
              have : 2 ^ (b + 1) ≤ 2 ^ 8 :=
                Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide) (by omega)
              change x < 256; omega)) =
            combineTableEntry (blockToGF128 lk) ⟨x, lt_of_lt_of_le hx
              (Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide) (by omega))⟩ := by
    intro b hb p hp bit hbit rem
    have hpow2 : 2 ^ (b + 1) ≤ 256 :=
      Nat.pow_le_pow_right (n := 2) (i := b + 1) (j := 8) (by decide) (by omega)
    have hpow_add : 2 ^ b + 2 ^ b = 2 ^ (b + 1) := by ring
    induction rem with
    | zero =>
      intro iter t hend hle hrem ht
      have hbody :
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0.body
            p bit iter t = .ok (.done t) := by
        simp only [
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0.body,
          range_next_none iter (by rw [hend, hbit]; omega), bind_ok, uncurry_apply_pair]
      unfold CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0
      rw [loop_done _ _ _ hbody]
      exact ⟨t, rfl, fun x hx => ht x (by omega)⟩
    | succ rem ih =>
      intro iter t hend hle hrem ht
      have hlt : iter.start.val < iter.«end».val := by rw [hend, hbit]; omega
      have hlt_pow : iter.start.val < 2 ^ b := by rw [hend, hbit] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hget := array_index_ok t iter.start
        (by rw [t.property]; change iter.start.val < 256; omega)
      have hor_val : (iter.start ||| bit).val = iter.start.val + 2 ^ b := by
        rw [UScalar.val_or, hbit]
        exact or_two_pow_of_lt hlt_pow
      let newBlk : _root_.voleith.block.Block :=
        (t.val[iter.start.val]'(by rw [t.property]; change iter.start.val < 256; omega)) ^^^ p
      obtain ⟨t1, hupd, rfl⟩ := spec_elim (Aeneas.Std.Array.update_spec t (iter.start ||| bit)
        newBlk (by rw [Array.length, t.property, hor_val]; change _ < 256; omega))
      have hbody :
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0.body
            p bit iter t = .ok (.cont (iter1, t.set (iter.start ||| bit) newBlk)) := by
        dsimp only [newBlk] at hupd ⊢
        simp only [
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0.body,
          hnext, bind_ok, uncurry_apply_pair, hget,
          _root_.voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor, lift, hupd]
      unfold CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 (t.set (iter.start ||| bit) newBlk) (hend1.trans hend) (by omega) (by omega)
      intro x hx
      by_cases hxeq : x = iter.start.val + 2 ^ b
      · have hset : (t.set (iter.start ||| bit) newBlk).val[x]'(by
            rw [(t.set _ _).property]; change x < 256; omega) = newBlk := by
          simp only [Array.set_val_eq, List.getElem_set, show (iter.start ||| bit).val = x by omega,
            ↓reduceIte]
        rw [hset]
        dsimp only [newBlk]
        rw [blockToGF128_xor, ht iter.start.val (by omega), hp]
        have hfin : (⟨x, by omega⟩ : Cslib.Crypto.Byte) = ⟨iter.start.val + 2 ^ b, by omega⟩ :=
          Fin.ext hxeq
        rw [hfin, combineTableEntry_add_two_pow (blockToGF128 lk) iter.start.val b hb hlt_pow]
      · have hset : (t.set (iter.start ||| bit) newBlk).val[x]'(by
            rw [(t.set _ _).property]; change x < 256; omega) =
            t.val[x]'(by rw [t.property]; change x < 256; omega) := by
          simp only [Array.set_val_eq, List.getElem_set, show (iter.start ||| bit).val ≠ x by omega,
            ↓reduceIte]
        rw [hset]
        exact ht x (by omega)
  have houter :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize)
        (t : Aeneas.Std.Array _root_.voleith.block.Block 256#usize),
        iter.«end» = 8#usize → (hle : iter.start.val ≤ 8) → 8 - iter.start.val = rem →
        (∀ (x : ℕ) (hx : x < 2 ^ iter.start.val),
          blockToGF128 (t.val[x]'(by
            rw [t.property]
            have : 2 ^ iter.start.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hle
            change x < 256; omega)) =
          combineTableEntry (blockToGF128 lk) ⟨x, lt_of_lt_of_le hx
            (Nat.pow_le_pow_right (by decide) hle)⟩) →
        ∃ t',
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0
            iter lk t = .ok t' ∧
          ∀ a : Cslib.Crypto.Byte,
            blockToGF128 (t'.val[a.val]'(by rw [t'.property]; exact a.isLt)) =
              combineTableEntry (blockToGF128 lk) a := by
    intro rem
    induction rem with
    | zero =>
      intro iter t hend hle hrem ht
      have hst8 : iter.start.val = 8 := by omega
      have hbody :
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0.body
            lk iter t = .ok (.done t) := by
        simp only [
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0.body,
          range_next_none iter (by rw [hend]; change 8 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0
      rw [loop_done _ _ _ hbody]
      exact ⟨t, rfl, fun a => ht a.val (by rw [hst8]; exact a.isLt)⟩
    | succ rem ih =>
      intro iter t hend hle hrem ht
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 8; omega
      have hb8 : iter.start.val < 8 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hget := array_index_ok emb iter.start
        (by rw [emb.property]; change iter.start.val < 8; omega)
      obtain ⟨p, hp, hpv⟩ := gf128_mul_gf128_spec lk
        (emb.val[iter.start.val]'(by rw [emb.property]; change iter.start.val < 8; omega))
      have hpv' : blockToGF128 p = blockToGF128 lk * embedBasis ⟨iter.start.val, hb8⟩ := by
        rw [hpv, hembv ⟨iter.start.val, hb8⟩]
      have hnb : iter.start.val < UScalarTy.Usize.numBits := by
        change iter.start.val < System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> omega
      let bit : Std.Usize := UScalar.mk (ty := .Usize) ((1#usize).bv.shiftLeft iter.start.val)
      have hshl : 1#usize <<< iter.start = .ok bit := by
        change UScalar.shiftLeft 1#usize iter.start.val = _
        simp only [UScalar.shiftLeft, hnb, ↓reduceIte, bit]
      have hbit_val : bit.val = 2 ^ iter.start.val := by
        change ((1#usize).bv.shiftLeft iter.start.val).toNat = 2 ^ iter.start.val
        rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          show (1#usize).bv.toNat = 1 from rfl, Nat.one_mul]
        apply Nat.mod_eq_of_lt
        have hpow : 2 ^ iter.start.val < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) hb8
        exact lt_two_pow_usize_of_le_u32 (by omega)
      obtain ⟨t1, ht1, ht1v⟩ := hinner iter.start.val hb8 p hpv' bit hbit_val
        (2 ^ iter.start.val) { start := 0#usize, «end» := bit } t rfl (Nat.zero_le _)
        (Nat.sub_zero _)
        (fun x hx => ht x (by change x < 2 ^ iter.start.val + 0 at hx; omega))
      have hbody :
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0.body
            lk iter t = .ok (.cont (iter1, t1)) := by
        simp only [
          CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0.body,
          hnext, bind_ok, uncurry_apply_pair, hemb, hget, hp, hshl, ht1]
      unfold CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut_loop0
      rw [loop_cont _ _ _ hbody]
      exact ih iter1 t1 (hend1.trans hend) (by omega) (by omega)
        (fun x hx => ht1v x (by rw [hst1] at hx; exact hx))
  obtain ⟨t, ht, htv⟩ := houter 8 { start := 0#usize, «end» := 8#usize }
    (Aeneas.Std.Array.repeat 256#usize 0#128) rfl (by decide) (by decide)
    (fun x hx => by
      have hx0 : x = 0 := by change x < 1 at hx; omega
      subst hx0
      have h0 : (Aeneas.Std.Array.repeat 256#usize 0#128).val[0]'(by
          rw [Array.repeat_val, List.length_replicate]; decide) = 0#128 := by
        simp only [Array.repeat_val, List.getElem_replicate]
      rw [h0, blockToGF128_zero]
      unfold combineTableEntry
      symm
      exact Finset.sum_eq_zero fun j _ => by simp)
  refine ⟨t, ?_, fun a => (htv a).trans (combineTableEntry_eq _ a)⟩
  simp only [CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256.call_mut,
    _root_.voleith.block.Block.ZERO, ht, bind_ok]

/-- `circuit.uov.Combination.from_coeffs l` succeeds for every `l : [Block; 45]` and builds all
`45 × 256` lookup entries matching `blockToGF128 l[k] * embedByte a`. -/
theorem combination_from_coeffs_spec (l : Aeneas.Std.Array _root_.voleith.block.Block 45#usize) :
    ∃ comb, circuit.uov.Combination.from_coeffs l = .ok comb ∧
      comb.l = l ∧ CombinationValid comb := by
  open circuit.uov.Combination.from_coeffs.closure.Insts in
  let iterInst := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorSliceIter _root_.voleith.block.Block)
    CoreOpsFunctionFnMutTupleShared0BlockArrayBlock256
  have hcollect :
      ∀ (rem i : ℕ) (hi : i ≤ 45) (_hrem : 45 - i = rem)
        (acc : List (Aeneas.Std.Array _root_.voleith.block.Block 256#usize))
        (hlen : acc.length = i)
        (hacc : ∀ (k : ℕ) (hk : k < i) (a : Cslib.Crypto.Byte),
          let row := acc.reverse[k]'(by rw [List.length_reverse, hlen]; exact hk)
          blockToGF128 (row.val[a.val]'(by rw [row.property]; exact a.isLt)) =
            blockToGF128 (l.val[k]'(by rw [l.property]; change k < 45; omega)) * embedByte a),
        ∃ (res : List (Aeneas.Std.Array _root_.voleith.block.Block 256#usize))
          (hres_len : res.length = 45),
          alloc.vec.FromIteratorVec.iterToList iterInst
            { iter := { slice := l.to_slice, i := i }, f := () } acc = .ok res ∧
          ∀ (k : Fin 45) (a : Cslib.Crypto.Byte),
            blockToGF128 ((res[k.val]'(by rw [hres_len]; exact k.isLt)).val[a.val]'(by
              rw [(res[k.val]'(by rw [hres_len]; exact k.isLt)).property]; exact a.isLt)) =
              blockToGF128 (l.val[k.val]'(by rw [l.property]; exact k.isLt)) * embedByte a := by
    intro rem
    induction rem with
    | zero =>
      intro i hi hrem acc hlen hacc
      have hi45 : i = 45 := by omega
      have hge : ¬ i < l.to_slice.len.val := by
        rw [Slice.len_val, Slice.length, Array.val_to_slice, l.property]
        change ¬ i < 45; omega
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
      simp only [iterInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
        core.iter.traits.iterator.IteratorSliceIter, core.slice.iter.IteratorSliceIter.next,
        hge, ↓reduceDIte, bind_ok, uncurry_apply_pair]
      exact ⟨acc.reverse, by rw [List.length_reverse, hlen, hi45], rfl,
        fun k a => hacc k.val (by omega) a⟩
    | succ rem ih =>
      intro i hi hrem acc hlen hacc
      have hilt : i < l.to_slice.len.val := by
        rw [Slice.len_val, Slice.length, Array.val_to_slice, l.property]
        change i < 45; omega
      have hilt45 : i < 45 := by omega
      let lk : _root_.voleith.block.Block := l.val[i]'(by rw [l.property]; change i < 45; omega)
      have hslice_next :
          core.slice.iter.IteratorSliceIter.next { slice := l.to_slice, i := i } =
            .ok (some lk, { slice := l.to_slice, i := i + 1 }) := by
        unfold core.slice.iter.IteratorSliceIter.next
        split
        · simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq, and_true]
          change l.to_slice.val[i]'(by rw [Array.val_to_slice, l.property]; change i < 45; omega) =
            lk
          simp only [Array.val_to_slice, lk]
        · exact absurd hilt ‹_›
      obtain ⟨t, ht, htv⟩ := combination_table_build_spec lk
      rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
      have hstep :
          iterInst.next { iter := { slice := l.to_slice, i := i }, f := () } =
            .ok (some t, { iter := { slice := l.to_slice, i := i + 1 }, f := () }) := by
        simp only [iterInst, core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
          hslice_next, bind_ok, uncurry_apply_pair, ht]
      rw [hstep, bind_ok, uncurry_apply_pair]
      apply ih (i + 1) (by omega) (by omega) (t :: acc) (by simp [hlen])
      intro k hk a
      have hrev_get :
          (t :: acc).reverse[k]'(by simp [hlen]; omega) =
            if hki : k < i then
              acc.reverse[k]'(by rw [List.length_reverse, hlen]; exact hki)
            else t := by
        have hlen_r : acc.reverse.length = i := by rw [List.length_reverse, hlen]
        have hcons : (t :: acc).reverse = acc.reverse ++ [t] := List.reverse_cons
        have hidx : (t :: acc).reverse[k]'(by simp [hlen]; omega) =
            (acc.reverse ++ [t])[k]'(by simp [hlen_r]; omega) := by
          simp only [hcons]
        rw [hidx]
        split_ifs with hki
        · exact List.getElem_append_left (by omega)
        · rw [List.getElem_append_right (by omega)]
          simp only [hlen_r, show k - i = 0 by omega, List.getElem_cons_zero]
      rw [hrev_get]
      split_ifs with hki
      · exact hacc k hki a
      · have hkeq : k = i := by omega
        subst hkeq
        exact htv a
  obtain ⟨res, hres_len, hres, hres_v⟩ :=
    hcollect 45 0 (by decide) (by decide) [] rfl (fun _ hk => by omega)
  have hle_max : res.length ≤ Usize.max := by
    rw [hres_len]; have := usize_max_ge_u32; omega
  refine ⟨{ l := l, tables := alloc.vec.Vec.from res hle_max }, ?_, rfl, ?_⟩
  · unfold circuit.uov.Combination.from_coeffs
    simp only [lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
      core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok]
    dsimp only [iterInst] at hres
    rw [hres, bind_ok, dite_eq_left hle_max, bind_ok]
  · refine ⟨by simpa only [alloc.vec.Vec.from_val] using hres_len, fun k a => ?_⟩
    simpa only [alloc.vec.Vec.from_val] using hres_v k a

/-- `circuit.uov.Combination.coeff comb k` returns `comb.l[k]` for every `k < 45`. -/
theorem combination_coeff_spec (comb : circuit.uov.Combination) (k : Std.Usize) (hk : k.val < 45) :
    circuit.uov.Combination.coeff comb k =
      .ok (comb.l.val[k.val]'(by rw [comb.l.property]; exact hk)) := by
  unfold circuit.uov.Combination.coeff
  exact array_index_ok comb.l k (by rw [comb.l.property]; exact hk)

/-- `circuit.uov.Combination.combine comb a` succeeds for any valid `Combination` and computes
`combineBytes (combinationCoeffs comb) (arrayToFixedBytes a)` in `GF128`. -/
theorem combination_combine_spec (comb : circuit.uov.Combination) (hvalid : CombinationValid comb)
    (a : Aeneas.Std.Array Std.U8 45#usize) :
    ∃ blk, circuit.uov.Combination.combine comb a = .ok blk ∧
      blockToGF128 blk = combineBytes (combinationCoeffs comb) (arrayToFixedBytes a) := by
  have hloop :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (out : _root_.voleith.block.Block),
        iter.«end» = 45#usize → (hle : iter.start.val ≤ 45) → 45 - iter.start.val = rem →
        blockToGF128 out =
          (∑ k ∈ Finset.range iter.start.val,
            if hk : k < 45 then
              combinationCoeffs comb ⟨k, hk⟩ * embedByte (arrayToFixedBytes a ⟨k, hk⟩)
            else 0) →
        ∃ blk, circuit.uov.Combination.combine_loop iter comb.tables a out = .ok blk ∧
          blockToGF128 blk = combineBytes (combinationCoeffs comb) (arrayToFixedBytes a) := by
    intro rem
    induction rem with
    | zero =>
      intro iter out hend hle hrem hout
      have hst45 : iter.start.val = 45 := by omega
      have hbody : circuit.uov.Combination.combine_loop.body comb.tables a iter out =
          .ok (.done out) := by
        simp only [circuit.uov.Combination.combine_loop.body,
          range_next_none iter (by rw [hend]; change 45 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold circuit.uov.Combination.combine_loop
      rw [loop_done _ _ _ hbody]
      refine ⟨out, rfl, ?_⟩
      rw [hout, hst45, ← Fin.sum_univ_eq_sum_range]
      unfold combineBytes
      refine Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte, Fin.eta]
    | succ rem ih =>
      intro iter out hend hle hrem hout
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 45; omega
      have hk45 : iter.start.val < 45 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have htab := vec_index_ok comb.tables iter.start (by rw [hvalid.len]; exact hk45)
      have ha_get := array_index_ok a iter.start
        (by rw [a.property]; change iter.start.val < 45; omega)
      set byte := a.val[iter.start.val]'(by rw [a.property]; change iter.start.val < 45; omega)
      have hbyte_lt : byte.val < 256 := byte.hmax
      have hcast_val : (UScalar.cast .Usize byte).val = byte.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (lt_two_pow_usize_of_le_u32 (by omega))
      have htbl_get := array_index_ok
        (comb.tables.val[iter.start.val]'(by rw [hvalid.len]; exact hk45))
        (UScalar.cast .Usize byte)
        (by rw [(comb.tables.val[iter.start.val]'(by rw [hvalid.len]; exact hk45)).property,
              hcast_val]; exact hbyte_lt)
      let term := (comb.tables.val[iter.start.val]'(by rw [hvalid.len]; exact hk45)).val[
        (UScalar.cast .Usize byte).val]'(by
          rw [(comb.tables.val[iter.start.val]'(by rw [hvalid.len]; exact hk45)).property,
            hcast_val]; exact hbyte_lt)
      have hbody : circuit.uov.Combination.combine_loop.body comb.tables a iter out =
          .ok (.cont (iter1, out ^^^ term)) := by
        simp only [circuit.uov.Combination.combine_loop.body, hnext, bind_ok, uncurry_apply_pair,
          htab, ha_get, lift, htbl_get,
          _root_.voleith.block.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign, term, byte]
      unfold circuit.uov.Combination.combine_loop
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 (out ^^^ term) (hend1.trans hend) (by omega) (by omega)
      rw [blockToGF128_xor, hout, hst1, Finset.sum_range_succ, dite_eq_left hk45]
      congr 1
      have hterm_eq :
          term = (comb.tables.val[iter.start.val]'(by
            rw [hvalid.len]; exact hk45)).val[byte.val]'(by
            rw [(comb.tables.val[iter.start.val]'(by rw [hvalid.len]; exact hk45)).property]
            exact hbyte_lt) := by
        dsimp only [term]; congr 1
      rw [hterm_eq]
      exact hvalid.entry ⟨iter.start.val, hk45⟩ (u8ToByte byte)
  have htab0 := vec_index_ok comb.tables 0#usize (by rw [hvalid.len]; decide)
  have ha0 := array_index_ok a 0#usize (by rw [a.property]; decide)
  set byte0 := a.val[0]'(by rw [a.property]; decide)
  have hbyte0_lt : byte0.val < 256 := byte0.hmax
  have hcast0 : (UScalar.cast .Usize byte0).val = byte0.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_two_pow_usize_of_le_u32 (by omega))
  have htbl0 := array_index_ok (comb.tables.val[0]'(by rw [hvalid.len]; decide))
    (UScalar.cast .Usize byte0)
    (by rw [(comb.tables.val[0]'(by rw [hvalid.len]; decide)).property, hcast0]; exact hbyte0_lt)
  set out0 := (comb.tables.val[0]'(by rw [hvalid.len]; decide)).val[
    (UScalar.cast .Usize byte0).val]'(by
      rw [(comb.tables.val[0]'(by rw [hvalid.len]; decide)).property, hcast0]; exact hbyte0_lt)
  have hout0 : blockToGF128 out0 =
      ∑ k ∈ Finset.range (1#usize).val,
        if hk : k < 45 then
          combinationCoeffs comb ⟨k, hk⟩ * embedByte (arrayToFixedBytes a ⟨k, hk⟩)
        else 0 := by
    simp only [show (1#usize).val = 1 from rfl, Finset.sum_range_one,
      show (0 : ℕ) < 45 by decide, ↓reduceDIte]
    have h0eq : out0 = (comb.tables.val[0]'(by rw [hvalid.len]; decide)).val[byte0.val]'(by
        rw [(comb.tables.val[0]'(by rw [hvalid.len]; decide)).property]; exact hbyte0_lt) := by
      dsimp only [out0]; congr 1
    rw [h0eq]
    exact hvalid.entry ⟨0, by decide⟩ (u8ToByte byte0)
  obtain ⟨blk, hblk, hblkv⟩ := hloop 44 { start := 1#usize, «end» := 45#usize } out0
    rfl (by decide) (by decide) hout0
  refine ⟨blk, ?_, hblkv⟩
  unfold circuit.uov.Combination.combine
  rw [uov.M]
  have h0 : (0#usize).val = 0 := rfl
  dsimp only [byte0] at htbl0
  simp only [htab0, ha0, h0, lift, htbl0, bind_ok]
  exact hblk

/-- `circuit.uov.Combination.new chal2 domain` succeeds for all `(chal2, domain)`, derives `720`
bytes from SHAKE128 on `domain || chal2 || [0x80]` (`dstHashFrame`), loads the `45` little-endian
`16`-byte blocks into `comb.l`, and builds a valid `Combination`. -/
theorem combination_new_spec
    (chal2 : Aeneas.Std.Array Std.U8 56#usize) (domain : Aeneas.Std.Array Std.U8 4#usize) :
    let rawBytes := voleith.hash.shakeBytes 168 (domain.val ++ chal2.val ++ [128#u8]) 0 720
    ∃ comb, circuit.uov.Combination.new chal2 domain = .ok comb ∧
      CombinationValid comb ∧
      ∀ k : Fin 45,
        let slice : List (BitVec 8) := ((rawBytes.drop (16 * k.val)).take 16).map UScalar.bv
        comb.l.val[k.val]'(by rw [comb.l.property]; exact k.isLt) =
          BitVec.cast (by
            simp only [slice, List.length_map, List.length_take, List.length_drop,
              rawBytes, voleith.hash.length_shakeBytes]
            have := k.isLt; omega) (BitVec.fromLEBytes slice) := by
  dsimp only
  let rawBytes := voleith.hash.shakeBytes 168 (domain.val ++ chal2.val ++ [128#u8]) 0 720
  let rawArr : Aeneas.Std.Array Std.U8 720#usize :=
    Aeneas.Std.Array.make 720#usize rawBytes (voleith.hash.length_shakeBytes _ _ _ _)
  obtain ⟨lArr, hlArr, hlArrv⟩ := from_fn_spec (n := 45#usize)
    circuit.uov.Combination.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock rawArr
    (fun k b => ∀ hk : k < 45,
      let slice : List (BitVec 8) :=
        ((rawBytes.drop (16 * k)).take 16).map (fun x : Std.U8 => x.bv)
      b = BitVec.cast (by
        simp only [slice, List.length_map, List.length_take, List.length_drop,
          rawBytes, voleith.hash.length_shakeBytes]; omega) (BitVec.fromLEBytes slice))
    (fun k hk => by
      have hk45 : k < 45 := hk
      let kU : Std.Usize := UScalar.ofNatCore k (by have := (45#usize).hmax; omega)
      obtain ⟨off, hoff, hoffv⟩ := usize_mul_ok (x := 16#usize) (y := kU)
        (by have := usize_max_ge_u32; change 16 * k ≤ Usize.max; omega)
      have hoffv' : off.val = 16 * k := hoffv
      have hle720 : off.val ≤ rawArr.to_slice.length := by
        simp only [Slice.length, Array.val_to_slice, rawArr, Array.make_val, rawBytes,
          voleith.hash.length_shakeBytes]
        omega
      have hidx :
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) rawArr { start := off } =
            .ok (rawArr.to_slice.drop off) := by
        unfold core.array.Array.index core.ops.index.IndexSlice core.slice.index.Slice.index
          core.slice.index.SliceIndexRangeFromUsizeSlice
          core.slice.index.SliceIndexRangeFromUsizeSlice.index
        simp only [hle720, ↓reduceIte]
      have hlen16 : 16 ≤ (rawArr.to_slice.drop off).val.length := by
        simp only [Slice.drop, Slice.from_val, Array.val_to_slice, List.length_drop,
          rawArr, Array.make_val, rawBytes, voleith.hash.length_shakeBytes, hoffv']
        omega
      let blk : _root_.voleith.block.Block :=
        BitVec.cast (by
          simp only [List.length_map, List.length_take, hlen16, min_eq_left])
          (BitVec.fromLEBytes (((rawArr.to_slice.drop off).val.take 16).map UScalar.bv))
      have hload : _root_.voleith.block.Block.load (rawArr.to_slice.drop off) = .ok blk := by
        unfold _root_.voleith.block.Block.load
        simp only [hlen16, ↓reduceDIte, blk]
      refine ⟨blk, ?_, fun _ => ?_⟩
      · dsimp only [kU] at hoff
        simp only [
          circuit.uov.Combination.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock.call_mut,
          hoff, hidx, hload, bind_ok]
      · have hlist :
            ((rawArr.to_slice.drop off).val.take 16).map UScalar.bv =
              ((rawBytes.drop (16 * k)).take 16).map (fun x : Std.U8 => x.bv) := by
          simp only [Slice.drop, Slice.from_val, Array.val_to_slice, rawArr, Array.make_val,
            hoffv']
        apply BitVec.eq_of_toNat_eq
        simp only [blk, BitVec.toNat_cast]
        exact congrArg (fun bs => (BitVec.fromLEBytes bs).toNat) hlist)
  obtain ⟨comb, hcomb, hl_eq, hvalid⟩ := combination_from_coeffs_spec lArr
  refine ⟨comb, ?_, hvalid, fun k => ?_⟩
  · unfold circuit.uov.Combination.new
    simp only [dst_hash_new_spec, lift, dst_hash_update_spec, Array.val_to_slice,
      dst_hash_finalize_spec, id_eq, bind_ok, uncurry_apply_pair]
    change Aeneas.Std.bind (core.array.from_fn 45#usize
        circuit.uov.Combination.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeBlock rawArr)
      circuit.uov.Combination.from_coeffs = _
    rw [hlArr, bind_ok, hcomb]
  · have hkv := hlArrv k.val k.isLt k.isLt
    simp only [hl_eq]
    exact hkv

/-! ### 2. Expanded `OV(256, 119, 45)` public-key layout and `uov.fold_monomials` -/

/-- Exact byte offset of the `45`-byte monomial coefficient block `(i, j)` (`0 ≤ i ≤ j < 119`)
inside a `321300`-byte pqov-expanded `OV(256, 119, 45)` public key `(P1 || P2 || P3)`. -/
@[expose] def uovMonomialOffset (i j : ℕ) : ℕ :=
  if i < 74 then
    if j < 74 then 45 * (∑ r ∈ Finset.range i, (74 - r) + (j - i))
    else 124875 + 45 * (45 * i + (j - 74))
  else
    274725 + 45 * (∑ r ∈ Finset.range (i - 74), (45 - r) + (j - i))

private lemma sum_p1_total : ∑ r ∈ Finset.range 74, (74 - r) = 2775 := by decide

private lemma sum_p3_total : ∑ r ∈ Finset.range 45, (45 - r) = 1035 := by decide

private lemma uovMonomialOffset_p1_bound (i j : ℕ) (hij : i ≤ j) (hj : j < 74) :
    uovMonomialOffset i j + 45 ≤ 124875 := by
  have hi : i < 74 := by omega
  simp only [uovMonomialOffset, hi, hj, ↓reduceIte]
  have hle : ∑ r ∈ Finset.range (i + 1), (74 - r) ≤ ∑ r ∈ Finset.range 74, (74 - r) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ, sum_p1_total] at hle
  omega

private lemma uovMonomialOffset_p2_bound (i j : ℕ) (hi : i < 74) (hj1 : 74 ≤ j) (hj2 : j < 119) :
    uovMonomialOffset i j + 45 ≤ 274725 := by
  have hjnot : ¬ j < 74 := by omega
  simp only [uovMonomialOffset, hi, hjnot, ↓reduceIte]
  omega

private lemma uovMonomialOffset_p3_bound (i j : ℕ) (hi1 : 74 ≤ i) (hij : i ≤ j) (hj : j < 119) :
    uovMonomialOffset i j + 45 ≤ 321300 := by
  have hinot : ¬ i < 74 := by omega
  simp only [uovMonomialOffset, hinot, ↓reduceIte]
  have hle : ∑ r ∈ Finset.range (i - 74 + 1), (45 - r) ≤ ∑ r ∈ Finset.range 45, (45 - r) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ, sum_p3_total] at hle
  omega

/-- Every upper-triangular monomial `(i, j)` (`0 ≤ i ≤ j < 119`) fits inside `321300` bytes. -/
theorem uovMonomialOffset_bound (i j : ℕ) (hij : i ≤ j) (hj : j < 119) :
    uovMonomialOffset i j + 45 ≤ 321300 := by
  by_cases hi : i < 74
  · by_cases hj74 : j < 74
    · have := uovMonomialOffset_p1_bound i j hij hj74; omega
    · have := uovMonomialOffset_p2_bound i j hi (by omega) hj; omega
  · exact uovMonomialOffset_p3_bound i j (by omega) hij hj

/-- Exact byte-level relation between a `321300`-byte expanded UOV public key slice `pk` and the
`45` upper-triangular quadratic matrices `P : Fin 45 → Matrix (Fin 119) (Fin 119) F256`. -/
structure ExpandedUovPublicKey (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256)
    (pk : Slice Std.U8) : Prop where
  /-- Expanded public key has exact length `321300` bytes. -/
  len : pk.val.length = 321300
  /-- Byte `uovMonomialOffset i j + k` encodes `P k i j` for every `0 ≤ i ≤ j < 119`. -/
  coeff : ∀ (i j : Fin 119) (hij : i.val ≤ j.val) (k : Fin 45),
    u8ToByte (pk.val[uovMonomialOffset i.val j.val + k.val]'(by
      have := uovMonomialOffset_bound i.val j.val hij j.isLt; rw [len]; omega)) =
      f256EquivByte (P k i j)

private lemma slice_range_try_from_45 (pk : Slice Std.U8) (p e : Std.Usize)
    (he : e.val = p.val + 45) (hfit : e.val ≤ pk.val.length) :
    ∃ (s : Slice Std.U8) (arr : Aeneas.Std.Array Std.U8 45#usize),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        pk { start := p, «end» := e } = .ok s ∧
      core.array.TryFromArrayCopySlice.try_from 45#usize core.marker.CopyU8 s = .ok (.Ok arr) ∧
      core.result.Result.unwrap core.fmt.DebugTryFromSliceError
        (core.result.Result.Ok arr) = .ok arr ∧
      ∀ k : Fin 45,
        arr.val[k.val]'(by rw [arr.property]; exact k.isLt) = pk.val[p.val + k.val]'(by omega) := by
  have hcond : p ≤ e ∧ e.val ≤ pk.length := ⟨by change p.val ≤ e.val; omega, hfit⟩
  have hslice_len : (List.slice p.val e.val pk.val).length = 45 := by
    simp only [List.slice, List.length_take, List.length_drop]; omega
  let s : Slice Std.U8 := Slice.from (List.slice p.val e.val pk.val) (by
    rw [hslice_len]; have := usize_max_ge_u32; omega)
  let arr : Aeneas.Std.Array Std.U8 45#usize :=
    Aeneas.Std.Array.make 45#usize (List.slice p.val e.val pk.val) (by
      rw [hslice_len]; rfl)
  refine ⟨s, arr, ?_, ?_, rfl, fun k => by
    simp only [arr, Array.make_val, List.slice, List.getElem_take, List.getElem_drop]⟩
  · unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice
      core.slice.index.SliceIndexRangeUsizeSlice.index
    simp only [hcond, and_self, ↓reduceIte, s]
  · unfold core.array.TryFromArrayCopySlice.try_from
    simp only [s, Slice.length, Slice.from_val, hslice_len, show (45#usize).val = 45 from rfl,
      ↓reduceDIte, Result.ok.injEq, core.result.Result.Ok.injEq]
    apply Aeneas.Std.Array.ext
    simp only [arr, Array.from_val, Array.make_val]

/-- Exact row-major traversal specification of `uov.fold_monomials`: for any stateless `FnMut`
callback `f` maintaining a predicate `Inv i j acc`, `uov.fold_monomials` traverses every
`(i, j)` with `0 ≤ i ≤ j < 119` in strict lexicographic order with exact coefficient array
`fun k => f256EquivByte (P k i j)`. -/
theorem fold_monomials_spec {S T1 : Type}
    (fnInst : core.ops.function.FnMut T1
      (S × Std.Usize × Std.Usize × (Aeneas.Std.Array Std.U8 45#usize)) S)
    (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256) (pk : Slice Std.U8)
    (hpk : ExpandedUovPublicKey P pk) (acc0 : S) (f : T1)
    (Inv : ℕ → ℕ → S → Prop)
    (hinit : Inv 0 0 acc0)
    (hrow : ∀ i acc, i < 119 → Inv i 119 acc → Inv (i + 1) (i + 1) acc)
    (hstep : ∀ (iU jU : Std.Usize) (hi : iU.val < 119) (hj : jU.val < 119)
        (hij : iU.val ≤ jU.val) (acc : S) (c : Aeneas.Std.Array Std.U8 45#usize),
        Inv iU.val jU.val acc →
        (∀ k : Fin 45, arrayToFixedBytes c k = f256EquivByte (P k ⟨iU.val, hi⟩ ⟨jU.val, hj⟩)) →
        ∃ acc', fnInst.call_mut f (acc, iU, jU, c) = .ok (acc', f) ∧
          Inv iU.val (jU.val + 1) acc') :
    ∃ acc', uov.fold_monomials fnInst pk acc0 f = .ok acc' ∧ Inv 119 119 acc' := by
  have hmax := usize_max_ge_u32
  -- Loop0_loop0: P1 inner loop j = i..74
  have hloop00 :
      ∀ (iU : Std.Usize) (hi : iU.val < 74)
        (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (acc : S) (p1 : Std.Usize),
        iter.«end» = 74#usize → (hge : iU.val ≤ iter.start.val) → (hle : iter.start.val ≤ 74) →
        74 - iter.start.val = rem →
        p1.val = 45 * (∑ r ∈ Finset.range iU.val, (74 - r) + (iter.start.val - iU.val)) →
        Inv iU.val iter.start.val acc →
        ∃ acc1 p1', uov.fold_monomials_loop0_loop0 fnInst iter pk acc f p1 iU =
          .ok (acc1, f, p1') ∧
          p1'.val = 45 * ∑ r ∈ Finset.range (iU.val + 1), (74 - r) ∧
          Inv iU.val 74 acc1 := by
    intro iU hi rem
    induction rem with
    | zero =>
      intro iter acc p1 hend hge hle hrem hp1 hinv
      have hst74 : iter.start.val = 74 := by omega
      have hbody : uov.fold_monomials_loop0_loop0.body fnInst pk iU iter acc f p1 =
          .ok (.done (acc, f, p1)) := by
        simp only [uov.fold_monomials_loop0_loop0.body,
          range_next_none iter (by rw [hend]; change 74 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold uov.fold_monomials_loop0_loop0
      rw [loop_done _ _ _ hbody]
      refine ⟨acc, p1, rfl, ?_, hst74 ▸ hinv⟩
      rw [hp1, hst74, Finset.sum_range_succ]
    | succ rem ih =>
      intro iter acc p1 hend hge hle hrem hp1 hinv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 74; omega
      have hj74 : iter.start.val < 74 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hp1_eq : p1.val = uovMonomialOffset iU.val iter.start.val := by
        simp only [uovMonomialOffset, hi, hj74, ↓reduceIte, hp1]
      have hp1_bnd : p1.val + 45 ≤ 124875 := by
        rw [hp1_eq]; exact uovMonomialOffset_p1_bound iU.val iter.start.val hge hj74
      obtain ⟨e, he, hev⟩ := usize_add_ok (x := p1) (y := 45#usize)
        (by change p1.val + 45 ≤ Usize.max; omega)
      have hev' : e.val = p1.val + 45 := hev
      obtain ⟨_, c, hidx, htry, hunw, hcv⟩ :=
        slice_range_try_from_45 pk p1 e hev' (by rw [hpk.len]; omega)
      have hc_spec : ∀ k : Fin 45,
          arrayToFixedBytes c k =
            f256EquivByte (P k ⟨iU.val, by omega⟩ ⟨iter.start.val, by omega⟩) := by
        intro k
        rw [arrayToFixedBytes_apply, hcv k]
        have hidx_eq : p1.val + k.val = uovMonomialOffset iU.val iter.start.val + k.val := by
          rw [hp1_eq]
        simpa only [hidx_eq] using hpk.coeff ⟨iU.val, by omega⟩ ⟨iter.start.val, by omega⟩ hge k
      obtain ⟨acc1, hcall, hinv1⟩ :=
        hstep iU iter.start (by omega) (by omega) hge acc c hinv hc_spec
      have hbody : uov.fold_monomials_loop0_loop0.body fnInst pk iU iter acc f p1 =
          .ok (.cont (iter1, acc1, f, e)) := by
        simp only [uov.fold_monomials_loop0_loop0.body, hnext, uov.M, he, hidx, htry, hunw,
          hcall, bind_ok, uncurry_apply_pair]
      unfold uov.fold_monomials_loop0_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 acc1 e (hend1.trans hend) (by omega) (by omega) (by omega)
        (by rw [hev', hp1, hst1]; omega) (by rw [hst1]; exact hinv1)
  -- Loop0_loop1: P2 inner loop j = 74..119
  have hloop01 :
      ∀ (iU : Std.Usize) (hi : iU.val < 74)
        (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (acc : S) (p2 : Std.Usize),
        iter.«end» = 119#usize → (hge : 74 ≤ iter.start.val) → (hle : iter.start.val ≤ 119) →
        119 - iter.start.val = rem →
        p2.val = 124875 + 45 * (45 * iU.val + (iter.start.val - 74)) →
        Inv iU.val iter.start.val acc →
        ∃ acc1 p2', uov.fold_monomials_loop0_loop1 fnInst iter pk acc f p2 iU =
          .ok (acc1, f, p2') ∧
          p2'.val = 124875 + 45 * (45 * (iU.val + 1)) ∧
          Inv iU.val 119 acc1 := by
    intro iU hi rem
    induction rem with
    | zero =>
      intro iter acc p2 hend hge hle hrem hp2 hinv
      have hst119 : iter.start.val = 119 := by omega
      have hbody : uov.fold_monomials_loop0_loop1.body fnInst pk iU iter acc f p2 =
          .ok (.done (acc, f, p2)) := by
        simp only [uov.fold_monomials_loop0_loop1.body,
          range_next_none iter (by rw [hend]; change 119 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold uov.fold_monomials_loop0_loop1
      rw [loop_done _ _ _ hbody]
      refine ⟨acc, p2, rfl, ?_, hst119 ▸ hinv⟩
      rw [hp2, hst119]; ring
    | succ rem ih =>
      intro iter acc p2 hend hge hle hrem hp2 hinv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 119; omega
      have hj119 : iter.start.val < 119 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hp2_eq : p2.val = uovMonomialOffset iU.val iter.start.val := by
        simp only [uovMonomialOffset, hi, show ¬ iter.start.val < 74 by omega, ↓reduceIte, hp2]
      have hp2_bnd : p2.val + 45 ≤ 274725 := by
        rw [hp2_eq]; exact uovMonomialOffset_p2_bound iU.val iter.start.val hi hge hj119
      obtain ⟨e, he, hev⟩ := usize_add_ok (x := p2) (y := 45#usize)
        (by change p2.val + 45 ≤ Usize.max; omega)
      have hev' : e.val = p2.val + 45 := hev
      obtain ⟨_, c, hidx, htry, hunw, hcv⟩ :=
        slice_range_try_from_45 pk p2 e hev' (by rw [hpk.len]; omega)
      have hij_le : iU.val ≤ iter.start.val := by omega
      have hc_spec : ∀ k : Fin 45,
          arrayToFixedBytes c k =
            f256EquivByte (P k ⟨iU.val, by omega⟩ ⟨iter.start.val, hj119⟩) := by
        intro k
        rw [arrayToFixedBytes_apply, hcv k]
        have hidx_eq : p2.val + k.val = uovMonomialOffset iU.val iter.start.val + k.val := by
          rw [hp2_eq]
        simpa only [hidx_eq] using hpk.coeff ⟨iU.val, by omega⟩ ⟨iter.start.val, hj119⟩ hij_le k
      obtain ⟨acc1, hcall, hinv1⟩ :=
        hstep iU iter.start (by omega) hj119 hij_le acc c hinv hc_spec
      have hbody : uov.fold_monomials_loop0_loop1.body fnInst pk iU iter acc f p2 =
          .ok (.cont (iter1, acc1, f, e)) := by
        simp only [uov.fold_monomials_loop0_loop1.body, hnext, uov.M, he, hidx, htry, hunw,
          hcall, bind_ok, uncurry_apply_pair]
      unfold uov.fold_monomials_loop0_loop1
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 acc1 e (hend1.trans hend) (by omega) (by omega) (by omega)
        (by rw [hev', hp2, hst1]; omega) (by rw [hst1]; exact hinv1)
  -- Loop0: outer vinegar loop i = 0..74
  have hloop0 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (acc : S) (p1 p2 : Std.Usize),
        iter.«end» = 74#usize → (hle : iter.start.val ≤ 74) → 74 - iter.start.val = rem →
        p1.val = 45 * ∑ r ∈ Finset.range iter.start.val, (74 - r) →
        p2.val = 124875 + 45 * (45 * iter.start.val) →
        Inv iter.start.val iter.start.val acc →
        ∃ acc1, uov.fold_monomials_loop0 fnInst 74#usize iter pk acc f p1 p2 = .ok (acc1, f) ∧
          Inv 74 74 acc1 := by
    intro rem
    induction rem with
    | zero =>
      intro iter acc p1 p2 hend hle hrem _ _ hinv
      have hst74 : iter.start.val = 74 := by omega
      have hbody : uov.fold_monomials_loop0.body fnInst 74#usize pk iter acc f p1 p2 =
          .ok (.done (acc, f)) := by
        simp only [uov.fold_monomials_loop0.body,
          range_next_none iter (by rw [hend]; change 74 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold uov.fold_monomials_loop0
      rw [loop_done _ _ _ hbody]
      exact ⟨acc, rfl, hst74 ▸ hinv⟩
    | succ rem ih =>
      intro iter acc p1 p2 hend hle hrem hp1 hp2 hinv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 74; omega
      have hi74 : iter.start.val < 74 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨acc1, p1', hl00, hp1', hinv1⟩ := hloop00 iter.start hi74 (74 - iter.start.val)
        { start := iter.start, «end» := 74#usize } acc p1 rfl (le_refl _) (by omega) rfl
        (by rw [hp1, Nat.sub_self, Nat.add_zero]) hinv
      obtain ⟨acc2, p2', hl01, hp2', hinv2⟩ := hloop01 iter.start hi74 45
        { start := 74#usize, «end» := 119#usize } acc1 p2 rfl (by decide) (by decide) (by decide)
        (by rw [hp2]; change _ = 124875 + 45 * (45 * iter.start.val + (74 - 74)); simp) hinv1
      have hbody : uov.fold_monomials_loop0.body fnInst 74#usize pk iter acc f p1 p2 =
          .ok (.cont (iter1, acc2, f, p1', p2')) := by
        simp only [uov.fold_monomials_loop0.body, hnext, bind_ok, uncurry_apply_pair, hl00,
          uov.N, hl01]
      unfold uov.fold_monomials_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 acc2 p1' p2' (hend1.trans hend) (by omega) (by omega)
        (by rw [hst1]; exact hp1') (by rw [hst1]; exact hp2')
        (by rw [hst1]; exact hrow iter.start.val acc2 (by omega) hinv2)
  -- Loop1_loop0: P3 inner loop j = i..119
  have hloop10 :
      ∀ (iU : Std.Usize) (hi1 : 74 ≤ iU.val) (hi2 : iU.val < 119)
        (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (acc : S) (p3 : Std.Usize),
        iter.«end» = 119#usize → (hge : iU.val ≤ iter.start.val) → (hle : iter.start.val ≤ 119) →
        119 - iter.start.val = rem →
        p3.val = 274725 + 45 * (∑ r ∈ Finset.range (iU.val - 74), (45 - r) +
          (iter.start.val - iU.val)) →
        Inv iU.val iter.start.val acc →
        ∃ acc1 p3', uov.fold_monomials_loop1_loop0 fnInst iter pk acc f p3 iU =
          .ok (acc1, f, p3') ∧
          p3'.val = 274725 + 45 * ∑ r ∈ Finset.range (iU.val + 1 - 74), (45 - r) ∧
          Inv iU.val 119 acc1 := by
    intro iU hi1 hi2 rem
    induction rem with
    | zero =>
      intro iter acc p3 hend hge hle hrem hp3 hinv
      have hst119 : iter.start.val = 119 := by omega
      have hbody : uov.fold_monomials_loop1_loop0.body fnInst pk iU iter acc f p3 =
          .ok (.done (acc, f, p3)) := by
        simp only [uov.fold_monomials_loop1_loop0.body,
          range_next_none iter (by rw [hend]; change 119 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold uov.fold_monomials_loop1_loop0
      rw [loop_done _ _ _ hbody]
      refine ⟨acc, p3, rfl, ?_, hst119 ▸ hinv⟩
      rw [hp3, hst119, show iU.val + 1 - 74 = (iU.val - 74) + 1 by omega, Finset.sum_range_succ]
      have : 45 - (iU.val - 74) = 119 - iU.val := by omega
      rw [this]
    | succ rem ih =>
      intro iter acc p3 hend hge hle hrem hp3 hinv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 119; omega
      have hj119 : iter.start.val < 119 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hp3_eq : p3.val = uovMonomialOffset iU.val iter.start.val := by
        simp only [uovMonomialOffset, show ¬ iU.val < 74 by omega, ↓reduceIte, hp3]
      have hp3_bnd : p3.val + 45 ≤ 321300 := by
        rw [hp3_eq]; exact uovMonomialOffset_p3_bound iU.val iter.start.val hi1 hge hj119
      obtain ⟨e, he, hev⟩ := usize_add_ok (x := p3) (y := 45#usize)
        (by change p3.val + 45 ≤ Usize.max; omega)
      have hev' : e.val = p3.val + 45 := hev
      obtain ⟨_, c, hidx, htry, hunw, hcv⟩ :=
        slice_range_try_from_45 pk p3 e hev' (by rw [hpk.len]; omega)
      have hc_spec : ∀ k : Fin 45,
          arrayToFixedBytes c k = f256EquivByte (P k ⟨iU.val, hi2⟩ ⟨iter.start.val, hj119⟩) := by
        intro k
        rw [arrayToFixedBytes_apply, hcv k]
        have hidx_eq : p3.val + k.val = uovMonomialOffset iU.val iter.start.val + k.val := by
          rw [hp3_eq]
        simpa only [hidx_eq] using hpk.coeff ⟨iU.val, hi2⟩ ⟨iter.start.val, hj119⟩ hge k
      obtain ⟨acc1, hcall, hinv1⟩ :=
        hstep iU iter.start hi2 hj119 hge acc c hinv hc_spec
      have hbody : uov.fold_monomials_loop1_loop0.body fnInst pk iU iter acc f p3 =
          .ok (.cont (iter1, acc1, f, e)) := by
        simp only [uov.fold_monomials_loop1_loop0.body, hnext, uov.M, he, hidx, htry, hunw,
          hcall, bind_ok, uncurry_apply_pair]
      unfold uov.fold_monomials_loop1_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 acc1 e (hend1.trans hend) (by omega) (by omega) (by omega)
        (by rw [hev', hp3, hst1]; omega) (by rw [hst1]; exact hinv1)
  -- Loop1: outer oil loop i = 74..119
  have hloop1 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (acc : S) (p3 : Std.Usize),
        iter.«end» = 119#usize → (hge : 74 ≤ iter.start.val) → (hle : iter.start.val ≤ 119) →
        119 - iter.start.val = rem →
        p3.val = 274725 + 45 * ∑ r ∈ Finset.range (iter.start.val - 74), (45 - r) →
        Inv iter.start.val iter.start.val acc →
        ∃ acc1, uov.fold_monomials_loop1 fnInst iter pk acc f p3 = .ok acc1 ∧
          Inv 119 119 acc1 := by
    intro rem
    induction rem with
    | zero =>
      intro iter acc p3 hend hge hle hrem _ hinv
      have hst119 : iter.start.val = 119 := by omega
      have hbody : uov.fold_monomials_loop1.body fnInst pk iter acc f p3 = .ok (.done acc) := by
        simp only [uov.fold_monomials_loop1.body,
          range_next_none iter (by rw [hend]; change 119 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold uov.fold_monomials_loop1
      rw [loop_done _ _ _ hbody]
      exact ⟨acc, rfl, hst119 ▸ hinv⟩
    | succ rem ih =>
      intro iter acc p3 hend hge hle hrem hp3 hinv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 119; omega
      have hi119 : iter.start.val < 119 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      obtain ⟨acc1, p3', hl10, hp3', hinv1⟩ := hloop10 iter.start hge hi119 (119 - iter.start.val)
        { start := iter.start, «end» := 119#usize } acc p3 rfl (le_refl _) (by omega) rfl
        (by rw [hp3, Nat.sub_self, Nat.add_zero]) hinv
      have hbody : uov.fold_monomials_loop1.body fnInst pk iter acc f p3 =
          .ok (.cont (iter1, acc1, f, p3')) := by
        simp only [uov.fold_monomials_loop1.body, hnext, bind_ok, uncurry_apply_pair, uov.N, hl10]
      unfold uov.fold_monomials_loop1
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 acc1 p3' (hend1.trans hend) (by omega) (by omega) (by omega)
        (by rw [hst1]; exact hp3') (by rw [hst1]; exact hrow iter.start.val acc1 hi119 hinv1)
  obtain ⟨acc1, hl0, hinv74⟩ := hloop0 74 { start := 0#usize, «end» := 74#usize } acc0
    0#usize 124875#usize rfl (by decide) (by decide) (by decide) (by decide) hinit
  obtain ⟨acc2, hl1, hinv119⟩ := hloop1 45 { start := 74#usize, «end» := 119#usize } acc1
    274725#usize rfl (by decide) (by decide) (by decide) (by decide) hinv74
  refine ⟨acc2, ?_, hinv119⟩
  have hlen_eq : Slice.len pk = 321300#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, Slice.length, hpk.len]; rfl
  have hp3_add : 124875#usize + 149850#usize = Result.ok 274725#usize := by
    obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := 124875#usize) (y := 149850#usize)
      (by change 124875 + 149850 ≤ Usize.max; omega)
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  unfold uov.fold_monomials
  rw [uov_expanded_public_key_bytes_eq, bind_ok, hlen_eq, uov_p1_bytes_eq, uov_p2_bytes_eq,
    uov_v_eq, uov.N]
  simp only [massert, ↓reduceIte, bind_ok, uncurry_apply_pair, hp3_add, hl0, hl1]

/-! ### 3. `circuit.uov.qs_eval_combined_public_map` refinement -/

set_option linter.style.longLine false in
private abbrev qsEvalClosureInst {Q Mac : Type} (inst : voleith.qs.Qs Q Mac) :=
  circuit.uov.qs_eval_combined_public_map.closure.Insts.CoreOpsFunctionFnMutTupleTupleQsValClause0_Mac2QsValClause0_Mac1UsizeUsizeUsizeShared8ArrayU845TupleQsValClause0_Mac2QsValClause0_Mac1Usize inst

private lemma qsEvalClosure_call_mut_unfold {Q Mac : Type} (inst : voleith.qs.Qs Q Mac)
    (q : Q) (s : Aeneas.Std.Array (voleith.qs.QsVal Mac 1#usize) 119#usize)
    (zeroW : voleith.qs.QsVal Mac 1#usize) (comb : circuit.uov.Combination)
    (y : voleith.qs.QsVal Mac 2#usize) (row : voleith.qs.QsVal Mac 1#usize)
    (cur i j : Std.Usize) (c : Aeneas.Std.Array Std.U8 45#usize) :
    (qsEvalClosureInst inst).call_mut (q, s, zeroW, comb) ((y, row, cur), i, j, c) = (do
      let (y1, row1, cur1) ←
        if i != cur then do
          let qv ← Array.index_usize s cur
          let qv1 ← inst.val_mul 2#usize q qv row
          let y2 ← inst.val_add q y qv1
          Result.ok (y2, zeroW, i)
        else Result.ok (y, row, cur)
      let b ← circuit.uov.Combination.combine comb c
      let qv ← Array.index_usize s j
      let qv1 ← inst.val_scale q b qv
      let row2 ← inst.val_add q row1 qv1
      Result.ok ((y1, row2, cur1), (q, s, zeroW, comb))) := rfl

/-- Exact refinement of `circuit.uov.qs_eval_combined_public_map` over ANY `GF128`-algebra
`QsFieldSemantics inst F` (so both `F = GF128` and `F = MvPolynomial σ GF128`): returns a
degree-`2` wire evaluating to `qsEvalCombinedPublicMap P (combinationCoeffs comb) (S.valVal ∘ s)`.
-/
theorem qs_eval_combined_public_map_spec {Q Mac F : Type}
    [CommRing F] [CharP F 2] [Algebra GF128 F]
    {inst : voleith.qs.Qs Q Mac} (S : QsFieldSemantics inst F) {q : Q} (hq : S.inv q)
    (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256)
    (pk : uov.PublicKey) (hpk : ExpandedUovPublicKey P pk.expandedBytes)
    (s : Aeneas.Std.Array (voleith.qs.QsVal Mac 1#usize) 119#usize)
    (comb : circuit.uov.Combination) (hcomb : CombinationValid comb) :
    ∃ res, circuit.uov.qs_eval_combined_public_map inst q pk s comb = .ok res ∧
      S.valVal res =
        qsEvalCombinedPublicMap P (combinationCoeffs comb)
          (fun i => S.valVal (s.val[i.val]'(by rw [s.property]; exact i.isLt))) := by
  let sVal : Fin 119 → F := fun i => S.valVal (s.val[i.val]'(by rw [s.property]; exact i.isLt))
  let lVal : Fin 45 → GF128 := combinationCoeffs comb
  let rowSum (i j : ℕ) : F :=
    ∑ m ∈ Finset.Ico i j,
      if hm : m < 119 then
        if hi : i < 119 then
          algebraMap GF128 F (combine lVal (fun k => P k ⟨i, hi⟩ ⟨m, hm⟩)) * sVal ⟨m, hm⟩
        else 0
      else 0
  let prefixSum (r : ℕ) : F :=
    ∑ i ∈ Finset.range r,
      if hi : i < 119 then sVal ⟨i, hi⟩ * rowSum i 119 else 0
  let Inv (i j : ℕ)
      (st : voleith.qs.QsVal Mac 2#usize × voleith.qs.QsVal Mac 1#usize × Std.Usize) : Prop :=
    (i = 0 ∧ j = 0 ∧ st.2.2.val = 0 ∧ S.valVal st.1 = 0 ∧ S.valVal st.2.1 = 0) ∨
    (i < 119 ∧ i < j ∧ st.2.2.val = i ∧
      S.valVal st.1 = prefixSum i ∧ S.valVal st.2.1 = rowSum i j) ∨
    (0 < i ∧ i = j ∧ st.2.2.val = i - 1 ∧
      S.valVal st.1 = prefixSum (i - 1) ∧ S.valVal st.2.1 = rowSum (i - 1) 119)
  obtain ⟨zeroW, hzeroW, hzeroWv⟩ := S.val_const_spec (q := q) (D := 1#usize) 0#128 hq
  obtain ⟨y0, hy0, hy0v⟩ := S.val_const_spec (q := q) (D := 2#usize) 0#128 hq
  have hzero0 : S.valVal zeroW = 0 := by rw [hzeroWv, blockToGF128_zero, map_zero]
  have hy00 : S.valVal y0 = 0 := by rw [hy0v, blockToGF128_zero, map_zero]
  obtain ⟨⟨y1, row1, cur1⟩, hfold, hinv119⟩ :=
    fold_monomials_spec (qsEvalClosureInst inst)
      P pk.expandedBytes hpk (y0, zeroW, 0#usize) (q, s, zeroW, comb) Inv
      (Or.inl ⟨rfl, rfl, rfl, hy00, hzero0⟩)
      (fun i st hi hinv => by
        rcases hinv with ⟨_, h119, _⟩ | ⟨_, _, hcur, hy, hrow⟩ | ⟨_, h119, _⟩
        · omega
        · right; right
          exact ⟨by omega, rfl, by omega, by simpa only [Nat.add_sub_cancel] using hy,
            by simpa only [Nat.add_sub_cancel] using hrow⟩
        · omega)
      (fun iU jU hi hj hij ⟨y, row, cur⟩ c hinv hc => by
        -- Branch on `i != cur`
        have hflush :
            ∃ y' row' cur',
              (if iU != cur then do
                  let qv ← Array.index_usize s cur
                  let qv1 ← inst.val_mul 2#usize q qv row
                  let y2 ← inst.val_add q y qv1
                  Result.ok (y2, zeroW, iU)
                else Result.ok (y, row, cur)) = .ok (y', row', cur') ∧
              cur'.val = iU.val ∧ S.valVal y' = prefixSum iU.val ∧
              S.valVal row' = rowSum iU.val jU.val := by
          dsimp only [Inv] at hinv
          rcases hinv with ⟨hi0, hj0, hcur0, hyv, hrowv⟩ | ⟨_, hij_lt, hcur, hyv, hrowv⟩ |
              ⟨hipos, hij_eq, hcur, hyv, hrowv⟩
          · have heq : iU = cur := UScalar.eq_of_val_eq (by omega)
            refine ⟨y, row, cur, by simp [heq], by omega, ?_, ?_⟩
            · simp only [hyv, hi0, prefixSum, Finset.range_zero, Finset.sum_empty]
            · simp only [hrowv, hi0, hj0, rowSum, Finset.Ico_self, Finset.sum_empty]
          · have heq : iU = cur := UScalar.eq_of_val_eq (by omega)
            exact ⟨y, row, cur, by simp [heq], by omega, hyv, hrowv⟩
          · have hne : (iU != cur) = true := by
              rw [bne_iff_ne]; intro h; have := congrArg UScalar.val h; omega
            have hcur_lt : cur.val < s.val.length := by rw [s.property]; change cur.val < 119; omega
            have hs_cur := array_index_ok s cur hcur_lt
            obtain ⟨prod, hprod, hprodv⟩ :=
              S.val_mul_spec 2#usize (s.val[cur.val]'hcur_lt) row hq (by decide)
            obtain ⟨y2, hy2, hy2v⟩ := S.val_add_spec y prod hq
            refine ⟨y2, zeroW, iU, by simp only [hne, ↓reduceIte, hs_cur, hprod, hy2, bind_ok],
              rfl, ?_, ?_⟩
            · rw [hy2v, hyv, hprodv, hrowv]
              have hfin : (⟨cur.val, by omega⟩ : Fin 119) = ⟨iU.val - 1, by omega⟩ := Fin.ext hcur
              have hs_eq : S.valVal (s.val[cur.val]'hcur_lt) = sVal ⟨iU.val - 1, by omega⟩ := by
                simp only [sVal, ← hfin]
              rw [hs_eq]
              have hi_succ : iU.val = (iU.val - 1) + 1 := by omega
              conv_rhs => rw [hi_succ]
              simp only [prefixSum, Finset.sum_range_succ, show iU.val - 1 < 119 by omega,
                ↓reduceDIte]
            · simp only [hzero0, hij_eq, rowSum, Finset.Ico_self, Finset.sum_empty]
        obtain ⟨y', row', cur', hfl_ok, hcur', hy', hrow'⟩ := hflush
        obtain ⟨b, hb, hbv⟩ := combination_combine_spec comb hcomb c
        have hs_j_lt : jU.val < s.val.length := by rw [s.property]; change jU.val < 119; omega
        have hs_j := array_index_ok s jU hs_j_lt
        obtain ⟨sc, hsc, hscv⟩ := S.val_scale_spec b (s.val[jU.val]'hs_j_lt) hq
        obtain ⟨row3, hrow3, hrow3v⟩ := S.val_add_spec row' sc hq
        refine ⟨(y', row3, cur'), ?_, ?_⟩
        · rw [qsEvalClosure_call_mut_unfold]
          simp only [hfl_ok, hb, hs_j, hsc, hrow3, bind_ok, uncurry_apply_pair]
        · right; left
          refine ⟨hi, by omega, hcur', hy', ?_⟩
          rw [hrow3v, hrow', hscv, hbv, combineBytes_eq_combine]
          have hvec : bytesToF256Vec (arrayToFixedBytes c) =
              fun k => P k ⟨iU.val, hi⟩ ⟨jU.val, hj⟩ := by
            funext k
            simp only [bytesToF256Vec, hc k, Equiv.symm_apply_apply]
          rw [hvec]
          have hIco :
              Finset.Ico iU.val (jU.val + 1) = insert jU.val (Finset.Ico iU.val jU.val) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : jU.val ∉ Finset.Ico iU.val jU.val := by simp
          dsimp only [rowSum]
          rw [hIco, Finset.sum_insert hnotmem, add_comm]
          simp only [hj, hi, ↓reduceDIte]
          rfl)
  -- Final row flush for row 118
  have hcur118 : cur1.val = 118 ∧ S.valVal y1 = prefixSum 118 ∧ S.valVal row1 = rowSum 118 119 := by
    rcases hinv119 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hcur, hy, hrow⟩
    · omega
    · omega
    · exact ⟨hcur, hy, hrow⟩
  have hs_cur_lt : cur1.val < s.val.length := by rw [s.property, hcur118.1]; decide
  have hs_cur := array_index_ok s cur1 hs_cur_lt
  obtain ⟨prod, hprod, hprodv⟩ :=
    S.val_mul_spec 2#usize (s.val[cur1.val]'hs_cur_lt) row1 hq (by decide)
  obtain ⟨res, hres, hresv⟩ := S.val_add_spec y1 prod hq
  refine ⟨res, ?_, ?_⟩
  · unfold circuit.uov.qs_eval_combined_public_map
    simp only [_root_.voleith.block.Block.ZERO, hzeroW, hy0, uov.PublicKey.expanded,
      hfold, hs_cur, hprod, hres, bind_ok, uncurry_apply_pair]
  · rw [hresv, hcur118.2.1, hprodv, hcur118.2.2]
    have hfin : (⟨cur1.val, by omega⟩ : Fin 119) = ⟨118, by decide⟩ := Fin.ext hcur118.1
    have hs_eq : S.valVal (s.val[cur1.val]'hs_cur_lt) = sVal ⟨118, by decide⟩ := by
      simp only [sVal, ← hfin]
    rw [hs_eq]
    have htot : prefixSum 118 + sVal ⟨118, by decide⟩ * rowSum 118 119 = prefixSum 119 := by
      simp only [prefixSum, Finset.sum_range_succ, show (118 : ℕ) < 119 by decide, ↓reduceDIte]
    rw [htot]
    simp only [prefixSum, ← Fin.sum_univ_eq_sum_range, qsEvalCombinedPublicMap]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [i.isLt, ↓reduceDIte]
    congr 1
    have hfilt : Finset.Ico i.val 119 = (Finset.range 119).filter (fun m => i.val ≤ m) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
    calc rowSum i.val 119
        = ∑ m ∈ (Finset.range 119).filter (fun m => i.val ≤ m),
            if hm : m < 119 then
              algebraMap GF128 F (combine lVal fun k => P k i ⟨m, hm⟩) * sVal ⟨m, hm⟩
            else 0 := by
          rw [← hfilt]; unfold rowSum
          refine Finset.sum_congr rfl fun m _ => by simp only [i.isLt, ↓reduceDIte]
      _ = ∑ m ∈ Finset.range 119,
            if i.val ≤ m then
              if hm : m < 119 then
                algebraMap GF128 F (combine lVal fun k => P k i ⟨m, hm⟩) * sVal ⟨m, hm⟩
              else 0
            else 0 := by
          rw [Finset.sum_filter]
      _ = ∑ j : Fin 119,
            if i ≤ j then algebraMap GF128 F (combine lVal fun k => P k i j) * sVal j else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceDIte, Fin.le_def]

/-! ### 4. `PoMFRIT` `blind_sign::{eval_sig_constraint, SigRelation}` refinement -/

/-- Exact refinement of `blind_sign.eval_sig_constraint` over any `QsFieldSemantics inst F`:
returns a degree-`2` wire evaluating to
`qsEvalCombinedPublicMap P l s_wit + ∑ k, l k * r_wit k + ∑ k, l k * embedByte h[k]`. -/
theorem eval_sig_constraint_spec {Q Mac F : Type}
    [CommRing F] [CharP F 2] [Algebra GF128 F]
    {inst : voleith.qs.Qs Q Mac} (S : QsFieldSemantics inst F) {q : Q} (hq : S.inv q)
    (hwit : 1312 ≤ S.witLen)
    (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256)
    (vk : uov.PublicKey) (hvk : ExpandedUovPublicKey P vk.expandedBytes)
    (h : Aeneas.Std.Array Std.U8 45#usize)
    (comb : circuit.uov.Combination) (hcomb : CombinationValid comb) :
    let witByte (off : ℕ) : F :=
      ∑ j : Fin 8, S.wit q (8 * off + j.val) * algebraMap GF128 F (embedBasis j)
    let lVal := combinationCoeffs comb
    ∃ res, blind_sign.eval_sig_constraint inst q vk h comb = .ok res ∧
      S.valVal res =
        qsEvalCombinedPublicMap P lVal (fun i => witByte (45 + i.val)) +
        (∑ k : Fin 45, algebraMap GF128 F (lVal k) * witByte k.val) +
        algebraMap GF128 F (combineBytes lVal (arrayToFixedBytes h)) := by
  dsimp only
  let witByte (off : ℕ) : F :=
    ∑ j : Fin 8, S.wit q (8 * off + j.val) * algebraMap GF128 F (embedBasis j)
  let lVal := combinationCoeffs comb
  -- Load `s : [QsVal<1>; 119]` from witness bytes `45..164`
  open blind_sign.eval_sig_constraint.closure.Insts in
  obtain ⟨sArr, hsArr, hsArrv⟩ := from_fn_spec (n := 119#usize)
    (CoreOpsFunctionFnMutTupleUsizeQsValClause0_Mac1 inst)
    q
    (fun k qv => k < 119 → S.valVal qv = witByte (45 + k))
    (fun k hk => by
      have hk119 : k < 119 := hk
      let kU : Std.Usize := UScalar.ofNatCore k (by have := (119#usize).hmax; omega)
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := 45#usize) (y := kU)
        (by have := usize_max_ge_u32; change 45 + k ≤ Usize.max; omega)
      have hidxv' : idx.val = 45 + k := hidxv
      obtain ⟨qv, hqv, hqvv⟩ := S.witness_byte_spec hq (i := idx) (by omega)
      refine ⟨qv, ?_, fun _ => by rw [hqvv, hidxv']⟩
      dsimp only [kU] at hidx
      simp only [
        CoreOpsFunctionFnMutTupleUsizeQsValClause0_Mac1.call_mut,
        blind_sign_wit_off_s_eq, hidx, hqv, bind_ok])
  obtain ⟨lp, hlp, hlpv⟩ := qs_eval_combined_public_map_spec S hq P vk hvk sArr comb hcomb
  obtain ⟨lr0, hlr0, hlr0v⟩ := S.val_const_spec (q := q) (D := 1#usize) 0#128 hq
  -- Loop0: `∑ k < 45, l[k] * r[k]`
  have hloop0 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (lr : voleith.qs.QsVal Mac 1#usize),
        iter.«end» = 45#usize → (hle : iter.start.val ≤ 45) → 45 - iter.start.val = rem →
        S.valVal lr =
          (∑ k ∈ Finset.range iter.start.val,
            if hk : k < 45 then algebraMap GF128 F (lVal ⟨k, hk⟩) * witByte k else 0) →
        ∃ lr1, blind_sign.eval_sig_constraint_loop0 inst iter q comb lr = .ok lr1 ∧
          S.valVal lr1 = ∑ k : Fin 45, algebraMap GF128 F (lVal k) * witByte k.val := by
    intro rem
    induction rem with
    | zero =>
      intro iter lr hend hle hrem hlr
      have hst45 : iter.start.val = 45 := by omega
      have hbody : blind_sign.eval_sig_constraint_loop0.body inst q comb iter lr =
          .ok (.done lr) := by
        simp only [blind_sign.eval_sig_constraint_loop0.body,
          range_next_none iter (by rw [hend]; change 45 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold blind_sign.eval_sig_constraint_loop0
      rw [loop_done _ _ _ hbody]
      refine ⟨lr, rfl, ?_⟩
      rw [hlr, hst45, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte]
    | succ rem ih =>
      intro iter lr hend hle hrem hlr
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 45; omega
      have hk45 : iter.start.val < 45 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hadd0 : 0#usize + iter.start = Result.ok iter.start := by
        obtain ⟨z, hz, hzv⟩ := usize_add_ok (x := 0#usize) (y := iter.start)
          (by have := usize_max_ge_u32; change 0 + iter.start.val ≤ Usize.max; omega)
        exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq
          (by rw [hzv]; change 0 + _ = _; omega)))
      obtain ⟨rk, hrk, hrkv⟩ := S.witness_byte_spec hq (i := iter.start) (by omega)
      have hcoeff := combination_coeff_spec comb iter.start hk45
      obtain ⟨sc, hsc, hscv⟩ := S.val_scale_spec
        (comb.l.val[iter.start.val]'(by rw [comb.l.property]; exact hk45)) rk hq
      obtain ⟨lr1, hlr1, hlr1v⟩ := S.val_add_spec lr sc hq
      have hbody : blind_sign.eval_sig_constraint_loop0.body inst q comb iter lr =
          .ok (.cont (iter1, lr1)) := by
        simp only [blind_sign.eval_sig_constraint_loop0.body, hnext, bind_ok, uncurry_apply_pair,
          blind_sign.WIT_OFF_R, hadd0, hrk, hcoeff, hsc, hlr1]
      unfold blind_sign.eval_sig_constraint_loop0
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 lr1 (hend1.trans hend) (by omega) (by omega)
      rw [hlr1v, hlr, hscv, hrkv, hst1, Finset.sum_range_succ, dite_eq_left hk45]
      rfl
  obtain ⟨lr1, hlr1, hlr1v⟩ := hloop0 45 { start := 0#usize, «end» := 45#usize } lr0
    rfl (by decide) (by decide) (by rw [hlr0v, blockToGF128_zero, map_zero]; simp)
  -- Loop1: `Wide` accumulation of `∑ k < 45, l[k] * embedByte h[k]`
  have hloop1 :
      ∀ (rem : ℕ) (iter : core.ops.range.Range Std.Usize) (lh : voleith.gf128.Wide),
        iter.«end» = 45#usize → (hle : iter.start.val ≤ 45) → 45 - iter.start.val = rem →
        AdjoinRoot.mk (leastIrreducible 128) (wideToPoly lh) =
          (∑ k ∈ Finset.range iter.start.val,
            if hk : k < 45 then lVal ⟨k, hk⟩ * embedByte (arrayToFixedBytes h ⟨k, hk⟩) else 0) →
        ∃ lh1 lh1_r, blind_sign.eval_sig_constraint_loop1 iter h comb lh = .ok lh1 ∧
          voleith.gf128.Wide.reduce lh1 = .ok lh1_r ∧
          blockToGF128 lh1_r = combineBytes lVal (arrayToFixedBytes h) := by
    intro rem
    induction rem with
    | zero =>
      intro iter lh hend hle hrem hlhv
      have hst45 : iter.start.val = 45 := by omega
      have hbody : blind_sign.eval_sig_constraint_loop1.body h comb iter lh = .ok (.done lh) := by
        simp only [blind_sign.eval_sig_constraint_loop1.body,
          range_next_none iter (by rw [hend]; change 45 ≤ iter.start.val; omega), bind_ok,
          uncurry_apply_pair]
      unfold blind_sign.eval_sig_constraint_loop1
      rw [loop_done _ _ _ hbody]
      obtain ⟨lhr, hlhr, hlhrv⟩ := wide_reduce_gf128_spec lh
      refine ⟨lh, lhr, rfl, hlhr, ?_⟩
      rw [hlhrv, hlhv, hst45, ← Fin.sum_univ_eq_sum_range]
      unfold combineBytes
      refine Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte, Fin.eta]
    | succ rem ih =>
      intro iter lh hend hle hrem hlhv
      have hlt : iter.start.val < iter.«end».val := by rw [hend]; change iter.start.val < 45; omega
      have hk45 : iter.start.val < 45 := by rw [hend] at hlt; exact hlt
      obtain ⟨iter1, hnext, hst1, hend1⟩ := range_next_some iter hlt
      have hcoeff := combination_coeff_spec comb iter.start hk45
      have hh_get := array_index_ok h iter.start
        (by rw [h.property]; change iter.start.val < 45; omega)
      obtain ⟨eb, heb, hebv, _⟩ :=
        embed8_spec (h.val[iter.start.val]'(by rw [h.property]; change iter.start.val < 45; omega))
      obtain ⟨lh1, hlh1, hlh1p⟩ := wide_add_mul_spec lh
        (comb.l.val[iter.start.val]'(by rw [comb.l.property]; exact hk45)) eb
      have hbody : blind_sign.eval_sig_constraint_loop1.body h comb iter lh =
          .ok (.cont (iter1, lh1)) := by
        simp only [blind_sign.eval_sig_constraint_loop1.body, hnext, bind_ok, uncurry_apply_pair,
          hcoeff, hh_get, heb, hlh1]
      unfold blind_sign.eval_sig_constraint_loop1
      rw [loop_cont _ _ _ hbody]
      apply ih iter1 lh1 (hend1.trans hend) (by omega) (by omega)
      rw [hlh1p, map_add, map_mul, hlhv, hst1, Finset.sum_range_succ, dite_eq_left hk45,
        show AdjoinRoot.mk (leastIrreducible 128) (blockToPoly
          (comb.l.val[iter.start.val]'(by rw [comb.l.property]; exact hk45))) =
          lVal ⟨iter.start.val, hk45⟩ from (mk_blockToPoly_eq_blockToGF128 _),
        show AdjoinRoot.mk (leastIrreducible 128) (blockToPoly eb) =
          embedByte (arrayToFixedBytes h ⟨iter.start.val, hk45⟩) from
          (mk_blockToPoly_eq_blockToGF128 eb).trans hebv]
  obtain ⟨w0, hw0, hw0p⟩ := wide_zero_spec
  obtain ⟨lh1, lh1_r, hlh1, hlh1_r, hlh1_rv⟩ := hloop1 45 { start := 0#usize, «end» := 45#usize } w0
    rfl (by decide) (by decide) (by rw [hw0p, map_zero]; simp)
  obtain ⟨qv, hqv, hqvv⟩ := S.val_const_spec (q := q) (D := 1#usize) lh1_r hq
  obtain ⟨lrh, hlrh, hlrhv⟩ := S.val_add_spec lr1 qv hq
  obtain ⟨qv1, hqv1, hqv1v⟩ := S.val_lift_spec 2#usize lrh hq (by decide)
  obtain ⟨res, hres, hresv⟩ := S.val_add_spec lp qv1 hq
  refine ⟨res, ?_, ?_⟩
  · unfold blind_sign.eval_sig_constraint
    rw [uov.M]
    simp only [hsArr, hlp, _root_.voleith.block.Block.ZERO, hlr0, hlr1, hw0, hlh1, hlh1_r,
      hqv, hlrh, hqv1, hres, bind_ok]
  · rw [hresv, hlpv, hqv1v, hlrhv, hlr1v, hqvv, hlh1_rv, add_assoc]
    have hs_eq :
        (fun i : Fin 119 => S.valVal (sArr.val[i.val]'(by rw [sArr.property]; exact i.isLt))) =
        fun i : Fin 119 => witByte (45 + i.val) :=
      funext fun i => hsArrv i.val i.isLt i.isLt
    rw [hs_eq]

/-- Helper: if witness bits at `8 * off .. 8 * off + 7` are the LSB-first bits of `b : Byte`
in `GF128`, then `∑ j, wit(8*off + j) * embedBasis j = embedByte b`. -/
private lemma witByte_eq_embedByte (w : ℕ → GF128) (off : ℕ) (b : Cslib.Crypto.Byte)
    (h : ∀ j : Fin 8, w (8 * off + j.val) = boolToRing GF128 (b.val.testBit j.val)) :
    (∑ j : Fin 8, w (8 * off + j.val) * algebraMap GF128 GF128 (embedBasis j)) = embedByte b := by
  unfold embedByte
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j, Algebra.algebraMap_self, RingHom.id_apply]
  cases b.val.testBit j.val <;> simp [boolToRing]

/-- Specialization of `eval_sig_constraint_spec` to `F = GF128` on a Boolean witness encoding
`r : FixedBytes 45` at bytes `0..45` and `s : FixedBytes 119` at bytes `45..164`: matches
`PoMFRIT.pomfritUovRlcResidual` identically! -/
theorem eval_sig_constraint_gf128_eq_pomfritUovRlcResidual {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsFieldSemantics inst GF128) {q : Q} (hq : S.inv q)
    (hwit : 1312 ≤ S.witLen)
    (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256)
    (vk : uov.PublicKey) (hvk : ExpandedUovPublicKey P vk.expandedBytes)
    (h : Aeneas.Std.Array Std.U8 45#usize)
    (comb : circuit.uov.Combination) (hcomb : CombinationValid comb)
    (r : FixedBytes 45) (s : FixedBytes 119)
    (hr : ∀ (k : Fin 45) (j : Fin 8),
      S.wit q (8 * k.val + j.val) = boolToRing GF128 ((r k).val.testBit j.val))
    (hs : ∀ (i : Fin 119) (j : Fin 8),
      S.wit q (8 * (45 + i.val) + j.val) = boolToRing GF128 ((s i).val.testBit j.val)) :
    ∃ res, blind_sign.eval_sig_constraint inst q vk h comb = .ok res ∧
      S.valVal res =
        pomfritUovRlcResidual P (combinationCoeffs comb) (arrayToFixedBytes h) r s := by
  obtain ⟨res, hres, hresv⟩ := eval_sig_constraint_spec S hq hwit P vk hvk h comb hcomb
  refine ⟨res, hres, ?_⟩
  rw [hresv]
  have hs_emb : (fun i : Fin 119 =>
      ∑ j : Fin 8, S.wit q (8 * (45 + i.val) + j.val) *
        algebraMap GF128 GF128 (embedBasis j)) = fun i => embedByte (s i) :=
    funext fun i => witByte_eq_embedByte (S.wit q) (45 + i.val) (s i) (hs i)
  have hr_emb : (∑ k : Fin 45, algebraMap GF128 GF128 (combinationCoeffs comb k) *
      ∑ j : Fin 8, S.wit q (8 * k.val + j.val) * algebraMap GF128 GF128 (embedBasis j)) =
      combineBytes (combinationCoeffs comb) r := by
    unfold combineBytes
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [witByte_eq_embedByte (S.wit q) k.val (r k) (hr k),
      Algebra.algebraMap_self, RingHom.id_apply]
  rw [hs_emb, hr_emb, Algebra.algebraMap_self, RingHom.id_apply]
  rfl

/-- End-to-end refinement of `blind_sign.SigRelation::constraints`: emits the `1312` Boolean
witness-bit constraints followed by the single degree-`2` PoMFRIT UOV RLC constraint; on any
Boolean witness `(r, s)` in `GF128`, the final constraint equals `PoMFRIT.pomfritUovRlcResidual`
(directly inheriting `pomfritUovRlc_complete` and the `2^-128` `pomfritUovRlc_soundness_error`). -/
theorem pomfrit_sig_relation_constraints_gf128_spec {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsFieldSemantics inst GF128) {q : Q} (hq : S.inv q)
    (hwit : 1312 ≤ S.witLen) (hdeg : 2 ≤ S.maxDeg)
    (P : Fin 45 → Matrix (Fin 119) (Fin 119) F256)
    (self : blind_sign.SigRelation) (hvk : ExpandedUovPublicKey P self.vk.expandedBytes)
    (chal2 : Aeneas.Std.Array Std.U8 56#usize)
    (r : FixedBytes 45) (s : FixedBytes 119)
    (hr : ∀ (k : Fin 45) (j : Fin 8),
      S.wit q (8 * k.val + j.val) = boolToRing GF128 ((r k).val.testBit j.val))
    (hs : ∀ (i : Fin 119) (j : Fin 8),
      S.wit q (8 * (45 + i.val) + j.val) = boolToRing GF128 ((s i).val.testBit j.val)) :
    ∃ (q' : Q) (comb : circuit.uov.Combination),
      circuit.uov.Combination.new chal2 (fixedBytesToArray 4#usize blindSignDstCombine) = .ok comb ∧
      blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.constraints inst self q chal2 =
        .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++
        List.ofFn (fun i : Fin 1312 => S.wit q i.val * (S.wit q i.val + 1)) ++
        [pomfritUovRlcResidual P (combinationCoeffs comb) (arrayToFixedBytes self.h) r s] := by
  have h1312 : (8#usize * 164#usize : Result Std.Usize) = .ok 1312#usize := by
    obtain ⟨z, hz, hzv⟩ := usize_mul_ok (x := 8#usize) (y := 164#usize)
      (by have := usize_max_ge_u32; change 8 * 164 ≤ Usize.max; omega)
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  obtain ⟨q1, hq1, hinv1, hwit1, hc1⟩ :=
    add_bit_constraints_spec S.toQsSemantics hq 1312#usize hwit hdeg
  obtain ⟨comb, hcomb, hvalid, _⟩ :=
    combination_new_spec chal2 (fixedBytesToArray 4#usize blindSignDstCombine)
  have hr1 : ∀ (k : Fin 45) (j : Fin 8),
      S.wit q1 (8 * k.val + j.val) = boolToRing GF128 ((r k).val.testBit j.val) := by
    rw [hwit1]; exact hr
  have hs1 : ∀ (i : Fin 119) (j : Fin 8),
      S.wit q1 (8 * (45 + i.val) + j.val) = boolToRing GF128 ((s i).val.testBit j.val) := by
    rw [hwit1]; exact hs
  obtain ⟨res, hres, hresv⟩ :=
    eval_sig_constraint_gf128_eq_pomfritUovRlcResidual S hinv1 hwit P self.vk hvk self.h
      comb hvalid r s hr1 hs1
  obtain ⟨q2, hq2, hinv2, hwit2, hc2⟩ := S.add_constraint_spec res hinv1 hdeg
  refine ⟨q2, comb, hcomb, ?_, hinv2, hwit2.trans hwit1, ?_⟩
  · unfold blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.constraints
    rw [blind_sign_witness_bytes_eq.1, bind_ok, h1312, bind_ok, hq1, bind_ok,
      dst_blind_sign_combine_eq, bind_ok, hcomb, bind_ok, hres, bind_ok, hq2]
  · rw [hc2, hc1, hresv]; rfl

/-- `blind_sign.SigRelation::hash_instance` absorbs `vk.digest || h || challenge_digest` (109 B)
into the SHAKE128 transcript sponge. -/
theorem pomfrit_sig_relation_hash_instance_spec
    (self : blind_sign.SigRelation) (h : voleith.hash.Shake 168#usize) :
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.hash_instance self h =
      .ok ⟨h.absorbed ++ self.vk.digestBytes.val ++ self.h.val ++ self.challenge_digest.val,
        h.offset⟩ := by
  simp only [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.hash_instance,
    uov.PublicKey.digest, voleith.hash.Shake.update, lift, Array.val_to_slice, id_eq,
    bind_ok, uncurry_apply_pair]

/-- Metadata constants of `blind_sign.SigRelation` (`DST = blindSignDstProof`, `QS_DEGREE = 2`,
`REUSE_CRT_WITNESS = false`, `witness_bytes = 164`, `witness_prefix_bytes = 45`). -/
theorem pomfrit_sig_relation_metadata (self : blind_sign.SigRelation) :
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.DST =
      .ok (fixedBytesToArray 4#usize blindSignDstProof) ∧
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.QS_DEGREE = 2#usize ∧
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.REUSE_CRT_WITNESS = false ∧
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.witness_bytes self =
      .ok 164#usize ∧
    blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.witness_prefix_bytes self =
      .ok 45#usize := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.DST, dst_blind_sign_proof_eq]
  · rw [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.QS_DEGREE]
  · rw [blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.REUSE_CRT_WITNESS]
  · unfold blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.witness_bytes
    exact blind_sign_witness_bytes_eq.1
  · unfold blind_sign.SigRelation.Insts.Vole_moleVoleithRelationEm128f.witness_prefix_bytes
    rw [uov.M]

end VoleMoleRefinement
