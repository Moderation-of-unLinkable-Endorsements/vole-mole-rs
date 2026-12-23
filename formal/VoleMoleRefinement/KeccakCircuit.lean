/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm
import all Aeneas.Std.Alloc.Vec.IntoIter

/-!
# Refinement of the Aeneas-extracted `Keccak-p[800, 12]` QuickSilver circuit

Proves that the Aeneas-extracted Rust functions in `vole_mole.circuit.keccak800`
(`idx`, `theta_rho_pi`, `theta_rho_pi_inverse`, `round`, `iota_chi_inverse`, `qs_input`,
`load_state`, `meet`, `backward3`, and `qs_keccak`) terminate without panic, satisfy all
QuickSilver degree invariants, and refine the algebraic specification in
`CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm`.

## Main results

* `idx_spec`: flat FIPS 202 bit indexing `32 * (5 * y + x) + z`.
* `theta_rho_pi_spec`, `theta_rho_pi_inverse_spec`: forward and inverse linear layers over any
  commutative ring `F`.
* `round_spec`, `iota_chi_inverse_spec`, `backward3_spec`, `meet_spec`: QuickSilver round,
  inverse `ι`/`χ`, 3-round backward evaluation, and degree-27 meet constraint emission.
* `qs_input_spec`, `load_state_spec`: witness/public input wire assembly.
* `qs_keccak_spec`, `qs_keccak_iff`: full single-state (`s7`) `Keccak-p[800, 12]` refinement and
  exact `ZMod 2` soundness/completeness equivalence.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open vole_mole
open scoped Fin.CommRing

/-! ### Unfolding lemma for `Aeneas.Std.Alloc.Vec.IntoIter`

Consumer of `import all Aeneas.Std.Alloc.Vec.IntoIter` (for `iterToList.eq_1`). -/

private lemma iterToList_eq {T : Type*} {IntoIter : Type*}
    (iterInst : core.iter.traits.iterator.Iterator IntoIter T)
    (iter : IntoIter) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList iterInst iter acc = (do
      let (opt, iter') ← iterInst.next iter
      match opt with
      | none => .ok acc.reverse
      | some item => alloc.vec.FromIteratorVec.iterToList iterInst iter' (item :: acc)) :=
  alloc.vec.FromIteratorVec.iterToList.eq_1 iterInst iter acc

/-! ### Basic Aeneas `Result`, scalar, container, and loop helpers -/

private lemma spec_elim {α : Type*} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = .ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private lemma usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  change 32 ≤ System.Platform.numBits
  rcases System.Platform.numBits_eq with h | h <;> omega

private lemma usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_eq]
  rcases System.Platform.numBits_eq with h | h
  · rw [h]
  · rw [h]; decide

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

private lemma slice_index_ok {α : Type*} (s : Slice α) (i : Std.Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (Slice.index_usize_spec s i h)
  exact hx

private lemma array_index_ok {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_usize a i = .ok a.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (Aeneas.Std.Array.index_usize_spec a i h)
  exact hx

private lemma array_index_mut_ok {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (h : i.val < a.val.length) :
    Aeneas.Std.Array.index_mut_usize a i = .ok (a.val[i.val], a.set i) := by
  obtain ⟨⟨x, back⟩, hx, rfl, rfl⟩ := spec_elim (Aeneas.Std.Array.index_mut_usize_spec a i h)
  exact hx

private lemma array_update_ok {α : Type*} {n : Std.Usize} (a : Aeneas.Std.Array α n)
    (i : Std.Usize) (x : α) (h : i.val < a.val.length) :
    Aeneas.Std.Array.update a i x = .ok (a.set i x) := by
  obtain ⟨nv, hnv, rfl⟩ := spec_elim (Aeneas.Std.Array.update_spec a i x h)
  exact hnv

private lemma vec_index_ok {α : Type*} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    v.index_usize i = .ok v.val[i.val] := by
  obtain ⟨x, hx, rfl⟩ := spec_elim (alloc.vec.Vec.index_usize_spec v i h)
  exact hx

private lemma vec_index_mut_ok {α : Type*} (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    v.index_mut_usize i = .ok (v.val[i.val], v.set i) := by
  obtain ⟨⟨x, back⟩, hx, rfl, rfl⟩ := spec_elim (alloc.vec.Vec.index_mut_usize_spec v i h)
  exact hx

private lemma vec_push_ok {α : Type*} (v : alloc.vec.Vec α) (x : α)
    (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] :=
  spec_elim (alloc.vec.Vec.push_spec v x h)

private lemma range_next_lt {s e : Std.Usize} (h : s.val < e.val) :
    ∃ s' : Std.Usize, s'.val = s.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize
        { start := s, «end» := e } = .ok (some s, { start := s', «end» := e }) := by
  have hle : s.val + (1#usize).val ≤ UScalar.max .Usize := by
    have he := e.hmax
    rw [UScalar.max_def]
    change s.val + 1 ≤ 2 ^ UScalarTy.Usize.numBits - 1
    omega
  refine ⟨UScalar.ofNatCore (s.val + 1) (by have := e.hmax; omega), rfl, ?_⟩
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    core.clone.CloneUsize, core.clone.impls.CloneUsize.clone, liftFun1, liftFun2,
    core.iter.range.UScalarStep.forward_checked, h, decide_true, bind_ok, ↓reduceIte,
    hle, ↓reduceDIte]
  rfl

private lemma range_next_ge {s e : Std.Usize} (h : e.val ≤ s.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e } = .ok (none, { start := s, «end» := e }) := by
  have hlt : ¬ s.val < e.val := by omega
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    liftFun2, hlt, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]

private lemma loop_cont {α β : Type*} (body : α → Result (ControlFlow α β)) (x x' : α)
    (h : body x = .ok (.cont x')) : loop body x = loop body x' := by
  rw [loop.eq_1, h, bind_ok]

private lemma loop_done {α β : Type*} (body : α → Result (ControlFlow α β)) (x : α) (y : β)
    (h : body x = .ok (.done y)) : loop body x = .ok y := by
  rw [loop.eq_1, h, bind_ok]

private lemma range_loop_ind {S : Type}
    (body : core.ops.range.Range Std.Usize → S →
      Result (ControlFlow (core.ops.range.Range Std.Usize × S) S))
    (stop : Std.Usize) (inv : ℕ → S → Prop)
    (hdone : ∀ (s : Std.Usize) (st : S), s.val = stop.val → inv s.val st →
      body { start := s, «end» := stop } st = .ok (.done st))
    (hstep : ∀ (s : Std.Usize) (st : S), s.val < stop.val → inv s.val st →
      ∃ (s' : Std.Usize) (st' : S), s'.val = s.val + 1 ∧
        body { start := s, «end» := stop } st =
          .ok (.cont ({ start := s', «end» := stop }, st')) ∧
        inv s'.val st') :
    ∀ (k : ℕ) (s : Std.Usize) (st : S), stop.val - s.val = k → s.val ≤ stop.val → inv s.val st →
      ∃ st', loop (fun (it, x) => body it x) ({ start := s, «end» := stop }, st) = .ok st' ∧
        inv stop.val st' := by
  intro k
  induction k with
  | zero =>
    intro s st hk hle hinv
    have heq : s.val = stop.val := by omega
    rw [loop.eq_1]
    dsimp only
    rw [hdone s st heq hinv]
    simp only [bind_ok]
    exact ⟨st, rfl, heq ▸ hinv⟩
  | succ k ih =>
    intro s st hk hle hinv
    have hlt : s.val < stop.val := by omega
    obtain ⟨s', st', hs', hbody, hinv'⟩ := hstep s st hlt hinv
    rw [loop.eq_1]
    dsimp only
    rw [hbody]
    simp only [bind_ok]
    exact ih s' st' (by omega) (by omega) hinv'

private lemma iterToList_range_map_aux {C B : Type}
    (fnInst : core.ops.function.FnMut C Std.Usize B) (c : C) (stop : Std.Usize)
    (P : ℕ → B → Prop)
    (hf : ∀ (i : Std.Usize), i.val < stop.val →
      ∃ y, fnInst.call_mut c i = .ok (y, c) ∧ P i.val y) :
    ∀ (k : ℕ) (s : Std.Usize) (acc : List B)
      (_hk : stop.val - s.val = k) (_hle : s.val ≤ stop.val)
      (hlen : acc.length = s.val)
      (_hP : ∀ (j : ℕ) (hj : j < s.val),
        P j (acc.reverse[j]'(by rw [List.length_reverse]; omega))),
      ∃ l, alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnInst)
        ⟨{ start := s, «end» := stop }, c⟩ acc = .ok l ∧
        l.length = stop.val ∧
        ∀ (j : ℕ) (hj : j < l.length), P j l[j] := by
  intro k
  induction k with
  | zero =>
    intro s acc hk hle hlen hP
    have heq : s.val = stop.val := by omega
    have hstep :
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnInst).next
          ⟨{ start := s, «end» := stop }, c⟩ =
        .ok (none, ⟨{ start := s, «end» := stop }, c⟩) := by
      simp only [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next,
        range_next_ge (by omega : stop.val ≤ s.val), bind_ok]
      rfl
    rw [iterToList_eq, hstep, bind_ok]
    refine ⟨acc.reverse, rfl, by rw [List.length_reverse, hlen, heq], ?_⟩
    intro j hj
    rw [List.length_reverse, hlen] at hj
    exact hP j hj
  | succ k ih =>
    intro s acc hk hle hlen hP
    have hlt : s.val < stop.val := by omega
    obtain ⟨s', hs', hnext⟩ := range_next_lt hlt
    obtain ⟨y, hy, hPy⟩ := hf s hlt
    have hstep :
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnInst).next
          ⟨{ start := s, «end» := stop }, c⟩ =
        .ok (some y, ⟨{ start := s', «end» := stop }, c⟩) := by
      simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, hnext, hy]
    rw [iterToList_eq, hstep, bind_ok]
    exact ih s' (y :: acc) (by omega) (by omega) (by simp only [List.length_cons]; omega) (by
      intro j hj
      simp only [List.reverse_cons]
      by_cases hjs : j < s.val
      · have hjl : j < acc.reverse.length := by rw [List.length_reverse]; omega
        rw [List.getElem_append_left hjl]
        exact hP j hjs
      · have hjeq : j = s.val := by omega
        subst hjeq
        have hjl : acc.reverse.length ≤ s.val := by rw [List.length_reverse, hlen]
        rw [List.getElem_append_right hjl]
        have h0 : s.val - acc.reverse.length = 0 := by rw [List.length_reverse, hlen]; omega
        simp only [h0, List.getElem_cons_zero]
        exact hPy)

private lemma range_map_collect_spec {C B : Type}
    (fnInst : core.ops.function.FnMut C Std.Usize B) (c : C) (stop : Std.Usize)
    (P : ℕ → B → Prop)
    (hf : ∀ (i : Std.Usize), i.val < stop.val →
      ∃ y, fnInst.call_mut c i = .ok (y, c) ∧ P i.val y) :
    ∃ v : alloc.vec.Vec B,
      (do
        let m ← core.iter.traits.iterator.Iterator.map.default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          fnInst { start := 0#usize, «end» := stop } c
        core.iter.traits.iterator.Iterator.collect.default
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) fnInst)
          (core.iter.traits.collect.FromIteratorVec B) m) = .ok v ∧
      v.val.length = stop.val ∧
      ∀ (j : ℕ) (hj : j < v.val.length), P j v.val[j] := by
  obtain ⟨l, hl, hlen, hP⟩ := iterToList_range_map_aux fnInst c stop P hf
    stop.val 0#usize [] (by simp) (Nat.zero_le _) rfl (fun _ hj => by simp at hj)
  have hmax : l.length ≤ Usize.max := by
    rw [hlen, Usize.max_def, Usize.numBits_eq]
    have hs : stop.val < 2 ^ System.Platform.numBits := stop.hmax
    omega
  refine ⟨alloc.vec.Vec.from l hmax, ?_, ?_, ?_⟩
  · simp only [core.iter.traits.iterator.Iterator.map.default,
      core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      bind_ok, bind_tc_ok, hl, hmax, ↓reduceDIte]
  · rw [alloc.vec.Vec.from_val]; exact hlen
  · intro j hj
    simp only [alloc.vec.Vec.from_val] at hj ⊢
    exact hP j hj

/-! ### Pure evaluation and verification of `RHO` and `RC` -/

private def rhoPureLoop : ℕ → List (List ℕ) → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, out, _, _, _ => out
  | k + 1, out, x, y, t =>
    let v := ((t + 1) * (t + 2) / 2) % 32
    let row := (out.getD x []).set y v
    let out' := out.set x row
    let ny := (2 * x + 3 * y) % 5
    rhoPureLoop k out' y ny (t + 1)

private def rhoPure : List (List ℕ) :=
  rhoPureLoop 24 (List.replicate 5 (List.replicate 5 0)) 1 0 0

private lemma rhoPure_eq_rhoOffset :
    ∀ (x y : Fin 5), (rhoPure.getD x.val []).getD y.val 0 = (rhoOffset x y).val := by
  decide

private def rhoShape (a : Aeneas.Std.Array (Aeneas.Std.Array Std.U32 5#usize) 5#usize) :
    List (List ℕ) :=
  a.val.map (fun row => row.val.map UScalar.val)

private lemma rho_loop_spec :
    ∀ (k : ℕ) (out : Aeneas.Std.Array (Aeneas.Std.Array Std.U32 5#usize) 5#usize)
      (x y t : Std.Usize),
      24 - t.val = k → t.val ≤ 24 → x.val < 5 → y.val < 5 →
      ∃ out', circuit.keccak800.RHO_loop out x y t = .ok out' ∧
        rhoShape out' = rhoPureLoop k (rhoShape out) x.val y.val t.val := by
  intro k
  induction k with
  | zero =>
    intro out x y t hk htle _ _
    have hge : ¬ t < 24#usize := by
      change ¬ t.val < 24; omega
    unfold circuit.keccak800.RHO_loop
    rw [loop.eq_1]
    simp only [circuit.keccak800.RHO_loop.body, hge, ↓reduceIte, bind_ok]
    exact ⟨out, rfl, rfl⟩
  | succ k ih =>
    intro out x y t hk htle hx hy
    have hlt : t.val < 24 := by omega
    have hlt' : t < 24#usize := hlt
    have hmax := usize_max_ge
    obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := t) (y := 1#usize) (by change t.val + 1 ≤ _; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := t) (y := 2#usize) (by change t.val + 2 ≤ _; omega)
    have hmul : i.val * i1.val ≤ Usize.max := by
      have : i.val ≤ 24 := by change _ = t.val + 1 at hiv; omega
      have : i1.val ≤ 25 := by change _ = t.val + 2 at hi1v; omega
      have : i.val * i1.val ≤ 24 * 25 := Nat.mul_le_mul ‹_› ‹_›
      omega
    obtain ⟨i2, hi2, hi2v⟩ := usize_mul_ok hmul
    obtain ⟨i3, hi3, hi3v⟩ := usize_div_ok i2 (y := 2#usize) (by decide)
    obtain ⟨i4, hi4, hi4v⟩ := usize_rem_ok i3 (y := 32#usize) (by decide)
    have hout_len : out.val.length = 5 := out.property
    have hidx_x := array_index_mut_ok out x (by omega)
    have hrow_len : (out.val[x.val]'(by omega)).val.length = 5 :=
      (out.val[x.val]'(by omega)).property
    have hupd_y := array_update_ok (out.val[x.val]'(by omega)) y (UScalar.cast .U32 i4) (by omega)
    obtain ⟨i6, hi6, hi6v⟩ := usize_mul_ok (x := 2#usize) (y := x)
      (by change 2 * x.val ≤ _; omega)
    obtain ⟨i7, hi7, hi7v⟩ := usize_mul_ok (x := 3#usize) (y := y)
      (by change 3 * y.val ≤ _; omega)
    obtain ⟨i8, hi8, hi8v⟩ := usize_add_ok (x := i6) (y := i7)
      (by change _ = 2 * x.val at hi6v; change _ = 3 * y.val at hi7v; omega)
    obtain ⟨ny, hny, hnyv⟩ := usize_rem_ok i8 (y := 5#usize) (by decide)
    have hbody : circuit.keccak800.RHO_loop.body out x y t =
        .ok (.cont (out.set x ((out.val[x.val]'(by omega)).set y (UScalar.cast .U32 i4)),
          y, ny, i)) := by
      unfold circuit.keccak800.RHO_loop.body
      rw [ite_eq_left hlt', circuit.keccak800.W.eq_1]
      simp [hi, hi1, hi2, hi3, hi4, hidx_x, hupd_y, hi6, hi7, hi8, hny, lift]
    unfold circuit.keccak800.RHO_loop
    rw [loop_cont _ _ _ hbody]
    change ∃ out', circuit.keccak800.RHO_loop
      (out.set x ((out.val[x.val]'(by omega)).set y (UScalar.cast .U32 i4))) y ny i = .ok out' ∧ _
    have hny_lt : ny.val < 5 := by
      rw [hnyv]; exact Nat.mod_lt _ (by decide)
    have hiv' : i.val = t.val + 1 := hiv
    obtain ⟨out', hout', hshape⟩ := ih _ y ny i (by omega) (by omega) hy hny_lt
    refine ⟨out', hout', ?_⟩
    rw [hshape]
    simp only [rhoPureLoop, rhoShape, Aeneas.Std.Array.set_val_eq, List.map_set,
      List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : x.val < out.val.length), Option.map_some,
      Option.getD_some, UScalar.cast_val_eq]
    have hi4_eq : i4.val % 2 ^ UScalarTy.U32.numBits = (t.val + 1) * (t.val + 2) / 2 % 32 := by
      have : i4.val = (t.val + 1) * (t.val + 2) / 2 % 32 := by
        rw [hi4v, hi3v, hi2v, hiv, hi1v]; rfl
      rw [this, Nat.mod_eq_of_lt]
      have : (t.val + 1) * (t.val + 2) / 2 % 32 < 32 := Nat.mod_lt _ (by decide)
      change _ < 2 ^ 32; omega
    have hny_eq : ny.val = (2 * x.val + 3 * y.val) % 5 := by
      rw [hnyv, hi8v, hi6v, hi7v]; rfl
    rw [hi4_eq, hny_eq, hiv']

private lemma rho_spec :
    ∃ rho, circuit.keccak800.RHO = .ok rho ∧
      ∀ (x y : Fin 5),
        ((rho.val[x.val]'(by have := rho.property; change rho.val.length = 5 at this; omega)).val[
          y.val]'(by
            have h := (rho.val[x.val]'(by
              have := rho.property; change rho.val.length = 5 at this; omega)).property
            change _ = 5 at h; omega)).val = (rhoOffset x y).val := by
  rw [circuit.keccak800.RHO.eq_1]
  obtain ⟨rho, hrho, hshape⟩ := rho_loop_spec 24
    (Aeneas.Std.Array.repeat 5#usize (Aeneas.Std.Array.repeat 5#usize 0#u32))
    1#usize 0#usize 0#usize rfl (by decide) (by decide) (by decide)
  have hinit : rhoShape (Aeneas.Std.Array.repeat 5#usize (Aeneas.Std.Array.repeat 5#usize 0#u32)) =
      List.replicate 5 (List.replicate 5 0) := by
    simp only [rhoShape, Aeneas.Std.Array.repeat_val, List.map_replicate]
    rfl
  rw [hinit] at hshape
  have hrho_eq : rhoShape rho = rhoPure := hshape
  refine ⟨rho, hrho, fun x y => ?_⟩
  have h := rhoPure_eq_rhoOffset x y
  rw [← hrho_eq] at h
  have hx : x.val < rho.val.length := by
    have := rho.property; change rho.val.length = 5 at this; omega
  have hy : y.val < rho.val[x.val].val.length := by
    have := rho.val[x.val].property; change _ = 5 at this; omega
  simpa only [rhoShape, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some,
    List.getElem?_eq_getElem hy] using h

private def rcBitStep (r : ℕ) : ℕ :=
  let r1 := r <<< 1
  let r8 := (r1 >>> 8) &&& 1
  let m := r8 ||| (r8 <<< 4) ||| (r8 <<< 5) ||| (r8 <<< 6)
  (r1 ^^^ m) &&& 255

private def rcBitPureLoop : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => rcBitPureLoop k (rcBitStep r)

private def rcBitPure (t : ℕ) : ℕ :=
  if t % 255 = 0 then 1 else (rcBitPureLoop (t % 255) 1) &&& 1

private def rcWordPureLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, rc, _ => rc
  | k + 1, ir, rc, j =>
    let b := rcBitPure (j + 7 * ir)
    let sh := (1 <<< j) - 1
    rcWordPureLoop k ir (rc ||| (b <<< sh)) (j + 1)

private def rcWordPure (ir : ℕ) : ℕ := rcWordPureLoop 6 ir 0 0

private lemma rcBitPureLoop_add (a b r : ℕ) :
    rcBitPureLoop (a + b) r = rcBitPureLoop b (rcBitPureLoop a r) := by
  induction a generalizing r with
  | zero => simp only [Nat.zero_add, rcBitPureLoop]
  | succ a ih => rw [Nat.succ_add]; exact ih (rcBitStep r)

private def rcCheckpoints : List ℕ :=
  [1, 128, 216, 26, 223, 9, 53, 79, 202, 112, 65, 236, 213, 205, 99, 171, 170, 42, 242, 232, 55, 62]

private lemma rcCheckpoints_step :
    ∀ k : Fin 21, rcBitPureLoop 7 (rcCheckpoints.getD k.val 0) =
      rcCheckpoints.getD (k.val + 1) 0 := by
  decide

private lemma rcBitPureLoop_mul7 (k : ℕ) (hk : k < 22) :
    rcBitPureLoop (7 * k) 1 = rcCheckpoints.getD k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, rcBitPureLoop_add, ih (by omega)]
    exact rcCheckpoints_step ⟨k, by omega⟩

private def rcWordFromState (s : ℕ) : ℕ :=
  (0 : ℕ) |||
    ((rcBitPureLoop 0 s &&& 1) <<< 0) |||
    ((rcBitPureLoop 1 s &&& 1) <<< 1) |||
    ((rcBitPureLoop 2 s &&& 1) <<< 3) |||
    ((rcBitPureLoop 3 s &&& 1) <<< 7) |||
    ((rcBitPureLoop 4 s &&& 1) <<< 15) |||
    ((rcBitPureLoop 5 s &&& 1) <<< 31)

private lemma rcWordFromState_eq :
    ∀ r : Fin 12, rcWordFromState (rcCheckpoints.getD (10 + r.val) 0) = keccakRCWords r := by
  decide

private lemma rcWordPure_eq_keccakRCWords (r : Fin 12) :
    rcWordPure (10 + r.val) = keccakRCWords r := by
  have hbit : ∀ j < 6, rcBitPure (j + 7 * (10 + r.val)) =
      rcBitPureLoop j (rcCheckpoints.getD (10 + r.val) 0) &&& 1 := by
    intro j hj
    have hlt : j + 7 * (10 + r.val) < 255 := by omega
    have hpos : j + 7 * (10 + r.val) ≠ 0 := by omega
    simp only [rcBitPure, Nat.mod_eq_of_lt hlt, hpos, ↓reduceIte]
    rw [Nat.add_comm, rcBitPureLoop_add, rcBitPureLoop_mul7 (10 + r.val) (by omega)]
  have hword : rcWordPure (10 + r.val) = rcWordFromState (rcCheckpoints.getD (10 + r.val) 0) := by
    simp only [rcWordPure, rcWordPureLoop, rcWordFromState,
      hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega),
      hbit 3 (by omega), hbit 4 (by omega), hbit 5 (by omega)]
    rfl
  exact hword.trans (rcWordFromState_eq r)

private lemma rc_bit_loop_spec (t : Std.Usize) :
    ∀ (k : ℕ) (r : Std.U32) (i : Std.Usize),
      t.val % 255 + 1 - i.val = k → r.val < 256 →
      ∃ r', circuit.keccak800.rc_bit_loop t r i = .ok r' ∧
        r'.val = rcBitPureLoop k r.val := by
  intro k
  induction k with
  | zero =>
    intro r i hk _
    obtain ⟨i1, hi1, hi1v⟩ := usize_rem_ok t (y := 255#usize) (by decide)
    have hgt : ¬ i ≤ i1 := by
      change ¬ i.val ≤ i1.val; change i1.val = t.val % 255 at hi1v; omega
    unfold circuit.keccak800.rc_bit_loop
    rw [loop.eq_1]
    simp only [circuit.keccak800.rc_bit_loop.body, hi1, bind_ok, hgt, ↓reduceIte]
    exact ⟨r, rfl, rfl⟩
  | succ k ih =>
    intro r i hk hr
    obtain ⟨i1, hi1, hi1v⟩ := usize_rem_ok t (y := 255#usize) (by decide)
    have hi1v' : i1.val = t.val % 255 := hi1v
    have hle : i ≤ i1 := by change i.val ≤ i1.val; omega
    obtain ⟨r1, hr1, hr1v, _⟩ := spec_elim (UScalar.ShiftLeft_IScalar_spec r 1#i32
      (UScalar.size .U32) (by decide) (by decide) rfl)
    obtain ⟨i2, hi2, hi2v, _⟩ := spec_elim (UScalar.ShiftRight_IScalar_spec r1 8#i32
      (by decide) (by decide))
    let r8 : Std.U32 := i2 &&& 1#u32
    obtain ⟨i3, hi3, hi3v, _⟩ := spec_elim (UScalar.ShiftLeft_IScalar_spec r8 4#i32
      (UScalar.size .U32) (by decide) (by decide) rfl)
    obtain ⟨i5, hi5, hi5v, _⟩ := spec_elim (UScalar.ShiftLeft_IScalar_spec r8 5#i32
      (UScalar.size .U32) (by decide) (by decide) rfl)
    obtain ⟨i7, hi7, hi7v, _⟩ := spec_elim (UScalar.ShiftLeft_IScalar_spec r8 6#i32
      (UScalar.size .U32) (by decide) (by decide) rfl)
    have hmax := usize_max_ge
    have hi_lt : i.val ≤ 254 := by
      have : t.val % 255 < 255 := Nat.mod_lt _ (by decide); omega
    obtain ⟨i9, hi9, hi9v⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by change i.val + 1 ≤ _; omega)
    let r3 : Std.U32 := (r1 ^^^ (((r8 ||| i3) ||| i5) ||| i7)) &&& 255#u32
    have hr3_lt : r3.val < 256 := by
      change ((r1 ^^^ (((r8 ||| i3) ||| i5) ||| i7)) &&& 255#u32).val < 256
      rw [UScalar.val_and]
      exact Nat.lt_succ_of_le (Nat.and_le_right (m := 255))
    have hsz : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
    have hr1_eq : r1.val = r.val <<< 1 := by
      rw [hr1v, hsz, show (1#i32).toNat = 1 from rfl, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]; omega
    have hr8_eq : r8.val = ((r.val <<< 1) >>> 8) &&& 1 := by
      change (i2 &&& 1#u32).val = _
      rw [UScalar.val_and, hi2v, hr1_eq]; rfl
    have hr8_le : r8.val ≤ 1 := by
      rw [hr8_eq]; exact Nat.and_le_right
    have hi3_eq : i3.val = r8.val <<< 4 := by
      rw [hi3v, hsz, show (4#i32).toNat = 4 from rfl, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]; omega
    have hi5_eq : i5.val = r8.val <<< 5 := by
      rw [hi5v, hsz, show (5#i32).toNat = 5 from rfl, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]; omega
    have hi7_eq : i7.val = r8.val <<< 6 := by
      rw [hi7v, hsz, show (6#i32).toNat = 6 from rfl, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]; omega
    have hr3_eq : r3.val = rcBitStep r.val := by
      simp only [r3, UScalar.val_and, UScalar.val_xor, UScalar.val_or,
        hr1_eq, hi3_eq, hi5_eq, hi7_eq, hr8_eq, rcBitStep]
      rfl
    have hbody : circuit.keccak800.rc_bit_loop.body t r i = .ok (.cont (r3, i9)) := by
      dsimp only [r8] at hi3 hi5 hi7
      simp only [circuit.keccak800.rc_bit_loop.body, hi1, bind_ok, hle, ↓reduceIte,
        hr1, hi2, lift, hi3, hi5, hi7, hi9, r3, r8]
    unfold circuit.keccak800.rc_bit_loop
    rw [loop_cont _ _ _ hbody]
    change ∃ r', circuit.keccak800.rc_bit_loop t r3 i9 = .ok r' ∧ _
    have hi9v' : i9.val = i.val + 1 := hi9v
    obtain ⟨r', hr', hr'v⟩ := ih r3 i9 (by omega) hr3_lt
    exact ⟨r', hr', by rw [hr'v, hr3_eq]; rfl⟩

private lemma rc_bit_spec (t : Std.Usize) :
    ∃ b, circuit.keccak800.rc_bit t = .ok b ∧ b.val = rcBitPure t.val ∧ b.val ≤ 1 := by
  unfold circuit.keccak800.rc_bit
  obtain ⟨i, hi, hiv⟩ := usize_rem_ok t (y := 255#usize) (by decide)
  have hiv' : i.val = t.val % 255 := hiv
  simp only [hi, bind_ok]
  by_cases h0 : i = 0#usize
  · have ht0 : t.val % 255 = 0 := by
      rw [← hiv', h0]; rfl
    simp only [h0, ↓reduceIte, rcBitPure, ht0]
    exact ⟨1#u32, rfl, rfl, by decide⟩
  · have ht0 : t.val % 255 ≠ 0 := by
      intro h; apply h0; apply UScalar.eq_of_val_eq; rw [hiv', h]; rfl
    obtain ⟨r, hr, hrv⟩ := rc_bit_loop_spec t (t.val % 255) 1#u32 1#usize
      (by change t.val % 255 + 1 - 1 = _; omega) (by decide)
    simp only [h0, ↓reduceIte, hr, bind_ok, rcBitPure, ht0]
    refine ⟨r &&& 1#u32, rfl, ?_, ?_⟩
    · rw [UScalar.val_and, hrv]; rfl
    · rw [UScalar.val_and]; exact Nat.and_le_right

private lemma rc_inner_loop_spec (ir : Std.Usize) (hir : ir.val < 22) :
    ∀ (k : ℕ) (rc : Std.U32) (j : Std.Usize),
      6 - j.val = k → j.val ≤ 6 →
      ∃ rc', circuit.keccak800.RC_loop0_loop0 ir rc j = .ok rc' ∧
        rc'.val = rcWordPureLoop k ir.val rc.val j.val := by
  intro k
  induction k with
  | zero =>
    intro rc j hk hle
    have hgt : ¬ j ≤ 5#usize := by change ¬ j.val ≤ 5; omega
    unfold circuit.keccak800.RC_loop0_loop0
    rw [loop.eq_1]
    simp only [circuit.keccak800.RC_loop0_loop0.body, hgt, ↓reduceIte, bind_ok]
    exact ⟨rc, rfl, rfl⟩
  | succ k ih =>
    intro rc j hk hle
    have hj5 : j.val ≤ 5 := by omega
    have hj5' : j ≤ 5#usize := hj5
    have hmax := usize_max_ge
    obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 7#usize) (y := ir)
      (by change 7 * ir.val ≤ _; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := j) (y := i)
      (by change _ = 7 * ir.val at hiv; omega)
    obtain ⟨i2, hi2, hi2v, hi2le⟩ := rc_bit_spec i1
    obtain ⟨i3, hi3, hi3v, _⟩ := spec_elim (UScalar.ShiftLeft_spec 1#u32 j (UScalar.size .U32)
      (by change j.val < 32; omega) rfl)
    have hsz : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
    have hpow_le : 2 ^ j.val ≤ 32 := by
      have : 2 ^ j.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hj5
      omega
    have hpow_pos : 1 ≤ 2 ^ j.val := Nat.one_le_two_pow
    have hi3_eq : i3.val = 1 <<< j.val := by
      rw [hi3v, hsz, show (1#u32).val = 1 from rfl, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq, one_mul]; omega
    have hi3_ge : (1#u32).val ≤ i3.val := by
      rw [hi3_eq, Nat.shiftLeft_eq, one_mul]; exact hpow_pos
    obtain ⟨i4, hi4, hi4v, _⟩ := spec_elim (UScalar.sub_spec hi3_ge)
    have hi4_lt : i4.val < 32 := by
      rw [hi4v, hi3_eq, Nat.shiftLeft_eq, one_mul]; change 2 ^ j.val - 1 < 32; omega
    obtain ⟨i5, hi5, hi5v, _⟩ := spec_elim (UScalar.ShiftLeft_spec i2 i4 (UScalar.size .U32)
      hi4_lt rfl)
    have hi5_eq : i5.val = i2.val <<< i4.val := by
      rw [hi5v, hsz, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq]
      have : 2 ^ i4.val ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
      have : i2.val * 2 ^ i4.val ≤ 1 * 2 ^ 31 := Nat.mul_le_mul hi2le this
      omega
    obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := j) (y := 1#usize)
      (by change j.val + 1 ≤ _; omega)
    have hbody : circuit.keccak800.RC_loop0_loop0.body ir rc j =
        .ok (.cont (rc ||| i5, j1)) := by
      simp only [circuit.keccak800.RC_loop0_loop0.body, hj5', ↓reduceIte,
        hi, hi1, hi2, hi3, hi4, hi5, lift, hj1, bind_ok]
    unfold circuit.keccak800.RC_loop0_loop0
    rw [loop_cont _ _ _ hbody]
    change ∃ rc', circuit.keccak800.RC_loop0_loop0 ir (rc ||| i5) j1 = .ok rc' ∧ _
    have hj1v' : j1.val = j.val + 1 := hj1v
    obtain ⟨rc', hrc', hrc'v⟩ := ih (rc ||| i5) j1 (by omega) (by omega)
    refine ⟨rc', hrc', ?_⟩
    rw [hrc'v, UScalar.val_or, hi5_eq, hi2v, hi4v, hi3_eq, hi1v, hiv, hj1v']
    rfl

private lemma rc_outer_loop_spec :
    ∀ (k : ℕ) (out : Aeneas.Std.Array Std.U32 12#usize) (i : Std.Usize)
      (_hk : 12 - i.val = k) (hle : i.val ≤ 12)
      (_hinv : ∀ (r : ℕ) (hr : r < i.val),
        (out.val[r]'(by have := out.property; change out.val.length = 12 at this; omega)).val =
          rcWordPure (10 + r)),
      ∃ out', circuit.keccak800.RC_loop0 out i = .ok out' ∧
        ∀ (r : Fin 12),
          (out'.val[r.val]'(by
            have := out'.property; change out'.val.length = 12 at this; omega)).val =
            rcWordPure (10 + r.val) := by
  intro k
  induction k with
  | zero =>
    intro out i hk hle hinv
    have hge : ¬ i < 12#usize := by change ¬ i.val < 12; omega
    unfold circuit.keccak800.RC_loop0
    rw [loop.eq_1]
    simp only [circuit.keccak800.RC_loop0.body, hge, ↓reduceIte, bind_ok]
    exact ⟨out, rfl, fun r => hinv r.val (by omega)⟩
  | succ k ih =>
    intro out i hk hle hinv
    have hlt : i.val < 12 := by omega
    have hlt' : i < 12#usize := hlt
    have hmax := usize_max_ge
    obtain ⟨ir, hir, hirv⟩ := usize_add_ok (x := 10#usize) (y := i)
      (by change 10 + i.val ≤ _; omega)
    have hirv' : ir.val = 10 + i.val := hirv
    obtain ⟨rc, hrc, hrcv⟩ := rc_inner_loop_spec ir (by omega) 6 0#u32 0#usize rfl (by decide)
    have hout_len : out.val.length = 12 := out.property
    have hupd := array_update_ok out i rc (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := 1#usize)
      (by change i.val + 1 ≤ _; omega)
    have hi1v' : i1.val = i.val + 1 := hi1v
    have hbody : circuit.keccak800.RC_loop0.body out i = .ok (.cont (out.set i rc, i1)) := by
      simp only [circuit.keccak800.RC_loop0.body, hlt', ↓reduceIte, hir, hrc, hupd, hi1, bind_ok]
    unfold circuit.keccak800.RC_loop0
    rw [loop_cont _ _ _ hbody]
    change ∃ out', circuit.keccak800.RC_loop0 (out.set i rc) i1 = .ok out' ∧ _
    refine ih (out.set i rc) i1 (by omega) (by omega) (fun r hr => ?_)
    simp only [Aeneas.Std.Array.set_val_eq]
    by_cases hri : r = i.val
    · subst hri
      rw [List.getElem_set_self (by rw [List.length_set]; omega), hrcv, hirv']
      rfl
    · rw [List.getElem_set_ne (by omega)]
      exact hinv r (by omega)

private lemma rc_spec :
    ∃ rc, circuit.keccak800.RC = .ok rc ∧
      ∀ (r : Fin 12),
        (rc.val[r.val]'(by have := rc.property; change rc.val.length = 12 at this; omega)).val =
          keccakRCWords r := by
  rw [circuit.keccak800.RC.eq_1]
  obtain ⟨rc, hrc, hv⟩ := rc_outer_loop_spec 12
    (Aeneas.Std.Array.repeat 12#usize 0#u32) 0#usize rfl (by decide)
    (fun _ hr => by change _ < 0 at hr; omega)
  exact ⟨rc, hrc, fun r => (hv r).trans (rcWordPure_eq_keccakRCWords r)⟩

/-! ### State conversions and `idx_spec` -/

/-- Interpret an 800-element list of wires as a `KState F` using `keccakIdx` order. -/
@[expose] def listToKState {T F : Type*} (val : T → F) (l : List T) (hl : l.length = 800) :
    KState F :=
  fun x y z => val (l[(keccakIdx x y z).val]'(by have := (keccakIdx x y z).isLt; omega))

/-- Interpret 800 consecutive witness bits starting at `bitOff` as a `KState F`. -/
@[expose] def witToKState {F : Type*} (w : ℕ → F) (bitOff : ℕ) : KState F :=
  fun x y z => w (bitOff + (keccakIdx x y z).val)

/-- `circuit.keccak800.idx x y z` computes `32 * (5 * y + x) + z` for valid 3D coordinates. -/
theorem idx_spec (x y z : Std.Usize) (hx : x.val < 5) (hy : y.val < 5) (hz : z.val < 32) :
    ∃ r, circuit.keccak800.idx x y z = .ok r ∧ r.val = 32 * (5 * y.val + x.val) + z.val := by
  unfold circuit.keccak800.idx
  have hmax := usize_max_ge
  obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 5#usize) (y := y) (by change 5 * y.val ≤ _; omega)
  have hiv' : i.val = 5 * y.val := hiv
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := x) (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := usize_mul_ok (x := 32#usize) (y := i1)
    (by change 32 * i1.val ≤ _; omega)
  have hi2v' : i2.val = 32 * i1.val := hi2v
  obtain ⟨r, hr, hrv⟩ := usize_add_ok (x := i2) (y := z) (by omega)
  refine ⟨r, ?_, by omega⟩
  simp only [circuit.keccak800.W.eq_1, hi, hi1, hi2, hr, bind_ok]

/-! ### Additional helpers for `Vec` prefixes, cloning, `Fin` indexing, and bit extraction -/

private lemma vec_deref_val {α : Type*} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

private lemma vec_with_capacity_val {α : Type*} (cap : Std.Usize) :
    (alloc.vec.Vec.with_capacity α cap).val = [] := by
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val]

private lemma vec_clone_ok {T : Type*} (ci : core.clone.Clone T) (v : alloc.vec.Vec T)
    (hclone : ∀ x : T, ci.clone x = .ok x) :
    alloc.vec.CloneVec.clone ci v = .ok v := by
  obtain ⟨s', hs', heq⟩ := spec_elim (Slice.clone_spec (fun x _ => hclone x) (s := v.slice))
  subst heq
  cases v with
  | mk sl => simp [alloc.vec.CloneVec.clone, hs']

private lemma slice_to_vec_ok {T : Type*} (ci : core.clone.Clone T) (s : Slice T)
    (hclone : ∀ x : T, ci.clone x = .ok x) :
    ∃ v, alloc.slice.Slice.to_vec ci s = .ok v ∧ v.val = s.val := by
  obtain ⟨s', hs', heq⟩ := spec_elim (Slice.clone_spec (fun x _ => hclone x) (s := s))
  subst heq
  exact ⟨⟨s⟩, by simp [alloc.slice.Slice.to_vec, hs'], rfl⟩

private lemma qsBit_clone_ok {Mac : Type} {D : Std.Usize} (ci : core.clone.Clone Mac)
    (hclone : ∀ m : Mac, ci.clone m = .ok m) (b : voleith.qs.QsBit Mac D) :
    (voleith.qs.QsBit.Insts.CoreCloneClone D ci).clone b = .ok b := by
  obtain ⟨a', ha', heq⟩ :=
    spec_elim (Aeneas.Std.Array.clone_spec (fun x _ => hclone x) (s := b.mac))
  subst heq
  cases b with
  | mk mac v =>
    simp [voleith.qs.QsBit.Insts.CoreCloneClone.clone, core.array.CloneArray.clone,
      voleith.block.Block.Insts.CoreCloneClone.clone, ha']

private def VecPrefix {T F : Type} (val : T → F) (g : ℕ → F) (n : ℕ)
    (v : alloc.vec.Vec T) : Prop :=
  v.val.length = n ∧ ∀ (i : ℕ) (hi : i < v.val.length), val v.val[i] = g i

private lemma vecPrefix_empty {T F : Type} (val : T → F) (g : ℕ → F) (cap : Std.Usize) :
    VecPrefix val g 0 (alloc.vec.Vec.with_capacity T cap) := by
  refine ⟨by rw [vec_with_capacity_val]; rfl, fun i hi => ?_⟩
  rw [vec_with_capacity_val] at hi; simp at hi

private lemma vecPrefix_push {T F : Type} {val : T → F} {g : ℕ → F} {n : ℕ}
    {v v' : alloc.vec.Vec T} {x : T}
    (hv : VecPrefix val g n v) (hv' : v'.val = v.val ++ [x]) (hx : val x = g n) :
    VecPrefix val g (n + 1) v' := by
  rcases hv with ⟨hlen, hget⟩
  refine ⟨by rw [hv', List.length_append, hlen]; rfl, fun i hi => ?_⟩
  simp only [hv']
  by_cases hil : i < v.val.length
  · rw [List.getElem_append_left hil]; exact hget i hil
  · have hieq : i = v.val.length := by
      rw [hv', List.length_append] at hi; simp only [List.length_singleton] at hi; omega
    subst hieq
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero, hx, hlen]

private def planeFlat {F : Type} (p : Fin 5 → Fin 32 → F) (k : ℕ) : F :=
  p ⟨(k / 32) % 5, by omega⟩ ⟨k % 32, by omega⟩

private lemma planeFlat_idx {F : Type} (p : Fin 5 → Fin 32 → F) (x : ℕ) (hx : x < 5)
    (z : ℕ) (hz : z < 32) :
    planeFlat p (32 * x + z) = p ⟨x, hx⟩ ⟨z, hz⟩ := by
  unfold planeFlat
  congr 1 <;> (apply Fin.ext; dsimp only; omega)

private def stateFlat {F : Type} (a : KState F) (k : ℕ) : F :=
  a ⟨(k / 32) % 5, by omega⟩ ⟨(k / 32) / 5 % 5, by omega⟩ ⟨k % 32, by omega⟩

private lemma stateFlat_idx {F : Type} (a : KState F) (x y z : ℕ)
    (hx : x < 5) (hy : y < 5) (hz : z < 32) :
    stateFlat a (32 * (5 * y + x) + z) = a ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ := by
  unfold stateFlat
  congr 1 <;> (apply Fin.ext; dsimp only; omega)

private lemma listToKState_eq_of_unidx {T F : Type} {val : T → F} {l : List T}
    (hl : l.length = 800) {a : KState F}
    (h : ∀ (j : ℕ) (hj : j < 800),
      let p := keccakUnidx ⟨j, hj⟩
      val (l[j]'(by omega)) = a p.x p.y p.z) :
    listToKState val l hl = a := by
  funext x y z
  have hj := h (keccakIdx x y z).val (keccakIdx x y z).isLt
  have hinv : keccakUnidx (keccakIdx x y z) = ⟨x, y, z⟩ := keccakIdxEquiv.left_inv ⟨x, y, z⟩
  dsimp only [listToKState] at hj ⊢
  rw [show (⟨(keccakIdx x y z).val, (keccakIdx x y z).isLt⟩ : Fin 800) = keccakIdx x y z from rfl,
    hinv] at hj
  exact hj

private lemma listToKState_unidx {T F : Type} (val : T → F) (l : List T) (hl : l.length = 800)
    (j : ℕ) (hj : j < 800) :
    let p := keccakUnidx ⟨j, hj⟩
    listToKState val l hl p.x p.y p.z = val (l[j]'(by omega)) := by
  dsimp only [listToKState]
  have hinv : keccakIdx (keccakUnidx ⟨j, hj⟩).x (keccakUnidx ⟨j, hj⟩).y
      (keccakUnidx ⟨j, hj⟩).z = ⟨j, hj⟩ := keccakIdxEquiv.right_inv ⟨j, hj⟩
  simp only [hinv]

private lemma listToKState_of_vecPrefix {T F : Type} {val : T → F} {a : KState F}
    {v : alloc.vec.Vec T} (hv : VecPrefix val (stateFlat a) 800 v) :
    listToKState val v.val hv.1 = a := by
  funext x y z
  exact (hv.2 (keccakIdx x y z).val (by have := hv.1; have := (keccakIdx x y z).isLt; omega)).trans
    (stateFlat_idx a x.val y.val z.val x.isLt y.isLt z.isLt)

private lemma listToKState_get {T F : Type} (val : T → F) {l : List T} (hl : l.length = 800)
    {x y z : ℕ} (hx : x < 5) (hy : y < 5) (hz : z < 32) :
    val (l[32 * (5 * y + x) + z]'(by omega)) =
      listToKState val l hl ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ := rfl

private lemma fin_mk_add {n : ℕ} [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    (⟨(a + b) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = ⟨a, ha⟩ + ⟨b, hb⟩ := by
  apply Fin.ext; simp [Fin.val_add]

private lemma fin_mk_add_nat {n : ℕ} [NeZero n] (a : ℕ) (ha : a < n) (s : ℕ) :
    (⟨(a + s) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = ⟨a, ha⟩ + (s : Fin n) := by
  apply Fin.ext; simp [Fin.val_add, Fin.val_natCast]

private lemma fin_mk_sub_nat {n : ℕ} [NeZero n] (a : ℕ) (ha : a < n) (s : ℕ) :
    (⟨(a + n - s % n) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = ⟨a, ha⟩ - (s : Fin n) := by
  apply Fin.ext
  simp only [Fin.val_sub, Fin.val_natCast]
  have hs : s % n < n := Nat.mod_lt s (NeZero.pos n)
  congr 1; omega

private lemma fin_mk_sub {n : ℕ} [NeZero n] (a b : ℕ) (ha : a < n) (hb : b < n) :
    (⟨(a + n - b) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = ⟨a, ha⟩ - ⟨b, hb⟩ := by
  apply Fin.ext
  simp only [Fin.val_sub]
  congr 1; omega

private lemma fin5_sub_one (x : ℕ) (hx : x < 5) :
    (⟨(x + 4) % 5, by omega⟩ : Fin 5) = ⟨x, hx⟩ - 1 := by
  apply Fin.ext; simp only [Fin.val_sub, Fin.val_one]; omega

private lemma fin5_add_3mul (x y : ℕ) (hx : x < 5) (hy : y < 5) :
    (⟨(x + 3 * y) % 5, by omega⟩ : Fin 5) = ⟨x, hx⟩ + 3 * ⟨y, hy⟩ := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_mul]
  omega

private lemma fin5_2mul_sub (sx sy : ℕ) (hx : sx < 5) (hy : sy < 5) :
    (⟨2 * (sx + 5 - sy) % 5, by omega⟩ : Fin 5) = 2 * (⟨sx, hx⟩ - ⟨sy, hy⟩) := by
  apply Fin.ext
  simp only [Fin.val_mul, Fin.val_sub]
  omega

private lemma u32_shr_and_one_iff (w : Std.U32) (z : Std.Usize) (s : Std.U32)
    (hs : s.val = w.val >>> z.val) :
    (s &&& 1#u32) = 1#u32 ↔ w.val.testBit z.val = true := by
  constructor
  · intro h
    have hv : (s &&& 1#u32).val = (1#u32).val := congrArg UScalar.val h
    rw [UScalar.val_and, hs, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow] at hv
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    exact hv
  · intro h
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, hs, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, h]

private lemma u8_shr_and_one_iff (w : Std.U8) (z : Std.Usize) (s : Std.U8)
    (hs : s.val = w.val >>> z.val) :
    (s &&& 1#u8) = 1#u8 ↔ w.val.testBit z.val = true := by
  constructor
  · intro h
    have hv : (s &&& 1#u8).val = (1#u8).val := congrArg UScalar.val h
    rw [UScalar.val_and, hs, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow] at hv
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    exact hv
  · intro h
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, hs, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow, h]

private lemma plane_off_ok {x z : Std.Usize} (hx : x.val < 5) (hz : z.val < 32) :
    ∃ i i1 : Std.Usize, 32#usize * x = Result.ok i ∧ i + z = Result.ok i1 ∧
      i1.val = 32 * x.val + z.val := by
  have hmax := usize_max_ge
  obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 32#usize) (y := x) (by change 32 * x.val ≤ _; omega)
  have hiv' : i.val = 32 * x.val := hiv
  obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := i) (y := z) (by omega)
  exact ⟨i, i1, hi, hi1, by omega⟩

private lemma rho_lookup_ok {rho : Aeneas.Std.Array (Aeneas.Std.Array Std.U32 5#usize) 5#usize}
    (hrho_val : ∀ (x y : Fin 5),
      ((rho.val[x.val]'(by
          have := rho.property; change rho.val.length = 5 at this; omega)).val[y.val]'(by
          have h := (rho.val[x.val]'(by
            have := rho.property; change rho.val.length = 5 at this; omega)).property
          change _ = 5 at h; omega)).val = (rhoOffset x y).val)
    {x y : Std.Usize} (hx : x.val < 5) (hy : y.val < 5) :
    ∃ (row : Aeneas.Std.Array Std.U32 5#usize) (v : Std.U32),
      Aeneas.Std.Array.index_usize rho x = .ok row ∧
      Aeneas.Std.Array.index_usize row y = .ok v ∧
      (UScalar.cast .Usize v).val = (rhoOffset ⟨x.val, hx⟩ ⟨y.val, hy⟩).val := by
  have hlen1 : rho.val.length = 5 := rho.property
  have h1 := array_index_ok rho x (by omega)
  have hlen2 : (rho.val[x.val]'(by omega)).val.length = 5 := (rho.val[x.val]'(by omega)).property
  have h2 := array_index_ok (rho.val[x.val]'(by omega)) y (by omega)
  refine ⟨_, _, h1, h2, ?_⟩
  rw [UScalar.cast_val_eq, hrho_val ⟨x.val, hx⟩ ⟨y.val, hy⟩, Nat.mod_eq_of_lt]
  have hlt : (rhoOffset ⟨x.val, hx⟩ ⟨y.val, hy⟩).val < 32 := (rhoOffset _ _).isLt
  have hbits : (2 : ℕ) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide) usize_numBits_ge
  omega

/-! ### Forward linear layer: `theta_rho_pi_spec` -/

private lemma trp_col_step {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (a : Slice T) (ha : a.val.length = 800)
    (x y z : Std.Usize) (hx : x.val < 5) (hy : y.val < 5) (hz : z.val < 32) (s : T) :
    ∃ (y' : Std.Usize) (s' : T), y'.val = y.val + 1 ∧
      circuit.keccak800.theta_rho_pi_loop0_loop0_loop0.body fnInst a add x z
        { start := y, «end» := 5#usize } s =
        .ok (.cont ({ start := y', «end» := 5#usize }, s')) ∧
      val s' = val s + listToKState val a.val ha ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ := by
  obtain ⟨y', hy', hnext⟩ := range_next_lt (s := y) (e := 5#usize) (by exact hy)
  obtain ⟨i, hi, hiv⟩ := idx_spec x y z hx hy hz
  have hget := slice_index_ok a i (by omega)
  obtain ⟨s', hs', hs'v⟩ := hadd s (a.val[i.val]'(by omega))
  refine ⟨y', s', hy', ?_, ?_⟩
  · simp [circuit.keccak800.theta_rho_pi_loop0_loop0_loop0.body, hnext, hi, hget, hs']
  · rw [hs'v]; congr 1; simp only [hiv]; rfl

private lemma trp_col_loop_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (a : Slice T) (ha : a.val.length = 800)
    (x z : Std.Usize) (hx : x.val < 5) (hz : z.val < 32) (s : T) :
    ∃ s', circuit.keccak800.theta_rho_pi_loop0_loop0_loop0 fnInst
        { start := 2#usize, «end» := 5#usize } a add x z s = .ok s' ∧
      let A := listToKState val a.val ha
      val s' = val s + A ⟨x.val, hx⟩ 2 ⟨z.val, hz⟩ + A ⟨x.val, hx⟩ 3 ⟨z.val, hz⟩ +
        A ⟨x.val, hx⟩ 4 ⟨z.val, hz⟩ := by
  unfold circuit.keccak800.theta_rho_pi_loop0_loop0_loop0
  obtain ⟨y3, s3, hy3, hb2, hv3⟩ :=
    trp_col_step fnInst add val hadd a ha x 2#usize z hx (by decide) hz s
  have hy3' : y3.val = 3 := hy3
  obtain ⟨y4, s4, hy4, hb3, hv4⟩ :=
    trp_col_step fnInst add val hadd a ha x y3 z hx (by omega) hz s3
  have hy4' : y4.val = 4 := by omega
  obtain ⟨y5, s5, hy5, hb4, hv5⟩ :=
    trp_col_step fnInst add val hadd a ha x y4 z hx (by omega) hz s4
  have hdone : circuit.keccak800.theta_rho_pi_loop0_loop0_loop0.body fnInst a add x z
      { start := y5, «end» := 5#usize } s5 = .ok (.done s5) := by
    have hn := range_next_ge (s := y5) (e := 5#usize) (by change 5 ≤ y5.val; omega)
    simp [circuit.keccak800.theta_rho_pi_loop0_loop0_loop0.body, hn]
  rw [loop_cont _ _ _ hb2, loop_cont _ _ _ hb3, loop_cont _ _ _ hb4, loop_done _ _ _ hdone]
  refine ⟨s5, rfl, ?_⟩
  rw [hv5, hv4, hv3]
  have h3 : (⟨y3.val, by omega⟩ : Fin 5) = 3 := Fin.ext hy3'
  have h4 : (⟨y4.val, by omega⟩ : Fin 5) = 4 := Fin.ext hy4'
  simp only [h3, h4]
  rfl

private lemma trp_loop0_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (a : Slice T) (ha : a.val.length = 800) (c0 : alloc.vec.Vec T)
    (hc0 : VecPrefix val (planeFlat (colParity (listToKState val a.val ha))) 0 c0) :
    ∃ c1, circuit.keccak800.theta_rho_pi_loop0 fnInst
        { start := 0#usize, «end» := 5#usize } a add c0 = .ok c1 ∧
      VecPrefix val (planeFlat (colParity (listToKState val a.val ha))) 160 c1 := by
  let g := planeFlat (colParity (listToKState val a.val ha))
  unfold circuit.keccak800.theta_rho_pi_loop0
  refine range_loop_ind _ 5#usize (fun k c => VecPrefix val g (32 * k) c)
    (fun x c hx _ => by
      have hn := range_next_ge (s := x) (e := 5#usize) (by omega)
      simp [circuit.keccak800.theta_rho_pi_loop0.body, hn])
    (fun x c hx hc => ?_) 5 0#usize c0 rfl (by decide) hc0
  have hx' : x.val < 5 := hx
  obtain ⟨x', hx'v, hnx⟩ := range_next_lt hx
  have hinner : ∃ c1, circuit.keccak800.theta_rho_pi_loop0_loop0 fnInst
      { start := 0#usize, «end» := 32#usize } a add c x = .ok c1 ∧
      VecPrefix val g (32 * x.val + 32) c1 := by
    unfold circuit.keccak800.theta_rho_pi_loop0_loop0
    refine range_loop_ind _ 32#usize (fun k cv => VecPrefix val g (32 * x.val + k) cv)
      (fun z cv hz _ => by
        have hn := range_next_ge (s := z) (e := 32#usize) (by omega)
        simp [circuit.keccak800.theta_rho_pi_loop0_loop0.body, hn])
      (fun z cv hz hcv => ?_) 32 0#usize c rfl (by decide) hc
    have hz' : z.val < 32 := hz
    obtain ⟨z', hz'v, hnz⟩ := range_next_lt hz
    obtain ⟨i0, hi0, hi0v⟩ := idx_spec x 0#usize z hx' (by decide) hz'
    obtain ⟨i1, hi1, hi1v⟩ := idx_spec x 1#usize z hx' (by decide) hz'
    have hi0v' : i0.val = 32 * (5 * 0 + x.val) + z.val := hi0v
    have hi1v' : i1.val = 32 * (5 * 1 + x.val) + z.val := hi1v
    have hg0 := slice_index_ok a i0 (by omega)
    have hg1 := slice_index_ok a i1 (by omega)
    obtain ⟨s, hs, hsv⟩ := hadd (a.val[i0.val]'(by omega)) (a.val[i1.val]'(by omega))
    obtain ⟨s1, hs1, hs1v⟩ := trp_col_loop_spec fnInst add val hadd a ha x z hx' hz' s
    have hmax := usize_max_ge
    obtain ⟨cv', hpush, hcv'⟩ := vec_push_ok cv s1 (by rw [hcv.1]; omega)
    refine ⟨z', cv', hz'v, ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_loop0_loop0.body, hnz, hi0, hg0, hi1, hg1,
        hs, hs1, hpush]
    · rw [hz'v, ← Nat.add_assoc]
      refine vecPrefix_push hcv hcv' ?_
      dsimp only [g]
      rw [planeFlat_idx _ x.val hx' z.val hz', colParity_apply, hs1v, hsv]
      simp only [hi0v, hi1v]
      rfl
  obtain ⟨c1, hc1, hc1p⟩ := hinner
  refine ⟨x', c1, hx'v, ?_, ?_⟩
  · simp [circuit.keccak800.theta_rho_pi_loop0.body, hnx, circuit.keccak800.W.eq_1, hc1]
  · rw [hx'v, Nat.mul_succ]; exact hc1p

private lemma trp_loop1_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (C : Fin 5 → Fin 32 → F) (c : alloc.vec.Vec T) (hc : VecPrefix val (planeFlat C) 160 c)
    (d0 : alloc.vec.Vec T)
    (hd0 : VecPrefix val (planeFlat (fun x z => C (x - 1) z + C (x + 1) (z - 1))) 0 d0) :
    ∃ d1, circuit.keccak800.theta_rho_pi_loop1 fnInst
        { start := 0#usize, «end» := 5#usize } add c d0 = .ok d1 ∧
      VecPrefix val (planeFlat (fun x z => C (x - 1) z + C (x + 1) (z - 1))) 160 d1 := by
  let g := planeFlat (fun x z => C (x - 1) z + C (x + 1) (z - 1))
  unfold circuit.keccak800.theta_rho_pi_loop1
  refine range_loop_ind _ 5#usize (fun k d => VecPrefix val g (32 * k) d)
    (fun x d hx _ => by
      have hn := range_next_ge (s := x) (e := 5#usize) (by omega)
      simp [circuit.keccak800.theta_rho_pi_loop1.body, hn])
    (fun x d hx hd => ?_) 5 0#usize d0 rfl (by decide) hd0
  have hx' : x.val < 5 := hx
  obtain ⟨x', hx'v, hnx⟩ := range_next_lt hx
  have hinner : ∃ d1, circuit.keccak800.theta_rho_pi_loop1_loop0 fnInst
      { start := 0#usize, «end» := 32#usize } add c d x = .ok d1 ∧
      VecPrefix val g (32 * x.val + 32) d1 := by
    unfold circuit.keccak800.theta_rho_pi_loop1_loop0
    refine range_loop_ind _ 32#usize (fun k dv => VecPrefix val g (32 * x.val + k) dv)
      (fun z dv hz _ => by
        have hn := range_next_ge (s := z) (e := 32#usize) (by omega)
        simp [circuit.keccak800.theta_rho_pi_loop1_loop0.body, hn])
      (fun z dv hz hdv => ?_) 32 0#usize d rfl (by decide) hd
    have hz' : z.val < 32 := hz
    have hmax := usize_max_ge
    obtain ⟨z', hz'v, hnz⟩ := range_next_lt hz
    obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := x) (y := 4#usize) (by change x.val + 4 ≤ _; omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_rem_ok i (y := 5#usize) (by decide)
    have hi1_eq : i1.val = (x.val + 4) % 5 := by rw [hi1v, hiv]; rfl
    obtain ⟨i2, i3, hi2, hi3, hi3v⟩ := plane_off_ok (x := i1) (z := z) (by omega) hz'
    have ht := vec_index_ok c i3 (by rw [hc.1]; omega)
    obtain ⟨i4, hi4, hi4v⟩ := usize_add_ok (x := x) (y := 1#usize) (by change x.val + 1 ≤ _; omega)
    obtain ⟨i5, hi5, hi5v⟩ := usize_rem_ok i4 (y := 5#usize) (by decide)
    have hi5_eq : i5.val = (x.val + 1) % 5 := by rw [hi5v, hi4v]; rfl
    obtain ⟨i7, hi7, hi7v⟩ := usize_add_ok (x := z) (y := 32#usize)
      (by change z.val + 32 ≤ _; omega)
    have hi7_eq : i7.val = z.val + 32 := hi7v
    obtain ⟨i8, hi8, hi8v⟩ := usize_sub_ok (x := i7) (y := 1#usize)
      (by change 1 ≤ i7.val; omega)
    obtain ⟨i9, hi9, hi9v⟩ := usize_rem_ok i8 (y := 32#usize) (by decide)
    have hi9_eq : i9.val = (z.val + 32 - 1) % 32 := by rw [hi9v, hi8v, hi7_eq]; rfl
    obtain ⟨i6, i10, hi6, hi10, hi10v⟩ := plane_off_ok (x := i5) (z := i9) (by omega) (by omega)
    have ht1 := vec_index_ok c i10 (by rw [hc.1]; omega)
    obtain ⟨t2, ht2, ht2v⟩ := hadd (c.val[i3.val]'(by rw [hc.1]; omega))
      (c.val[i10.val]'(by rw [hc.1]; omega))
    obtain ⟨dv', hpush, hdv'⟩ := vec_push_ok dv t2 (by rw [hdv.1]; omega)
    refine ⟨z', dv', hz'v, ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_loop1_loop0.body, circuit.keccak800.W.eq_1,
        hnz, hi, hi1, hi2, hi3, ht, hi4, hi5, hi6, hi7, hi8, hi9, hi10, ht1, ht2, hpush]
    · rw [hz'v, ← Nat.add_assoc]
      refine vecPrefix_push hdv hdv' ?_
      dsimp only [g]
      rw [planeFlat_idx _ x.val hx' z.val hz', ht2v, hc.2 i3.val (by rw [hc.1]; omega),
        hc.2 i10.val (by rw [hc.1]; omega), hi3v, hi10v, hi1_eq, hi5_eq, hi9_eq,
        planeFlat_idx C _ (by omega) z.val hz',
        planeFlat_idx C _ (by omega) _ (by omega),
        fin5_sub_one x.val hx', fin_mk_add x.val 1 hx' (by decide),
        fin_mk_sub z.val 1 hz' (by decide)]
      rfl
  obtain ⟨d1, hd1, hd1p⟩ := hinner
  refine ⟨x', d1, hx'v, ?_, ?_⟩
  · simp [circuit.keccak800.theta_rho_pi_loop1.body, hnx, circuit.keccak800.W.eq_1, hd1]
  · rw [hx'v, Nat.mul_succ]; exact hd1p

/-- `circuit.keccak800.theta_rho_pi` computes `Keccak800Mitm.thetaRhoPi` for any wire type `T`
and addition closure implementing `+` in a commutative ring `F` under `val : T → F`. -/
theorem theta_rho_pi_spec {T T1 F : Type} [CommRing F]
    (copyInst : core.marker.Copy T) (fnInst : core.ops.function.Fn T1 (T × T) T)
    (a : Slice T) (add : T1) (val : T → F) (ha : a.val.length = 800)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v) :
    ∃ out, circuit.keccak800.theta_rho_pi copyInst fnInst a add = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState val out.val hlen = thetaRhoPi (listToKState val a.val ha) := by
  let A := listToKState val a.val ha
  have hmax := usize_max_ge
  obtain ⟨cap, hcap, _⟩ := usize_mul_ok (x := 5#usize) (y := 32#usize)
    (by change 5 * 32 ≤ _; omega)
  obtain ⟨c1, hc1, hc1p⟩ := trp_loop0_spec fnInst add val hadd a ha
    (alloc.vec.Vec.with_capacity T cap) (vecPrefix_empty _ _ _)
  obtain ⟨d1, hd1, hd1p⟩ := trp_loop1_spec fnInst add val hadd (colParity A) c1 hc1p
    (alloc.vec.Vec.with_capacity T cap) (vecPrefix_empty _ _ _)
  obtain ⟨rho, hrho, hrho_val⟩ := rho_spec
  obtain ⟨out, hout, hlen, hP⟩ := range_map_collect_spec
    (circuit.keccak800.theta_rho_pi.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      copyInst fnInst)
    (add, a, d1) 800#usize
    (fun j t => ∀ hj : j < 800,
      let p := keccakUnidx ⟨j, hj⟩
      val t = thetaRhoPi A p.x p.y p.z)
    (fun k hk => by
      have hk' : k.val < 800 := hk
      obtain ⟨lane, hlane, hlanev⟩ := usize_div_ok k (y := 32#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := usize_rem_ok k (y := 32#usize) (by decide)
      obtain ⟨x, hx, hxv⟩ := usize_rem_ok lane (y := 5#usize) (by decide)
      obtain ⟨y, hy, hyv⟩ := usize_div_ok lane (y := 5#usize) (by decide)
      have hlane_eq : lane.val = k.val / 32 := hlanev
      have hz_eq : z.val = k.val % 32 := hzv
      have hx_eq : x.val = (k.val / 32) % 5 := by rw [hxv, hlane_eq]; rfl
      have hy_eq : y.val = (k.val / 32) / 5 := by rw [hyv, hlane_eq]; rfl
      obtain ⟨i, hi, hiv⟩ := usize_mul_ok (x := 3#usize) (y := y)
        (by change 3 * y.val ≤ _; omega)
      have hi_eq : i.val = 3 * y.val := hiv
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := x) (y := i) (by omega)
      obtain ⟨sx, hsx, hsxv⟩ := usize_rem_ok i1 (y := 5#usize) (by decide)
      have hsx_eq : sx.val = (x.val + 3 * y.val) % 5 := by rw [hsxv, hi1v, hi_eq]; rfl
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := z) (y := 32#usize)
        (by change z.val + 32 ≤ _; omega)
      have hi2_eq : i2.val = z.val + 32 := hi2v
      obtain ⟨row, rv, hrow, hrv, hcast⟩ := rho_lookup_ok hrho_val
        (x := sx) (y := x) (by omega) (by omega)
      have hrv_lt : (UScalar.cast .Usize rv).val < 32 := by
        rw [hcast]; exact (rhoOffset _ _).isLt
      obtain ⟨i5, hi5, hi5v⟩ := usize_sub_ok (x := i2) (y := UScalar.cast .Usize rv) (by omega)
      obtain ⟨sz, hsz, hszv⟩ := usize_rem_ok i5 (y := 32#usize) (by decide)
      have hsz_eq : sz.val =
          (z.val + 32 - (rhoOffset ⟨sx.val, by omega⟩ ⟨x.val, by omega⟩).val) % 32 := by
        rw [hszv, hi5v, hi2_eq, hcast]; rfl
      obtain ⟨i6, hi6, hi6v⟩ := idx_spec sx x sz (by omega) (by omega) (by omega)
      have ht1 := slice_index_ok a i6 (by omega)
      obtain ⟨i7, i8, hi7, hi8, hi8v⟩ := plane_off_ok (x := sx) (z := sz) (by omega) (by omega)
      have ht2 := vec_index_ok d1 i8 (by rw [hd1p.1]; omega)
      obtain ⟨t3, ht3, ht3v⟩ := hadd (a.val[i6.val]'(by omega))
        (d1.val[i8.val]'(by rw [hd1p.1]; omega))
      refine ⟨t3, ?_, fun _ => ?_⟩
      · simp [circuit.keccak800.theta_rho_pi.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT.call_mut,
          circuit.keccak800.W.eq_1, hlane, hz, hx, hy, hi, hi1, hsx, hi2, hrho, hrow, hrv,
          lift, hi5, hsz, hi6, ht1, hi7, hi8, ht2, ht3]
      · dsimp only [keccakUnidx]
        rw [thetaRhoPi_apply, ht3v, hd1p.2 i8.val (by rw [hd1p.1]; omega), hi8v,
          planeFlat_idx _ sx.val (by omega) sz.val (by omega)]
        have hsx_fin : (⟨sx.val, by omega⟩ : Fin 5) =
            ⟨k.val / 32 % 5, by omega⟩ + 3 * ⟨k.val / 32 / 5, by omega⟩ := by
          simp only [hsx_eq, hx_eq, hy_eq]; exact fin5_add_3mul _ _ (by omega) (by omega)
        have hx_fin : (⟨x.val, by omega⟩ : Fin 5) = ⟨k.val / 32 % 5, by omega⟩ := Fin.ext hx_eq
        have hsz_fin : (⟨sz.val, by omega⟩ : Fin 32) =
            ⟨k.val % 32, by omega⟩ -
              rhoOffset (⟨k.val / 32 % 5, by omega⟩ + 3 * ⟨k.val / 32 / 5, by omega⟩)
                ⟨k.val / 32 % 5, by omega⟩ := by
          have := fin_mk_sub z.val (rhoOffset ⟨sx.val, by omega⟩ ⟨x.val, by omega⟩).val
            (by omega) (rhoOffset _ _).isLt
          simp only [hsz_eq]
          rw [this, show (⟨z.val, by omega⟩ : Fin 32) = ⟨k.val % 32, by omega⟩ from Fin.ext hz_eq,
            hsx_fin, hx_fin]
        have ha_eq : val (a.val[i6.val]'(by omega)) =
            A ⟨sx.val, by omega⟩ ⟨x.val, by omega⟩ ⟨sz.val, by omega⟩ := by
          simp only [hi6v]; rfl
        rw [ha_eq, hsx_fin, hx_fin, hsz_fin])
  have hlen' : out.val.length = 800 := hlen
  refine ⟨out, ?_, hlen', listToKState_eq_of_unidx hlen' (fun j hj => hP j (by omega) hj)⟩
  unfold circuit.keccak800.theta_rho_pi
  simp only [circuit.keccak800.W.eq_1, circuit.keccak800.STATE_BITS.eq_1,
    hcap, hc1, hd1, bind_ok]
  exact hout

/-! ### Inverse linear layer: `theta_rho_pi_inverse_spec` -/

private lemma trpi_loop0_eq_trp_loop0 {T T1 : Type}
    (fnInst : core.ops.function.Fn T1 (T × T) T) (iter : core.ops.range.Range Std.Usize)
    (add : T1) (a c : alloc.vec.Vec T) :
    circuit.keccak800.theta_rho_pi_inverse_loop0 fnInst iter add a c =
      circuit.keccak800.theta_rho_pi_loop0 fnInst iter a.slice add c := rfl

private lemma trpi_loop1_inner_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (P : Fin 5 → Fin 32 → F) (p : alloc.vec.Vec T) (hp : VecPrefix val (planeFlat P) 160 p)
    (s : Std.Usize) (hs : s.val < 32) (cap : Std.Usize) :
    ∃ next1, circuit.keccak800.theta_rho_pi_inverse_loop1_loop0 fnInst
        { start := 0#usize, «end» := 5#usize } add p s (alloc.vec.Vec.with_capacity T cap) =
        .ok next1 ∧
      VecPrefix val (planeFlat (thetaStep s.val P)) 160 next1 := by
  let g := planeFlat (thetaStep s.val P)
  unfold circuit.keccak800.theta_rho_pi_inverse_loop1_loop0
  refine range_loop_ind _ 5#usize (fun k nv => VecPrefix val g (32 * k) nv)
    (fun x nv hx _ => by
      have hn := range_next_ge (s := x) (e := 5#usize) (by omega)
      simp [circuit.keccak800.theta_rho_pi_inverse_loop1_loop0.body, hn])
    (fun x nv hx hnv => ?_) 5 0#usize _ rfl (by decide) (vecPrefix_empty _ _ _)
  have hx' : x.val < 5 := hx
  obtain ⟨x', hx'v, hnx⟩ := range_next_lt hx
  have hinner : ∃ nv1, circuit.keccak800.theta_rho_pi_inverse_loop1_loop0_loop0 fnInst
      { start := 0#usize, «end» := 32#usize } add p s nv x = .ok nv1 ∧
      VecPrefix val g (32 * x.val + 32) nv1 := by
    unfold circuit.keccak800.theta_rho_pi_inverse_loop1_loop0_loop0
    refine range_loop_ind _ 32#usize (fun k w => VecPrefix val g (32 * x.val + k) w)
      (fun z w hz _ => by
        have hn := range_next_ge (s := z) (e := 32#usize) (by omega)
        simp [circuit.keccak800.theta_rho_pi_inverse_loop1_loop0_loop0.body, hn])
      (fun z w hz hw => ?_) 32 0#usize nv rfl (by decide) hnv
    have hz' : z.val < 32 := hz
    have hmax := usize_max_ge
    obtain ⟨z', hz'v, hnz⟩ := range_next_lt hz
    obtain ⟨i, i1, hi, hi1, hi1v⟩ := plane_off_ok hx' hz'
    have ht := vec_index_ok p i1 (by rw [hp.1]; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := x) (y := 5#usize) (by change x.val + 5 ≤ _; omega)
    have hi2_eq : i2.val = x.val + 5 := hi2v
    obtain ⟨i3, hi3, hi3v⟩ := usize_rem_ok s (y := 5#usize) (by decide)
    have hi3_eq : i3.val = s.val % 5 := hi3v
    obtain ⟨i4, hi4, hi4v⟩ := usize_sub_ok (x := i2) (y := i3) (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := usize_rem_ok i4 (y := 5#usize) (by decide)
    have hi5_eq : i5.val = (x.val + 5 - s.val % 5) % 5 := by rw [hi5v, hi4v, hi2_eq, hi3_eq]; rfl
    obtain ⟨i6, i7, hi6, hi7, hi7v⟩ := plane_off_ok (x := i5) (z := z) (by omega) hz'
    have ht1 := vec_index_ok p i7 (by rw [hp.1]; omega)
    obtain ⟨t2, ht2, ht2v⟩ := hadd (p.val[i1.val]'(by rw [hp.1]; omega))
      (p.val[i7.val]'(by rw [hp.1]; omega))
    obtain ⟨i8, hi8, hi8v⟩ := usize_add_ok (x := x) (y := s) (by omega)
    obtain ⟨i9, hi9, hi9v⟩ := usize_rem_ok i8 (y := 5#usize) (by decide)
    have hi9_eq : i9.val = (x.val + s.val) % 5 := by rw [hi9v, hi8v]; rfl
    obtain ⟨i11, hi11, hi11v⟩ := usize_add_ok (x := z) (y := 32#usize)
      (by change z.val + 32 ≤ _; omega)
    have hi11_eq : i11.val = z.val + 32 := hi11v
    obtain ⟨i12, hi12, hi12v⟩ := usize_sub_ok (x := i11) (y := s) (by omega)
    obtain ⟨i13, hi13, hi13v⟩ := usize_rem_ok i12 (y := 32#usize) (by decide)
    have hi13_eq : i13.val = (z.val + 32 - s.val % 32) % 32 := by
      rw [hi13v, hi12v, hi11_eq, Nat.mod_eq_of_lt hs]; rfl
    obtain ⟨i10, i14, hi10, hi14, hi14v⟩ := plane_off_ok (x := i9) (z := i13) (by omega) (by omega)
    have ht3 := vec_index_ok p i14 (by rw [hp.1]; omega)
    obtain ⟨t4, ht4, ht4v⟩ := hadd t2 (p.val[i14.val]'(by rw [hp.1]; omega))
    obtain ⟨w', hpush, hw'⟩ := vec_push_ok w t4 (by rw [hw.1]; omega)
    refine ⟨z', w', hz'v, ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_inverse_loop1_loop0_loop0.body,
        circuit.keccak800.W.eq_1, hnz, hi, hi1, ht, hi2, hi3, hi4, hi5, hi6, hi7, ht1,
        ht2, hi8, hi9, hi10, hi11, hi12, hi13, hi14, ht3, ht4, hpush]
    · rw [hz'v, ← Nat.add_assoc]
      refine vecPrefix_push hw hw' ?_
      dsimp only [g]
      rw [planeFlat_idx _ x.val hx' z.val hz', thetaStep_apply, ht4v, ht2v,
        hp.2 i1.val (by rw [hp.1]; omega), hp.2 i7.val (by rw [hp.1]; omega),
        hp.2 i14.val (by rw [hp.1]; omega), hi1v, hi7v, hi14v, hi5_eq, hi9_eq, hi13_eq,
        planeFlat_idx P x.val hx' z.val hz',
        planeFlat_idx P _ (by omega) z.val hz',
        planeFlat_idx P _ (by omega) _ (by omega),
        fin_mk_sub_nat x.val hx' s.val, fin_mk_add_nat x.val hx' s.val,
        fin_mk_sub_nat z.val hz' s.val]
  obtain ⟨nv1, hnv1, hnv1p⟩ := hinner
  refine ⟨x', nv1, hx'v, ?_, ?_⟩
  · simp [circuit.keccak800.theta_rho_pi_inverse_loop1_loop0.body, hnx,
      circuit.keccak800.W.eq_1, hnv1]
  · rw [hx'v, Nat.mul_succ]; exact hnv1p

private lemma trpi_loop1_step {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (cap : Std.Usize) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (P : Fin 5 → Fin 32 → F) (p : alloc.vec.Vec T) (hp : VecPrefix val (planeFlat P) 160 p)
    (s : Std.Usize) (hs : s.val < 32) :
    ∃ (p' : alloc.vec.Vec T) (s' : Std.Usize), s'.val = s.val * 2 ∧
      circuit.keccak800.theta_rho_pi_inverse_loop1.body fnInst cap add p s =
        .ok (.cont (p', s')) ∧
      VecPrefix val (planeFlat (thetaStep s.val P)) 160 p' := by
  have hlt : s < 32#usize := hs
  have hmax := usize_max_ge
  obtain ⟨p', hp', hp'v⟩ := trpi_loop1_inner_spec fnInst add val hadd P p hp s hs cap
  obtain ⟨s', hs', hs'v⟩ := usize_mul_ok (x := s) (y := 2#usize) (by change s.val * 2 ≤ _; omega)
  refine ⟨p', s', hs'v, ?_, hp'v⟩
  simp [circuit.keccak800.theta_rho_pi_inverse_loop1.body, circuit.keccak800.W.eq_1,
    hlt, hp', hs']

private lemma trpi_loop1_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (cap : Std.Usize) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (C : Fin 5 → Fin 32 → F) (p0 : alloc.vec.Vec T) (hp0 : VecPrefix val (planeFlat C) 160 p0) :
    ∃ p', circuit.keccak800.theta_rho_pi_inverse_loop1 fnInst cap add p0 1#usize = .ok p' ∧
      VecPrefix val (planeFlat (thetaPow31 C)) 160 p' := by
  unfold circuit.keccak800.theta_rho_pi_inverse_loop1
  obtain ⟨p1, s2, hs2, hb1, hp1⟩ :=
    trpi_loop1_step fnInst cap add val hadd C p0 hp0 1#usize (by decide)
  have hs2' : s2.val = 2 := hs2
  obtain ⟨p2, s4, hs4, hb2, hp2⟩ :=
    trpi_loop1_step fnInst cap add val hadd _ p1 hp1 s2 (by omega)
  have hs4' : s4.val = 4 := by omega
  obtain ⟨p3, s8, hs8, hb3, hp3⟩ :=
    trpi_loop1_step fnInst cap add val hadd _ p2 hp2 s4 (by omega)
  have hs8' : s8.val = 8 := by omega
  obtain ⟨p4, s16, hs16, hb4, hp4⟩ :=
    trpi_loop1_step fnInst cap add val hadd _ p3 hp3 s8 (by omega)
  have hs16' : s16.val = 16 := by omega
  obtain ⟨p5, s32, hs32, hb5, hp5⟩ :=
    trpi_loop1_step fnInst cap add val hadd _ p4 hp4 s16 (by omega)
  have hdone : circuit.keccak800.theta_rho_pi_inverse_loop1.body fnInst cap add p5 s32 =
      .ok (.done p5) := by
    have hge : ¬ s32 < 32#usize := by change ¬ s32.val < 32; omega
    simp [circuit.keccak800.theta_rho_pi_inverse_loop1.body, circuit.keccak800.W.eq_1, hge]
  rw [loop_cont _ _ _ hb1, loop_cont _ _ _ hb2, loop_cont _ _ _ hb3,
    loop_cont _ _ _ hb4, loop_cont _ _ _ hb5, loop_done _ _ _ hdone]
  refine ⟨p5, rfl, ?_⟩
  rw [show (1#usize).val = 1 from rfl, hs2', hs4', hs8', hs16'] at hp5
  rw [thetaPow31_def]; exact hp5

private lemma trpi_q_step {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (P : Fin 5 → Fin 32 → F) (p : alloc.vec.Vec T) (hp : VecPrefix val (planeFlat P) 160 p)
    (x z i : Std.Usize) (hx : x.val < 5) (hz : z.val < 32) (hi : i.val < 5) (acc : T) :
    ∃ (i' : Std.Usize) (acc' : T), i'.val = i.val + 1 ∧
      circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0.body fnInst add p x z
        { start := i, «end» := 5#usize } acc =
        .ok (.cont ({ start := i', «end» := 5#usize }, acc')) ∧
      val acc' = (if (19 : ℕ).testBit i.val then
        val acc + P (⟨x.val, hx⟩ + (i.val : Fin 5)) ⟨z.val, hz⟩ else val acc) := by
  obtain ⟨i', hi', hnext⟩ := range_next_lt (s := i) (e := 5#usize) hi
  obtain ⟨sh, hsh, hshv, _⟩ :=
    spec_elim (UScalar.ShiftRight_spec 19#u8 i (by change i.val < 8; omega))
  have hiff := u8_shr_and_one_iff 19#u8 i sh hshv
  change (sh &&& 1#u8) = 1#u8 ↔ (19 : ℕ).testBit i.val = true at hiff
  by_cases hbit : (19 : ℕ).testBit i.val = true
  · have heq : (sh &&& 1#u8) = 1#u8 := hiff.mpr hbit
    have hmax := usize_max_ge
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := x) (y := i) (by omega)
    obtain ⟨i4, hi4, hi4v⟩ := usize_rem_ok i3 (y := 5#usize) (by decide)
    have hi4_eq : i4.val = (x.val + i.val) % 5 := by rw [hi4v, hi3v]; rfl
    obtain ⟨i5, i6, hi5, hi6, hi6v⟩ := plane_off_ok (x := i4) (z := z) (by omega) hz
    have ht := vec_index_ok p i6 (by rw [hp.1]; omega)
    obtain ⟨acc1, hacc1, hacc1v⟩ := hadd acc (p.val[i6.val]'(by rw [hp.1]; omega))
    refine ⟨i', acc1, hi', ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0.body,
        circuit.keccak800.THETA_INV_Q.eq_1, circuit.keccak800.W.eq_1,
        hnext, hsh, lift, heq, hi3, hi4, hi5, hi6, ht, hacc1]
    · rw [ite_eq_left hbit, hacc1v, hp.2 i6.val (by rw [hp.1]; omega), hi6v, hi4_eq,
        planeFlat_idx P _ (by omega) z.val hz, fin_mk_add_nat x.val hx i.val]
  · have hne : ¬ (sh &&& 1#u8) = 1#u8 := fun h => hbit (hiff.mp h)
    refine ⟨i', acc, hi', ?_, by rw [ite_eq_right hbit]⟩
    simp [circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0.body,
      circuit.keccak800.THETA_INV_Q.eq_1, hnext, hsh, lift, hne]

private lemma trpi_q_loop_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (P : Fin 5 → Fin 32 → F) (p : alloc.vec.Vec T) (hp : VecPrefix val (planeFlat P) 160 p)
    (x z : Std.Usize) (hx : x.val < 5) (hz : z.val < 32) (acc : T) :
    ∃ acc', circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0 fnInst
        { start := 0#usize, «end» := 5#usize } add p x z acc = .ok acc' ∧
      val acc' = val acc + (P ⟨x.val, hx⟩ ⟨z.val, hz⟩ +
        P (⟨x.val, hx⟩ + 1) ⟨z.val, hz⟩ + P (⟨x.val, hx⟩ + 4) ⟨z.val, hz⟩) := by
  unfold circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0
  obtain ⟨i1, a1, hi1, hb0, hv0⟩ :=
    trpi_q_step fnInst add val hadd P p hp x z 0#usize hx hz (by decide) acc
  have hi1' : i1.val = 1 := hi1
  obtain ⟨i2, a2, hi2, hb1, hv1⟩ :=
    trpi_q_step fnInst add val hadd P p hp x z i1 hx hz (by omega) a1
  have hi2' : i2.val = 2 := by omega
  obtain ⟨i3, a3, hi3, hb2, hv2⟩ :=
    trpi_q_step fnInst add val hadd P p hp x z i2 hx hz (by omega) a2
  have hi3' : i3.val = 3 := by omega
  obtain ⟨i4, a4, hi4, hb3, hv3⟩ :=
    trpi_q_step fnInst add val hadd P p hp x z i3 hx hz (by omega) a3
  have hi4' : i4.val = 4 := by omega
  obtain ⟨i5, a5, hi5, hb4, hv4⟩ :=
    trpi_q_step fnInst add val hadd P p hp x z i4 hx hz (by omega) a4
  have hdone : circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0.body fnInst add p x z
      { start := i5, «end» := 5#usize } a5 = .ok (.done a5) := by
    have hn := range_next_ge (s := i5) (e := 5#usize) (by change 5 ≤ i5.val; omega)
    simp [circuit.keccak800.theta_rho_pi_inverse_loop2_loop0_loop0.body, hn]
  rw [loop_cont _ _ _ hb0, loop_cont _ _ _ hb1, loop_cont _ _ _ hb2,
    loop_cont _ _ _ hb3, loop_cont _ _ _ hb4, loop_done _ _ _ hdone]
  refine ⟨a5, rfl, ?_⟩
  rw [show (0#usize).val = 0 from rfl] at hv0
  rw [hi1'] at hv1; rw [hi2'] at hv2; rw [hi3'] at hv3; rw [hi4'] at hv4
  have tb0 : (19 : ℕ).testBit 0 = true := by decide
  have tb1 : (19 : ℕ).testBit 1 = true := by decide
  have tb2 : (19 : ℕ).testBit 2 = false := by decide
  have tb3 : (19 : ℕ).testBit 3 = false := by decide
  have tb4 : (19 : ℕ).testBit 4 = true := by decide
  simp only [tb0, tb1, tb2, tb3, tb4, ↓reduceIte, Bool.false_eq_true,
    Nat.cast_zero, add_zero, Nat.cast_one] at hv0 hv1 hv2 hv3 hv4
  rw [hv4, hv3, hv2, hv1, hv0]
  have h4 : ((4 : ℕ) : Fin 5) = 4 := rfl
  rw [h4]
  simp only [add_assoc]

private lemma trpi_loop2_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (C P : Fin 5 → Fin 32 → F) (c p : alloc.vec.Vec T)
    (hc : VecPrefix val (planeFlat C) 160 c) (hp : VecPrefix val (planeFlat P) 160 p)
    (cap : Std.Usize) :
    ∃ d1, circuit.keccak800.theta_rho_pi_inverse_loop2 fnInst
        { start := 0#usize, «end» := 5#usize } add c p (alloc.vec.Vec.with_capacity T cap) =
        .ok d1 ∧
      VecPrefix val (planeFlat (fun x z => C x z + (P x z + P (x + 1) z + P (x + 4) z)))
        160 d1 := by
  let g := planeFlat (fun x z => C x z + (P x z + P (x + 1) z + P (x + 4) z))
  unfold circuit.keccak800.theta_rho_pi_inverse_loop2
  refine range_loop_ind _ 5#usize (fun k d => VecPrefix val g (32 * k) d)
    (fun x d hx _ => by
      have hn := range_next_ge (s := x) (e := 5#usize) (by omega)
      simp [circuit.keccak800.theta_rho_pi_inverse_loop2.body, hn])
    (fun x d hx hd => ?_) 5 0#usize _ rfl (by decide) (vecPrefix_empty _ _ _)
  have hx' : x.val < 5 := hx
  obtain ⟨x', hx'v, hnx⟩ := range_next_lt hx
  have hinner : ∃ d1, circuit.keccak800.theta_rho_pi_inverse_loop2_loop0 fnInst
      { start := 0#usize, «end» := 32#usize } add c p d x = .ok d1 ∧
      VecPrefix val g (32 * x.val + 32) d1 := by
    unfold circuit.keccak800.theta_rho_pi_inverse_loop2_loop0
    refine range_loop_ind _ 32#usize (fun k dv => VecPrefix val g (32 * x.val + k) dv)
      (fun z dv hz _ => by
        have hn := range_next_ge (s := z) (e := 32#usize) (by omega)
        simp [circuit.keccak800.theta_rho_pi_inverse_loop2_loop0.body, hn])
      (fun z dv hz hdv => ?_) 32 0#usize d rfl (by decide) hd
    have hz' : z.val < 32 := hz
    have hmax := usize_max_ge
    obtain ⟨z', hz'v, hnz⟩ := range_next_lt hz
    obtain ⟨i, i1, hi, hi1, hi1v⟩ := plane_off_ok hx' hz'
    have hacc := vec_index_ok c i1 (by rw [hc.1]; omega)
    obtain ⟨acc1, hacc1, hacc1v⟩ :=
      trpi_q_loop_spec fnInst add val hadd P p hp x z hx' hz' (c.val[i1.val]'(by rw [hc.1]; omega))
    obtain ⟨dv', hpush, hdv'⟩ := vec_push_ok dv acc1 (by rw [hdv.1]; omega)
    refine ⟨z', dv', hz'v, ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_inverse_loop2_loop0.body,
        circuit.keccak800.W.eq_1, hnz, hi, hi1, hacc, hacc1, hpush]
    · rw [hz'v, ← Nat.add_assoc]
      refine vecPrefix_push hdv hdv' ?_
      dsimp only [g]
      rw [planeFlat_idx _ x.val hx' z.val hz', hacc1v, hc.2 i1.val (by rw [hc.1]; omega),
        hi1v, planeFlat_idx C x.val hx' z.val hz']
  obtain ⟨d1, hd1, hd1p⟩ := hinner
  refine ⟨x', d1, hx'v, ?_, ?_⟩
  · simp [circuit.keccak800.theta_rho_pi_inverse_loop2.body, hnx,
      circuit.keccak800.W.eq_1, hd1]
  · rw [hx'v, Nat.mul_succ]; exact hd1p

private lemma trpi_loop3_spec {T T1 F : Type} [CommRing F]
    (fnInst : core.ops.function.Fn T1 (T × T) T) (add : T1) (val : T → F)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v)
    (A : KState F) (D : Fin 5 → Fin 32 → F) (a d : alloc.vec.Vec T)
    (ha_len : a.val.length = 800) (ha_eq : listToKState val a.val ha_len = A)
    (hd : VecPrefix val (planeFlat D) 160 d) :
    ∃ out, circuit.keccak800.theta_rho_pi_inverse_loop3 fnInst
        { start := 0#usize, «end» := alloc.vec.Vec.len a } add a d = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState val out.val hlen = fun x y z => A x y z + D x z := by
  have hstop : (alloc.vec.Vec.len a).val = 800 := ha_len
  let inv : ℕ → alloc.vec.Vec T → Prop := fun k av =>
    ∃ hl : av.val.length = 800, ∀ (j : ℕ) (hj : j < 800),
      let q := keccakUnidx ⟨j, hj⟩
      val (av.val[j]'(by omega)) = if j < k then A q.x q.y q.z + D q.x q.z else A q.x q.y q.z
  have hres : ∃ out, circuit.keccak800.theta_rho_pi_inverse_loop3 fnInst
      { start := 0#usize, «end» := alloc.vec.Vec.len a } add a d = .ok out ∧
      inv (alloc.vec.Vec.len a).val out := by
    unfold circuit.keccak800.theta_rho_pi_inverse_loop3
    refine range_loop_ind _ (alloc.vec.Vec.len a) inv
      (fun i av hi _ => by
        have hn := range_next_ge (s := i) (e := alloc.vec.Vec.len a) (by omega)
        simp [circuit.keccak800.theta_rho_pi_inverse_loop3.body, hn])
      (fun i av hi ⟨hl, hget⟩ => ?_) 800 0#usize a
      (by rw [hstop]; rfl) (by rw [hstop]; exact Nat.zero_le _)
      ⟨ha_len, fun j hj => by
        dsimp only
        rw [show (0#usize).val = 0 from rfl, ite_eq_right (Nat.not_lt_zero j), ← ha_eq]
        exact (listToKState_unidx val a.val ha_len j hj).symm⟩
    have hi' : i.val < 800 := by omega
    obtain ⟨i', hi'v, hni⟩ := range_next_lt hi
    obtain ⟨lane, hlane, hlanev⟩ := usize_div_ok i (y := 32#usize) (by decide)
    obtain ⟨z, hz, hzv⟩ := usize_rem_ok i (y := 32#usize) (by decide)
    have hlane_eq : lane.val = i.val / 32 := hlanev
    have hz_eq : z.val = i.val % 32 := hzv
    have ht := vec_index_ok av i (by omega)
    obtain ⟨i1, hi1, hi1v⟩ := usize_rem_ok lane (y := 5#usize) (by decide)
    have hi1_eq : i1.val = (i.val / 32) % 5 := by rw [hi1v, hlane_eq]; rfl
    obtain ⟨i2, i3, hi2, hi3, hi3v⟩ := plane_off_ok (x := i1) (z := z) (by omega) (by omega)
    have ht1 := vec_index_ok d i3 (by rw [hd.1]; omega)
    obtain ⟨t2, ht2, ht2v⟩ := hadd (av.val[i.val]'(by omega)) (d.val[i3.val]'(by rw [hd.1]; omega))
    have hmut := vec_index_mut_ok av i (by omega)
    refine ⟨i', av.set i t2, hi'v, ?_, ?_⟩
    · simp [circuit.keccak800.theta_rho_pi_inverse_loop3.body, circuit.keccak800.W.eq_1,
        hni, hlane, hz, ht, hi1, hi2, hi3, ht1, ht2, hmut]
    · refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hl], fun j hj => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases hji : j = i.val
      · subst hji
        rw [List.getElem_set_self (by rw [List.length_set]; omega),
          ite_eq_left (by omega : i.val < i'.val), ht2v]
        have hold := hget i.val hi'
        simp only [Nat.lt_irrefl, ↓reduceIte] at hold
        rw [hold, hd.2 i3.val (by rw [hd.1]; omega), hi3v, hi1_eq, hz_eq,
          planeFlat_idx D _ (by omega) _ (by omega)]
        rfl
      · rw [List.getElem_set_ne (by omega)]
        have hold := hget j hj
        dsimp only at hold ⊢
        by_cases hlt : j < i.val
        · rw [ite_eq_left (by omega : j < i'.val)]; rw [ite_eq_left hlt] at hold; exact hold
        · rw [ite_eq_right (by omega : ¬ j < i'.val)]; rw [ite_eq_right hlt] at hold; exact hold
  obtain ⟨out, hout, hlen, hget⟩ := hres
  rw [hstop] at hget
  refine ⟨out, hout, hlen, listToKState_eq_of_unidx hlen (fun j hj => ?_)⟩
  have h := hget j hj
  dsimp only at h ⊢
  rwa [ite_eq_left hj] at h

open circuit.keccak800.theta_rho_pi_inverse.closure.Insts in
/-- `circuit.keccak800.theta_rho_pi_inverse` computes `Keccak800Mitm.thetaRhoPiInv` for any
wire type `T` with identity `clone` and addition closure implementing `+` in a commutative ring
`F` under `val : T → F`. -/
theorem theta_rho_pi_inverse_spec {T T1 F : Type} [CommRing F]
    (copyInst : core.marker.Copy T) (fnInst : core.ops.function.Fn T1 (T × T) T)
    (b : Slice T) (add : T1) (val : T → F) (hb : b.val.length = 800)
    (hclone : ∀ x : T, copyInst.cloneInst.clone x = .ok x)
    (hadd : ∀ u v : T, ∃ w, fnInst.call add (u, v) = .ok w ∧ val w = val u + val v) :
    ∃ out, circuit.keccak800.theta_rho_pi_inverse copyInst fnInst b add = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState val out.val hlen = thetaRhoPiInv (listToKState val b.val hb) := by
  let B := listToKState val b.val hb
  have hmax := usize_max_ge
  obtain ⟨rho, hrho, hrho_val⟩ := rho_spec
  obtain ⟨a, ha_ok, ha_len0, ha_P⟩ := range_map_collect_spec
    (circuit.keccak800.theta_rho_pi_inverse.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
      copyInst fnInst)
    b 800#usize
    (fun j t => ∀ hj : j < 800,
      let q := keccakUnidx ⟨j, hj⟩
      val t = rhoPiInv B q.x q.y q.z)
    (fun k hk => by
      have hk' : k.val < 800 := hk
      obtain ⟨lane, hlane, hlanev⟩ := usize_div_ok k (y := 32#usize) (by decide)
      obtain ⟨sz, hsz, hszv⟩ := usize_rem_ok k (y := 32#usize) (by decide)
      obtain ⟨sx, hsx, hsxv⟩ := usize_rem_ok lane (y := 5#usize) (by decide)
      obtain ⟨sy, hsy, hsyv⟩ := usize_div_ok lane (y := 5#usize) (by decide)
      have hlane_eq : lane.val = k.val / 32 := hlanev
      have hsz_eq : sz.val = k.val % 32 := hszv
      have hsx_eq : sx.val = (k.val / 32) % 5 := by rw [hsxv, hlane_eq]; rfl
      have hsy_eq : sy.val = (k.val / 32) / 5 := by rw [hsyv, hlane_eq]; rfl
      obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := sx) (y := 5#usize)
        (by change sx.val + 5 ≤ _; omega)
      have hi_eq : i.val = sx.val + 5 := hiv
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := sy) (by omega)
      obtain ⟨i2, hi2, hi2v⟩ := usize_mul_ok (x := 2#usize) (y := i1)
        (by change 2 * i1.val ≤ _; omega)
      obtain ⟨y, hy, hyv⟩ := usize_rem_ok i2 (y := 5#usize) (by decide)
      have hy_eq : y.val = 2 * (sx.val + 5 - sy.val) % 5 := by
        rw [hyv, hi2v, hi1v, hi_eq]; rfl
      obtain ⟨row, rv, hrow, hrv, hcast⟩ := rho_lookup_ok hrho_val
        (x := sx) (y := sy) (by omega) (by omega)
      have hrv_lt : (UScalar.cast .Usize rv).val < 32 := by
        rw [hcast]; exact (rhoOffset _ _).isLt
      obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := sz) (y := UScalar.cast .Usize rv) (by omega)
      obtain ⟨z, hz, hzv⟩ := usize_rem_ok i5 (y := 32#usize) (by decide)
      have hz_eq : z.val =
          (sz.val + (rhoOffset ⟨sx.val, by omega⟩ ⟨sy.val, by omega⟩).val) % 32 := by
        rw [hzv, hi5v, hcast]; rfl
      obtain ⟨i6, hi6, hi6v⟩ := idx_spec sy y z (by omega) (by omega) (by omega)
      have ht := slice_index_ok b i6 (by omega)
      refine ⟨b.val[i6.val]'(by omega), ?_, fun _ => ?_⟩
      · simp [CoreOpsFunctionFnMutTupleUsizeT.call_mut,
          circuit.keccak800.W.eq_1, hlane, hsz, hsx, hsy, hi, hi1, hi2, hy,
          hrho, hrow, hrv, lift, hi5, hz, hi6, ht]
      · dsimp only [keccakUnidx]
        rw [rhoPiInv_apply]
        have hb_eq : val (b.val[i6.val]'(by omega)) =
            B ⟨sy.val, by omega⟩ ⟨y.val, by omega⟩ ⟨z.val, by omega⟩ := by
          simp only [hi6v]; rfl
        have hsx_fin : (⟨sx.val, by omega⟩ : Fin 5) = ⟨k.val / 32 % 5, by omega⟩ := Fin.ext hsx_eq
        have hsy_fin : (⟨sy.val, by omega⟩ : Fin 5) = ⟨k.val / 32 / 5, by omega⟩ := Fin.ext hsy_eq
        have hy_fin : (⟨y.val, by omega⟩ : Fin 5) =
            2 * (⟨k.val / 32 % 5, by omega⟩ - ⟨k.val / 32 / 5, by omega⟩) := by
          simp only [hy_eq, hsx_eq, hsy_eq]; exact fin5_2mul_sub _ _ (by omega) (by omega)
        have hz_fin : (⟨z.val, by omega⟩ : Fin 32) =
            ⟨k.val % 32, by omega⟩ +
              rhoOffset ⟨k.val / 32 % 5, by omega⟩ ⟨k.val / 32 / 5, by omega⟩ := by
          have := fin_mk_add sz.val (rhoOffset ⟨sx.val, by omega⟩ ⟨sy.val, by omega⟩).val
            (by omega) (rhoOffset _ _).isLt
          simp only [hz_eq]
          rw [this, show (⟨sz.val, by omega⟩ : Fin 32) = ⟨k.val % 32, by omega⟩ from Fin.ext hsz_eq,
            hsx_fin, hsy_fin]
        rw [hb_eq, hsy_fin, hy_fin, hz_fin])
  have ha_len : a.val.length = 800 := ha_len0
  have ha_eq : listToKState val a.val ha_len = rhoPiInv B :=
    listToKState_eq_of_unidx ha_len (fun j hj => ha_P j (by omega) hj)
  obtain ⟨cap, hcap, _⟩ := usize_mul_ok (x := 5#usize) (y := 32#usize)
    (by change 5 * 32 ≤ _; omega)
  obtain ⟨c1, hc1, hc1p⟩ := trp_loop0_spec fnInst add val hadd a.slice ha_len
    (alloc.vec.Vec.with_capacity T cap) (vecPrefix_empty _ _ _)
  have hc1' : circuit.keccak800.theta_rho_pi_inverse_loop0 fnInst
      { start := 0#usize, «end» := 5#usize } add a (alloc.vec.Vec.with_capacity T cap) =
      .ok c1 := by
    rw [trpi_loop0_eq_trp_loop0]; exact hc1
  have hcl : alloc.vec.CloneVec.clone copyInst.cloneInst c1 = .ok c1 :=
    vec_clone_ok copyInst.cloneInst c1 hclone
  rw [show listToKState val a.slice.val ha_len = rhoPiInv B from ha_eq] at hc1p
  obtain ⟨p1, hp1, hp1p⟩ := trpi_loop1_spec fnInst cap add val hadd
    (colParity (rhoPiInv B)) c1 hc1p
  obtain ⟨d1, hd1, hd1p⟩ := trpi_loop2_spec fnInst add val hadd
    (colParity (rhoPiInv B)) (thetaPow31 (colParity (rhoPiInv B))) c1 p1 hc1p hp1p cap
  obtain ⟨out, hout, hlen, hout_eq⟩ := trpi_loop3_spec fnInst add val hadd
    (rhoPiInv B) _ a d1 ha_len ha_eq hd1p
  refine ⟨out, ?_, hlen, ?_⟩
  · unfold circuit.keccak800.theta_rho_pi_inverse
    simp only [circuit.keccak800.STATE_BITS.eq_1, circuit.keccak800.W.eq_1]
    have hmap_ok : core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (circuit.keccak800.theta_rho_pi_inverse.closure.Insts.CoreOpsFunctionFnMutTupleUsizeT
          copyInst fnInst)
        { start := 0#usize, «end» := 800#usize } b =
        .ok ⟨{ start := 0#usize, «end» := 800#usize }, b⟩ := rfl
    rw [hmap_ok] at ha_ok ⊢
    simp only [bind_tc_ok] at ha_ok
    simp only [bind_ok, ha_ok, hcap, hc1', hcl, hp1, hd1, hout]
  · rw [hout_eq]; funext x y z; rw [thetaRhoPiInv_apply]

/-! ### Forward round and inverse `ι`/`χ` layer -/

private lemma round_loop_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {E : Std.Usize} (rc : Std.U32) (stop : Std.Usize) (hstop32 : stop.val ≤ 32)
    (n : ℕ) (hstopn : stop.val ≤ n) (f : ℕ → F)
    (out0 : alloc.vec.Vec (voleith.qs.QsBit Mac E))
    (hlen0 : out0.val.length = n)
    (hval0 : ∀ (j : ℕ) (hj : j < n), S.bitVal (out0.val[j]'(by omega)) = f j) :
    ∃ out, circuit.keccak800.round_loop inst { start := 0#usize, «end» := stop } q out0 rc =
        .ok out ∧
      ∃ hlen : out.val.length = n, ∀ (j : ℕ) (hj : j < n),
        S.bitVal (out.val[j]'(by omega)) =
          if j < stop.val ∧ rc.val.testBit j then f j + 1 else f j := by
  let inv : ℕ → alloc.vec.Vec (voleith.qs.QsBit Mac E) → Prop := fun k v =>
    ∃ hl : v.val.length = n, ∀ (j : ℕ) (hj : j < n),
      S.bitVal (v.val[j]'(by omega)) = if j < k ∧ rc.val.testBit j then f j + 1 else f j
  unfold circuit.keccak800.round_loop
  refine range_loop_ind _ stop inv
    (fun z v hz _ => by
      have hn := range_next_ge (s := z) (e := stop) (by omega)
      simp [circuit.keccak800.round_loop.body, hn])
    (fun z v hz ⟨hl, hget⟩ => ?_) stop.val 0#usize out0
    (Nat.sub_zero stop.val) (Nat.zero_le _)
    ⟨hlen0, fun j hj => by
      rw [show (0#usize).val = 0 from rfl, ite_eq_right (fun h => Nat.not_lt_zero j h.1)]
      exact hval0 j hj⟩
  obtain ⟨z', hz'v, hnz⟩ := range_next_lt hz
  obtain ⟨sh, hsh, hshv, _⟩ :=
    spec_elim (UScalar.ShiftRight_spec rc z (by change z.val < 32; omega))
  have hiff := u32_shr_and_one_iff rc z sh hshv
  by_cases hbit : rc.val.testBit z.val = true
  · have heq : (sh &&& 1#u32) = 1#u32 := hiff.mpr hbit
    have hqb := vec_index_ok v z (by omega)
    obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_add_one_spec (v.val[z.val]'(by omega)) hq
    have hmut := vec_index_mut_ok v z (by omega)
    refine ⟨z', v.set z qb1, hz'v, ?_, ?_⟩
    · simp [circuit.keccak800.round_loop.body, hnz, hsh, lift, heq, hqb, hqb1, hmut]
    · refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set, hl], fun j hj => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq]
      by_cases hjz : j = z.val
      · subst hjz
        rw [List.getElem_set_self (by rw [List.length_set]; omega), hqb1v,
          ite_eq_left ⟨by omega, hbit⟩]
        have hold := hget z.val (by omega)
        simp only [Nat.lt_irrefl, false_and, ↓reduceIte] at hold
        rw [hold]
      · rw [List.getElem_set_ne (by omega), hget j hj]
        have : (j < z.val) ↔ (j < z'.val) := by omega
        simp only [this]
  · have hne : ¬ (sh &&& 1#u32) = 1#u32 := fun h => hbit (hiff.mp h)
    refine ⟨z', v, hz'v, ?_, ⟨hl, fun j hj => ?_⟩⟩
    · simp [circuit.keccak800.round_loop.body, hnz, hsh, lift, hne]
    · rw [hget j hj]
      by_cases hjz : j = z.val
      · subst hjz
        rw [ite_eq_right (fun h => hbit h.2), ite_eq_right (fun h => hbit h.2)]
      · have : (j < z.val) ↔ (j < z'.val) := by omega
        simp only [this]

private lemma iota_cond_iff (r : Fin 12) (j : ℕ) (hj : j < 800) :
    (j < 32 ∧ (keccakRCWords r).testBit j = true) ↔
      ((keccakUnidx ⟨j, hj⟩).x = 0 ∧ (keccakUnidx ⟨j, hj⟩).y = 0 ∧
        keccakRC r (keccakUnidx ⟨j, hj⟩).z = true) := by
  simp only [keccakUnidx, keccakRC, Fin.ext_iff, Fin.val_zero]
  constructor
  · rintro ⟨h32, ht⟩
    refine ⟨by omega, by omega, ?_⟩
    rwa [Nat.mod_eq_of_lt h32]
  · rintro ⟨hx, hy, ht⟩
    have h32 : j < 32 := by omega
    exact ⟨h32, by rwa [Nat.mod_eq_of_lt h32] at ht⟩

/-- `circuit.keccak800.round` computes the first `n_out` bits of `Keccak800Mitm.keccakRound`
at degree `E = 2 * D`. -/
theorem round_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (E : Std.Usize) (hE : E.val = 2 * D.val)
    (inp : Slice (voleith.qs.QsBit Mac D)) (hinp : inp.val.length = 800)
    (r : Std.Usize) (hr : r.val < 12) (n_out : Std.Usize) (hnout : n_out.val ≤ 800) :
    ∃ out, circuit.keccak800.round E inst q inp r n_out = .ok out ∧
      ∃ hlen : out.val.length = n_out.val,
        ∀ (i : ℕ) (hi : i < n_out.val),
          let p := keccakUnidx ⟨i, hi.trans_le hnout⟩
          S.bitVal (out.val[i]'(by omega)) =
            keccakRound (keccakRC ⟨r.val, hr⟩) (listToKState S.bitVal inp.val hinp)
              p.x p.y p.z := by
  let A := listToKState S.bitVal inp.val hinp
  have hmax := usize_max_ge
  obtain ⟨b, hb, hb_len, hb_eq⟩ := theta_rho_pi_spec
    (voleith.qs.QsBit.Insts.CoreMarkerCopy D inst.coremarkerCopyInst)
    (circuit.keccak800.round.closure.Insts.CoreOpsFunctionFnPairShared3QsBitShared4QsBitQsBit
      D E inst)
    inp q S.bitVal hinp
    (fun u v => S.bit_add_spec u v hq)
  let B := thetaRhoPi A
  obtain ⟨out0, hout0, hout0_len, hout0_P⟩ := range_map_collect_spec
    (circuit.keccak800.round.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQsBit D E inst)
    (q, b) n_out
    (fun j t => S.bitVal t = stateFlat (chi B) j)
    (fun k hk => by
      have hk800 : k.val < 800 := by omega
      obtain ⟨lane, hlane, hlanev⟩ := usize_div_ok k (y := 32#usize) (by decide)
      obtain ⟨z, hz, hzv⟩ := usize_rem_ok k (y := 32#usize) (by decide)
      obtain ⟨x, hx, hxv⟩ := usize_rem_ok lane (y := 5#usize) (by decide)
      obtain ⟨y, hy, hyv⟩ := usize_div_ok lane (y := 5#usize) (by decide)
      have hlane_eq : lane.val = k.val / 32 := hlanev
      have hz_eq : z.val = k.val % 32 := hzv
      have hx_eq : x.val = (k.val / 32) % 5 := by rw [hxv, hlane_eq]; rfl
      have hy_eq : y.val = (k.val / 32) / 5 := by rw [hyv, hlane_eq]; rfl
      obtain ⟨i, hi, hiv⟩ := usize_add_ok (x := x) (y := 1#usize) (by change x.val + 1 ≤ _; omega)
      obtain ⟨i1, hi1, hi1v⟩ := usize_rem_ok i (y := 5#usize) (by decide)
      have hi1_eq : i1.val = (x.val + 1) % 5 := by rw [hi1v, hiv]; rfl
      obtain ⟨i2, hi2, hi2v⟩ := idx_spec i1 y z (by omega) (by omega) (by omega)
      have hqb := vec_index_ok b i2 (by omega)
      obtain ⟨nb, hnb, hnbv⟩ := S.bit_add_one_spec (b.val[i2.val]'(by omega)) hq
      obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok (x := x) (y := 2#usize)
        (by change x.val + 2 ≤ _; omega)
      obtain ⟨i4, hi4, hi4v⟩ := usize_rem_ok i3 (y := 5#usize) (by decide)
      have hi4_eq : i4.val = (x.val + 2) % 5 := by rw [hi4v, hi3v]; rfl
      obtain ⟨i5, hi5, hi5v⟩ := idx_spec i4 y z (by omega) (by omega) (by omega)
      have hqb1 := vec_index_ok b i5 (by omega)
      obtain ⟨prod, hprod, hprodv⟩ := S.bit_mul_spec E nb (b.val[i5.val]'(by omega)) hq (by omega)
      have hqb2 := vec_index_ok b k (by omega)
      obtain ⟨qb3, hqb3, hqb3v⟩ := S.bit_lift_spec E (b.val[k.val]'(by omega)) hq (by omega)
      obtain ⟨qb4, hqb4, hqb4v⟩ := S.bit_add_spec qb3 prod hq
      refine ⟨qb4, ?_, ?_⟩
      · simp [circuit.keccak800.round.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQsBit.call_mut,
          circuit.keccak800.W.eq_1, hlane, hz, hx, hy, hi, hi1, hi2, hqb, hnb,
          hi3, hi4, hi5, hqb1, hprod, hqb2, hqb3, hqb4]
      · have hk_decomp : k.val = 32 * (5 * y.val + x.val) + z.val := by omega
        rw [hqb4v, hqb3v, hprodv, hnbv]
        have h0 : S.bitVal (b.val[k.val]'(by omega)) =
            B ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ ⟨z.val, by omega⟩ := by
          dsimp only [B, A]; rw [← hb_eq]; simp only [hk_decomp]; rfl
        have h1 : S.bitVal (b.val[i2.val]'(by omega)) =
            B (⟨x.val, by omega⟩ + 1) ⟨y.val, by omega⟩ ⟨z.val, by omega⟩ := by
          dsimp only [B, A]; rw [← hb_eq]; simp only [hi2v, hi1_eq]
          rw [listToKState_get S.bitVal hb_len (by omega) (by omega) (by omega),
            fin_mk_add x.val 1 (by omega) (by decide)]; rfl
        have h2 : S.bitVal (b.val[i5.val]'(by omega)) =
            B (⟨x.val, by omega⟩ + 2) ⟨y.val, by omega⟩ ⟨z.val, by omega⟩ := by
          dsimp only [B, A]; rw [← hb_eq]; simp only [hi5v, hi4_eq]
          rw [listToKState_get S.bitVal hb_len (by omega) (by omega) (by omega),
            fin_mk_add x.val 2 (by omega) (by decide)]; rfl
        rw [h0, h1, h2, hk_decomp, stateFlat_idx (chi B) x.val y.val z.val
          (by omega) (by omega) (by omega), chi_apply])
  obtain ⟨rcArr, hrcArr, hrcVal⟩ := rc_spec
  have hrc_len : rcArr.val.length = 12 := rcArr.property
  have hrc_idx := array_index_ok rcArr r (by omega)
  let rcW := rcArr.val[r.val]'(by omega)
  let stop := core.cmp.impls.OrdUsize.min 32#usize n_out
  have hstop_eq : stop.val = min 32 n_out.val := by
    dsimp only [stop, core.cmp.impls.OrdUsize.min]
    split_ifs with h
    · have : n_out.val < 32 := h; omega
    · have : ¬ n_out.val < 32 := h; change 32 = min 32 n_out.val; omega
  obtain ⟨out, hout, hlen, hval⟩ := round_loop_spec S hq rcW stop (by omega)
    n_out.val (by omega) (stateFlat (chi B)) out0 hout0_len
    (fun j hj => hout0_P j (by omega))
  refine ⟨out, ?_, hlen, fun i hi => ?_⟩
  · unfold circuit.keccak800.round
    simp only [circuit.keccak800.W.eq_1, hb, bind_ok]
    have hmap_ok : core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (circuit.keccak800.round.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQsBit D E inst)
        { start := 0#usize, «end» := n_out } (q, b) =
        .ok ⟨{ start := 0#usize, «end» := n_out }, (q, b)⟩ := rfl
    rw [hmap_ok] at hout0 ⊢
    simp only [bind_tc_ok] at hout0
    simp only [bind_ok, hout0, hrcArr, hrc_idx, lift]
    exact hout
  · have hi800 : i < 800 := hi.trans_le hnout
    dsimp only
    rw [hval i hi, keccakRound_def, iota_apply]
    have hsf : stateFlat (chi B) i =
        chi B (keccakUnidx ⟨i, hi800⟩).x (keccakUnidx ⟨i, hi800⟩).y (keccakUnidx ⟨i, hi800⟩).z := by
      dsimp only [stateFlat, keccakUnidx]
      congr 1; apply Fin.ext; dsimp only; omega
    have hrcw : rcW.val = keccakRCWords ⟨r.val, hr⟩ := hrcVal ⟨r.val, hr⟩
    have hcond : (i < stop.val ∧ rcW.val.testBit i = true) ↔
        ((keccakUnidx ⟨i, hi800⟩).x = 0 ∧ (keccakUnidx ⟨i, hi800⟩).y = 0 ∧
          keccakRC ⟨r.val, hr⟩ (keccakUnidx ⟨i, hi800⟩).z = true) := by
      rw [hstop_eq, hrcw, ← iota_cond_iff ⟨r.val, hr⟩ i hi800]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    rw [hsf]
    by_cases hc : i < stop.val ∧ rcW.val.testBit i = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]

private lemma round_full_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (E : Std.Usize) (hE : E.val = 2 * D.val)
    (inp : Slice (voleith.qs.QsBit Mac D)) (hinp : inp.val.length = 800)
    (r : Std.Usize) (hr : r.val < 12) :
    ∃ out, circuit.keccak800.round E inst q inp r 800#usize = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState S.bitVal out.val hlen =
          keccakRound (keccakRC ⟨r.val, hr⟩) (listToKState S.bitVal inp.val hinp) := by
  obtain ⟨out, hout, hlen, hval⟩ :=
    round_spec S hq E hE inp hinp r hr 800#usize (by decide)
  exact ⟨out, hout, hlen, listToKState_eq_of_unidx hlen hval⟩

private lemma iota_chi_inv_loop0_eq_round_loop {Q Mac : Type} {D : Std.Usize}
    (inst : voleith.qs.Qs Q Mac) (iter : core.ops.range.Range Std.Usize)
    (q : Q) (a : alloc.vec.Vec (voleith.qs.QsBit Mac D)) (rc : Std.U32) :
    circuit.keccak800.iota_chi_inverse_loop0 inst iter q a rc =
      circuit.keccak800.round_loop inst iter q a rc := rfl

private lemma vec_shift_x_ok {T F : Type} (val : T → F) (a : alloc.vec.Vec T)
    (ha : a.val.length = 800) (x y z d : Std.Usize)
    (hx : x.val < 5) (hy : y.val < 5) (hz : z.val < 32) (hd : d.val < 5) :
    ∃ (s m k : Std.Usize) (w : T),
      x + d = Result.ok s ∧ s % 5#usize = Result.ok m ∧
      circuit.keccak800.idx m y z = Result.ok k ∧ a.index_usize k = .ok w ∧
      val w = listToKState val a.val ha (⟨x.val, hx⟩ + ⟨d.val, hd⟩) ⟨y.val, hy⟩ ⟨z.val, hz⟩ := by
  have hmax := usize_max_ge
  obtain ⟨s, hs, hsv⟩ := usize_add_ok (x := x) (y := d) (by omega)
  obtain ⟨m, hm, hmv⟩ := usize_rem_ok s (y := 5#usize) (by decide)
  have hm_eq : m.val = (x.val + d.val) % 5 := by rw [hmv, hsv]; rfl
  obtain ⟨k, hk, hkv⟩ := idx_spec m y z (by omega) hy hz
  have hw := vec_index_ok a k (by omega)
  refine ⟨s, m, k, a.val[k.val]'(by omega), hs, hm, hk, hw, ?_⟩
  simp only [hkv, hm_eq]
  rw [listToKState_get val ha (by omega) hy hz, fin_mk_add x.val d.val hx hd]

private lemma iota_chi_inv_z_step {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (E T : Std.Usize) (hE : E.val = 2 * D.val) (hT : T.val = D.val + E.val)
    (a : alloc.vec.Vec (voleith.qs.QsBit Mac D)) (ha : a.val.length = 800)
    (y x z : Std.Usize) (hy : y.val < 5) (hx : x.val < 5) (hz : z.val < 32)
    (u : alloc.vec.Vec (voleith.qs.QsBit Mac T))
    (hu : VecPrefix S.bitVal (stateFlat (chiInv (listToKState S.bitVal a.val ha)))
      (160 * y.val + 32 * x.val + z.val) u) :
    ∃ (z' : Std.Usize) (u' : alloc.vec.Vec (voleith.qs.QsBit Mac T)),
      z'.val = z.val + 1 ∧
      circuit.keccak800.iota_chi_inverse_loop1_loop0_loop0.body E inst q a y x
        { start := z, «end» := 32#usize } u =
        .ok (.cont ({ start := z', «end» := 32#usize }, u')) ∧
      VecPrefix S.bitVal (stateFlat (chiInv (listToKState S.bitVal a.val ha)))
        (160 * y.val + 32 * x.val + z'.val) u' := by
  have hmax := usize_max_ge
  obtain ⟨z', hz'v, hnz⟩ := range_next_lt (s := z) (e := 32#usize) hz
  obtain ⟨i, i1, i2, qb, hi, hi1, hi2, hqb, v3⟩ :=
    vec_shift_x_ok S.bitVal a ha x y z 3#usize hx hy hz (by decide)
  obtain ⟨qb1, hqb1, hqb1v⟩ := S.bit_add_one_spec qb hq
  obtain ⟨i3, i4, i5, qb2, hi3, hi4, hi5, hqb2, v4⟩ :=
    vec_shift_x_ok S.bitVal a ha x y z 4#usize hx hy hz (by decide)
  obtain ⟨de, hde, hdev⟩ := S.bit_mul_spec E qb1 qb2 hq (by omega)
  obtain ⟨i6, i7, i8, qb3, hi6, hi7, hi8, hqb3, v2⟩ :=
    vec_shift_x_ok S.bitVal a ha x y z 2#usize hx hy hz (by decide)
  obtain ⟨qb4, hqb4, hqb4v⟩ := S.bit_lift_spec E qb3 hq (by omega)
  obtain ⟨cde, hcde, hcdev⟩ := S.bit_add_spec qb4 de hq
  obtain ⟨i9, i10, i11, qb5, hi9, hi10, hi11, hqb5, v1⟩ :=
    vec_shift_x_ok S.bitVal a ha x y z 1#usize hx hy hz (by decide)
  obtain ⟨qb6, hqb6, hqb6v⟩ := S.bit_add_one_spec qb5 hq
  obtain ⟨bcde, hbcde, hbcdev⟩ := S.bit_mul_spec T qb6 cde hq hT
  obtain ⟨i12, hi12, hi12v⟩ := idx_spec x y z hx hy hz
  have hqb7 := vec_index_ok a i12 (by omega)
  obtain ⟨qb8, hqb8, hqb8v⟩ := S.bit_lift_spec T (a.val[i12.val]'(by omega)) hq (by omega)
  obtain ⟨qb9, hqb9, hqb9v⟩ := S.bit_add_spec qb8 bcde hq
  obtain ⟨u', hpush, hu'⟩ := vec_push_ok u qb9 (by rw [hu.1]; omega)
  refine ⟨z', u', hz'v, ?_, ?_⟩
  · simp [circuit.keccak800.iota_chi_inverse_loop1_loop0_loop0.body,
      hnz, hi, hi1, hi2, hqb, hqb1, hi3, hi4, hi5, hqb2, hde,
      hi6, hi7, hi8, hqb3, hqb4, hcde, hi9, hi10, hi11, hqb5, hqb6,
      hbcde, hi12, hqb7, hqb8, hqb9, hpush]
  · rw [hz'v, ← Nat.add_assoc]
    refine vecPrefix_push hu hu' ?_
    rw [show 160 * y.val + 32 * x.val + z.val = 32 * (5 * y.val + x.val) + z.val by omega,
      stateFlat_idx _ x.val y.val z.val hx hy hz, chiInv_apply,
      hqb9v, hqb8v, hbcdev, hqb6v, hcdev, hqb4v, hdev, hqb1v, v1, v2, v3, v4]
    simp only [hi12v]
    rfl

private lemma iota_chi_inv_loop1_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (E T : Std.Usize) (hE : E.val = 2 * D.val) (hT : T.val = D.val + E.val)
    (a : alloc.vec.Vec (voleith.qs.QsBit Mac D)) (ha : a.val.length = 800) (cap : Std.Usize) :
    ∃ out : alloc.vec.Vec (voleith.qs.QsBit Mac T),
      circuit.keccak800.iota_chi_inverse_loop1 E inst { start := 0#usize, «end» := 5#usize }
        q a (alloc.vec.Vec.with_capacity (voleith.qs.QsBit Mac T) cap) = .ok out ∧
      VecPrefix S.bitVal (stateFlat (chiInv (listToKState S.bitVal a.val ha))) 800 out := by
  let g := stateFlat (chiInv (listToKState S.bitVal a.val ha))
  unfold circuit.keccak800.iota_chi_inverse_loop1
  refine range_loop_ind _ 5#usize (fun k ov => VecPrefix S.bitVal g (160 * k) ov)
    (fun y ov hy _ => by
      have hn := range_next_ge (s := y) (e := 5#usize) (by omega)
      simp [circuit.keccak800.iota_chi_inverse_loop1.body, hn])
    (fun y ov hy hov => ?_) 5 0#usize _ rfl (by decide) (vecPrefix_empty _ _ _)
  obtain ⟨y', hy'v, hny⟩ := range_next_lt hy
  have hmid : ∃ ov1, circuit.keccak800.iota_chi_inverse_loop1_loop0 E inst
      { start := 0#usize, «end» := 5#usize } q a ov y = .ok ov1 ∧
      VecPrefix S.bitVal g (160 * y.val + 32 * 5) ov1 := by
    unfold circuit.keccak800.iota_chi_inverse_loop1_loop0
    refine range_loop_ind _ 5#usize (fun k w => VecPrefix S.bitVal g (160 * y.val + 32 * k) w)
      (fun x w hx _ => by
        have hn := range_next_ge (s := x) (e := 5#usize) (by omega)
        simp [circuit.keccak800.iota_chi_inverse_loop1_loop0.body, hn])
      (fun x w hx hw => ?_) 5 0#usize ov rfl (by decide) hov
    obtain ⟨x', hx'v, hnx⟩ := range_next_lt hx
    have hinner : ∃ w1, circuit.keccak800.iota_chi_inverse_loop1_loop0_loop0 E inst
        { start := 0#usize, «end» := 32#usize } q a w y x = .ok w1 ∧
        VecPrefix S.bitVal g (160 * y.val + 32 * x.val + 32) w1 := by
      unfold circuit.keccak800.iota_chi_inverse_loop1_loop0_loop0
      exact range_loop_ind _ 32#usize
        (fun k u => VecPrefix S.bitVal g (160 * y.val + 32 * x.val + k) u)
        (fun z u hz _ => by
          have hn := range_next_ge (s := z) (e := 32#usize) (by omega)
          simp [circuit.keccak800.iota_chi_inverse_loop1_loop0_loop0.body, hn])
        (fun z u hz hu => iota_chi_inv_z_step S hq E T hE hT a ha y x z hy hx hz u hu)
        32 0#usize w rfl (by decide) hw
    obtain ⟨w1, hw1, hw1p⟩ := hinner
    refine ⟨x', w1, hx'v, ?_, ?_⟩
    · simp [circuit.keccak800.iota_chi_inverse_loop1_loop0.body, hnx,
        circuit.keccak800.W.eq_1, hw1]
    · rw [hx'v, Nat.mul_succ, ← Nat.add_assoc]; exact hw1p
  obtain ⟨ov1, hov1, hov1p⟩ := hmid
  refine ⟨y', ov1, hy'v, ?_, ?_⟩
  · simp [circuit.keccak800.iota_chi_inverse_loop1.body, hny, hov1]
  · rw [hy'v, Nat.mul_succ]; exact hov1p

/-- `circuit.keccak800.iota_chi_inverse` computes `chiInv ∘ iota (keccakRC r)` at degree
`T = D + E` with `E = 2 * D` (i.e. `3 * D`). -/
theorem iota_chi_inverse_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
    {D : Std.Usize} (E T : Std.Usize) (hE : E.val = 2 * D.val) (hT : T.val = D.val + E.val)
    (inp : Slice (voleith.qs.QsBit Mac D)) (hinp : inp.val.length = 800)
    (r : Std.Usize) (hr : r.val < 12) :
    ∃ out, circuit.keccak800.iota_chi_inverse E T inst q inp r = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState S.bitVal out.val hlen =
          chiInv (iota (keccakRC ⟨r.val, hr⟩) (listToKState S.bitVal inp.val hinp)) := by
  let A := listToKState S.bitVal inp.val hinp
  obtain ⟨a, ha, ha_val⟩ := slice_to_vec_ok
    (voleith.qs.QsBit.Insts.CoreCloneClone D inst.coremarkerCopyInst.cloneInst) inp
    (qsBit_clone_ok _ hclone)
  have ha_len : a.val.length = 800 := ha_val.symm ▸ hinp
  obtain ⟨rcArr, hrcArr, hrcVal⟩ := rc_spec
  have hrc_len : rcArr.val.length = 12 := rcArr.property
  have hrc_idx := array_index_ok rcArr r (by omega)
  let rcW := rcArr.val[r.val]'(by omega)
  obtain ⟨a2, ha2, ha2_len, ha2_val⟩ := round_loop_spec S hq rcW 32#usize (by decide)
    800 (by decide) (stateFlat A) a ha_len (fun j hj => by
      simp only [ha_val]
      rw [← listToKState_unidx S.bitVal inp.val hinp j hj]
      dsimp only [stateFlat, keccakUnidx, A]
      congr 1; apply Fin.ext; dsimp only; omega)
  have ha2_eq : listToKState S.bitVal a2.val ha2_len = iota (keccakRC ⟨r.val, hr⟩) A := by
    refine listToKState_eq_of_unidx ha2_len (fun j hj => ?_)
    dsimp only
    rw [ha2_val j hj, iota_apply]
    have hsf : stateFlat A j =
        A (keccakUnidx ⟨j, hj⟩).x (keccakUnidx ⟨j, hj⟩).y (keccakUnidx ⟨j, hj⟩).z := by
      dsimp only [stateFlat, keccakUnidx]; congr 1; apply Fin.ext; dsimp only; omega
    have hrcw : rcW.val = keccakRCWords ⟨r.val, hr⟩ := hrcVal ⟨r.val, hr⟩
    rw [hsf, show (32#usize).val = 32 from rfl, hrcw]
    have hcond := iota_cond_iff ⟨r.val, hr⟩ j hj
    by_cases hc : j < 32 ∧ (keccakRCWords ⟨r.val, hr⟩).testBit j = true
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]
  obtain ⟨out, hout, houtp⟩ := iota_chi_inv_loop1_spec S hq E T hE hT a2 ha2_len
    circuit.keccak800.STATE_BITS
  refine ⟨out, ?_, houtp.1, ?_⟩
  · unfold circuit.keccak800.iota_chi_inverse
    rw [circuit.keccak800.W.eq_1]
    simp only [ha, hrcArr, hrc_idx, bind_ok]
    rw [iota_chi_inv_loop0_eq_round_loop, ha2, bind_ok]
    exact hout
  · rw [listToKState_of_vecPrefix houtp, ha2_eq]

/-! ### `qs_input_spec`, `load_state_spec`, `backward3_spec`, and `meet_spec` -/

open circuit.keccak800.qs_input.closure.Insts in
/-- `circuit.keccak800.qs_input` assembles an 800-bit degree-1 input state, reading witness bits
at byte positions with `map[k] ≥ 0` and constant bits from `pub` where `map[k] < 0`. -/
theorem qs_input_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (pub : Aeneas.Std.Array Std.U8 100#usize) (map : Aeneas.Std.Array Std.I32 100#usize)
    (hmap : ∀ (k : ℕ) (hk : k < 100),
      let w := map.val[k]'(by have := map.property; change map.val.length = 100 at this; omega)
      0 ≤ w.val → 8 * w.val.toNat + 8 ≤ S.witLen ∧ 8 * w.val.toNat + 7 ≤ Usize.max) :
    ∃ out, circuit.keccak800.qs_input inst q pub map = .ok out ∧
      ∃ hlen : out.val.length = 800,
        ∀ (i : ℕ) (hi : i < 800),
          let w := map.val[i / 8]'(by
            have := map.property; change map.val.length = 100 at this; omega)
          let b := pub.val[i / 8]'(by
            have := pub.property; change pub.val.length = 100 at this; omega)
          S.bitVal (out.val[i]'(by omega)) =
            if 0 ≤ w.val then S.wit q (8 * w.val.toNat + i % 8)
            else boolToRing F (b.val.testBit (i % 8)) := by
  have hmap_len : map.val.length = 100 := map.property
  have hpub_len : pub.val.length = 100 := pub.property
  obtain ⟨out, hout, hlen, hP⟩ := range_map_collect_spec
    (circuit.keccak800.qs_input.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQsBitClause0_Mac1 inst)
    (map, q, pub) 800#usize
    (fun j t => ∀ hj : j < 800,
      let w := map.val[j / 8]'(by omega)
      let b := pub.val[j / 8]'(by omega)
      S.bitVal t = if 0 ≤ w.val then S.wit q (8 * w.val.toNat + j % 8)
        else boolToRing F (b.val.testBit (j % 8)))
    (fun k hk => by
      have hk' : k.val < 800 := hk
      obtain ⟨bi, hbi, hbiv⟩ := usize_div_ok k (y := 8#usize) (by decide)
      have hbi_eq : bi.val = k.val / 8 := hbiv
      have hw_idx := array_index_ok map bi (by omega)
      let w := map.val[bi.val]'(by omega)
      by_cases hge : 0 ≤ w.val
      · have hw_eq : w = map.val[k.val / 8]'(by omega) := by simp only [w, hbi_eq]
        have ⟨hwit, hbound⟩ := hmap (k.val / 8) (by omega) (by rwa [← hw_eq])
        rw [← hw_eq] at hwit hbound
        have hcast : (IScalar.hcast .Usize w).val = w.val.toNat := by
          rw [IScalar.hcast_val_eq]
          have hw_lt : w.val < (2 : ℤ) ^ UScalarTy.Usize.numBits := by
            have h1 : w.val < 2 ^ 31 := w.hmax
            have h2 : (2 : ℤ) ^ 31 ≤ (2 : ℤ) ^ UScalarTy.Usize.numBits :=
              pow_le_pow_right₀ (by decide) (by have := usize_numBits_ge; omega)
            omega
          rw [Int.emod_eq_of_lt hge hw_lt]
        obtain ⟨i3, hi3, hi3v⟩ := usize_mul_ok (x := 8#usize) (y := IScalar.hcast .Usize w)
          (by change 8 * (IScalar.hcast .Usize w).val ≤ _; rw [hcast]; omega)
        have hi3_eq : i3.val = 8 * w.val.toNat := by
          change i3.val = 8 * (IScalar.hcast .Usize w).val at hi3v; rw [hi3v, hcast]
        obtain ⟨i4, hi4, hi4v⟩ := usize_rem_ok k (y := 8#usize) (by decide)
        have hi4_eq : i4.val = k.val % 8 := hi4v
        obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := i3) (y := i4) (by omega)
        obtain ⟨qb, hqb, hqbv⟩ := S.witness_bit_spec hq (i := i5) (by omega)
        refine ⟨qb, ?_, fun _ => ?_⟩
        · dsimp only [w] at hge hi3
          simp [CoreOpsFunctionFnMutTupleUsizeQsBitClause0_Mac1.call_mut,
            hbi, hw_idx, hge, lift, hi3, hi4, hi5, hqb]
        · dsimp only
          rw [← hw_eq, ite_eq_left hge, hqbv, hi5v, hi3_eq, hi4_eq]
      · have hb_idx := array_index_ok pub bi (by omega)
        let pb := pub.val[bi.val]'(by omega)
        obtain ⟨i3, hi3, hi3v⟩ := usize_rem_ok k (y := 8#usize) (by decide)
        have hi3_eq : i3.val = k.val % 8 := hi3v
        obtain ⟨sh, hsh, hshv, _⟩ := spec_elim (UScalar.ShiftRight_spec pb i3
          (by change i3.val < 8; omega))
        obtain ⟨qb, hqb, hqbv⟩ := S.bit_const_spec (D := 1#usize)
          (b := decide (sh &&& 1#u8 = 1#u8)) hq
        refine ⟨qb, ?_, fun _ => ?_⟩
        · dsimp only [w, pb] at hge hsh
          simp [CoreOpsFunctionFnMutTupleUsizeQsBitClause0_Mac1.call_mut,
            hbi, hw_idx, hge, hb_idx, hi3, hsh, lift, hqb]
        · dsimp only
          have hw_eq : map.val[k.val / 8]'(by omega) = w := by simp only [w, hbi_eq]
          have hpb_eq : pub.val[k.val / 8]'(by omega) = pb := by simp only [pb, hbi_eq]
          rw [hw_eq, hpb_eq, ite_eq_right hge, hqbv]
          congr 1
          apply Bool.eq_iff_iff.mpr
          rw [decide_eq_true_eq, u8_shr_and_one_iff pb i3 sh hshv, hi3_eq])
  have hlen' : out.val.length = 800 := hlen
  refine ⟨out, ?_, hlen', fun i hi => hP i (by omega) hi⟩
  unfold circuit.keccak800.qs_input
  rw [circuit.keccak800.STATE_BITS.eq_1]
  exact hout

open circuit.keccak800.load_state.closure.Insts in
/-- `circuit.keccak800.load_state` loads 800 consecutive degree-1 witness bits starting at
`bit_off` into a `Vec` representing `witToKState (S.wit q) bit_off.val`. -/
theorem load_state_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (bit_off : Std.Usize) (hwit : bit_off.val + 800 ≤ S.witLen)
    (hbound : bit_off.val + 799 ≤ Usize.max) :
    ∃ out, circuit.keccak800.load_state inst q bit_off = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState S.bitVal out.val hlen = witToKState (S.wit q) bit_off.val := by
  obtain ⟨out, hout, hlen, hP⟩ := range_map_collect_spec
    (circuit.keccak800.load_state.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQsBitClause0_Mac1
      inst)
    (q, bit_off) 800#usize
    (fun j t => S.bitVal t = S.wit q (bit_off.val + j))
    (fun k hk => by
      have hk' : k.val < 800 := hk
      obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok (x := bit_off) (y := k) (by omega)
      obtain ⟨qb, hqb, hqbv⟩ := S.witness_bit_spec hq (i := i1) (by omega)
      refine ⟨qb, ?_, by rw [hqbv, hi1v]⟩
      simp [CoreOpsFunctionFnMutTupleUsizeQsBitClause0_Mac1.call_mut, hi1, hqb])
  have hlen' : out.val.length = 800 := hlen
  refine ⟨out, ?_, hlen', ?_⟩
  · unfold circuit.keccak800.load_state
    rw [circuit.keccak800.STATE_BITS.eq_1]
    exact hout
  · funext x y z
    exact hP (keccakIdx x y z).val (by have := (keccakIdx x y z).isLt; omega)

open circuit.keccak800.backward2.closure.Insts in
/-- `circuit.keccak800.backward2` at any `end` with `2 ≤ end.val ≤ 12` computes
`Keccak800Mitm.backward2At keccakRC` (degree-9 two-round backward evaluation). -/
theorem backward2_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
    (next : Slice (voleith.qs.QsBit Mac 1#usize)) (hnext : next.val.length = 800)
    (rEnd : Std.Usize) (hrLo : 2 ≤ rEnd.val) (hrHi : rEnd.val ≤ 12) :
    ∃ out, circuit.keccak800.backward2 inst q next rEnd = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState S.bitVal out.val hlen =
          backward2At (keccakRC ⟨rEnd.val - 2, by omega⟩) (keccakRC ⟨rEnd.val - 1, by omega⟩)
            (listToKState S.bitVal next.val hnext) := by
  obtain ⟨r1, hr1, hr1v⟩ := usize_sub_ok (x := rEnd) (y := 1#usize) (by change 1 ≤ rEnd.val; omega)
  have hr1' : r1.val = rEnd.val - 1 := hr1v
  obtain ⟨b1, hb1, hb1_len, hb1_eq⟩ := iota_chi_inverse_spec S hq hclone 2#usize 3#usize
    (by decide) (by decide) next hnext r1 (by omega)
  have hs_len : (alloc.vec.Vec.deref b1).val.length = 800 := by rw [vec_deref_val]; exact hb1_len
  obtain ⟨b11, hb11, hb11_len, hb11_eq⟩ := theta_rho_pi_inverse_spec
    (voleith.qs.QsBit.Insts.CoreMarkerCopy 3#usize inst.coremarkerCopyInst)
    (CoreOpsFunctionFnPairShared3QsBitClause0_Mac3Shared4QsBitClause0_Mac3QsBitClause0_Mac3 inst)
    (alloc.vec.Vec.deref b1) q S.bitVal hs_len
    (qsBit_clone_ok _ hclone) (fun u v => S.bit_add_spec u v hq)
  obtain ⟨r2, hr2, hr2v⟩ := usize_sub_ok (x := rEnd) (y := 2#usize) (by change 2 ≤ rEnd.val; omega)
  have hr2' : r2.val = rEnd.val - 2 := hr2v
  have hs1_len : (alloc.vec.Vec.deref b11).val.length = 800 := by rw [vec_deref_val]; exact hb11_len
  obtain ⟨out, hout, hout_len, hout_eq⟩ := iota_chi_inverse_spec S hq hclone 6#usize 9#usize
    (by decide) (by decide) (alloc.vec.Vec.deref b11) hs1_len r2 (by omega)
  refine ⟨out, ?_, hout_len, ?_⟩
  · unfold circuit.keccak800.backward2
    simp only [hr1, hb1, hb11, hr2, hout, bind_ok]
  · have hd1 : listToKState S.bitVal (alloc.vec.Vec.deref b1).val hs_len =
        listToKState S.bitVal b1.val hb1_len := by
      funext x y z; simp only [listToKState, vec_deref_val]
    have hd11 : listToKState S.bitVal (alloc.vec.Vec.deref b11).val hs1_len =
        listToKState S.bitVal b11.val hb11_len := by
      funext x y z; simp only [listToKState, vec_deref_val]
    rw [hout_eq, hd11, hb11_eq, hd1, hb1_eq]
    have h1 : (⟨r1.val, by omega⟩ : Fin 12) = ⟨rEnd.val - 1, by omega⟩ := Fin.ext hr1'
    have h2 : (⟨r2.val, by omega⟩ : Fin 12) = ⟨rEnd.val - 2, by omega⟩ := Fin.ext hr2'
    rw [h1, h2, backward2At_def]

open circuit.keccak800.backward3.closure.Insts in
/-- `circuit.keccak800.backward3` at `end = 7` computes `Keccak800Mitm.backward3 keccakRC`
(degree-27 backward evaluation of rounds 6, 5, and `χ⁻¹ ∘ ι` of round 4). -/
theorem backward3_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
    (next : Slice (voleith.qs.QsBit Mac 1#usize)) (hnext : next.val.length = 800) :
    ∃ out, circuit.keccak800.backward3 inst q next 7#usize = .ok out ∧
      ∃ hlen : out.val.length = 800,
        listToKState S.bitVal out.val hlen =
          backward3 keccakRC (listToKState S.bitVal next.val hnext) := by
  obtain ⟨b2, hb2, hb2_len, hb2_eq⟩ := backward2_spec S hq hclone next hnext 7#usize
    (by decide) (by decide)
  have hs_len : (alloc.vec.Vec.deref b2).val.length = 800 := by rw [vec_deref_val]; exact hb2_len
  obtain ⟨b21, hb21, hb21_len, hb21_eq⟩ := theta_rho_pi_inverse_spec
    (voleith.qs.QsBit.Insts.CoreMarkerCopy 9#usize inst.coremarkerCopyInst)
    (CoreOpsFunctionFnPairShared3QsBitClause0_Mac9Shared4QsBitClause0_Mac9QsBitClause0_Mac9 inst)
    (alloc.vec.Vec.deref b2) q S.bitVal hs_len
    (qsBit_clone_ok _ hclone) (fun u v => S.bit_add_spec u v hq)
  obtain ⟨r4, hr4, hr4v⟩ := usize_sub_ok (x := 7#usize) (y := 3#usize) (by decide)
  have hr4' : r4.val = 4 := hr4v
  have hs1_len : (alloc.vec.Vec.deref b21).val.length = 800 := by rw [vec_deref_val]; exact hb21_len
  obtain ⟨out, hout, hout_len, hout_eq⟩ := iota_chi_inverse_spec S hq hclone 18#usize 27#usize
    (by decide) (by decide) (alloc.vec.Vec.deref b21) hs1_len r4 (by omega)
  refine ⟨out, ?_, hout_len, ?_⟩
  · unfold circuit.keccak800.backward3
    simp only [hb2, hb21, hr4, hout, bind_ok]
  · have hd2 : listToKState S.bitVal (alloc.vec.Vec.deref b2).val hs_len =
        listToKState S.bitVal b2.val hb2_len := by
      funext x y z; simp only [listToKState, vec_deref_val]
    have hd21 : listToKState S.bitVal (alloc.vec.Vec.deref b21).val hs1_len =
        listToKState S.bitVal b21.val hb21_len := by
      funext x y z; simp only [listToKState, vec_deref_val]
    rw [hout_eq, hd21, hb21_eq, hd2, hb2_eq, backward3_def, backward2At_def]
    have h4 : (⟨r4.val, by omega⟩ : Fin 12) = 4 := Fin.ext hr4'
    have h5 : (⟨(7#usize).val - 2, by decide⟩ : Fin 12) = 5 := rfl
    have h6 : (⟨(7#usize).val - 1, by decide⟩ : Fin 12) = 6 := rfl
    rw [h4, h5, h6]

private lemma meet_loop_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F)
    {D B : Std.Usize} (hD : D.val ≤ B.val) (hdeg : B.val ≤ S.maxDeg)
    (sL : Slice (voleith.qs.QsBit Mac D)) (sB : Slice (voleith.qs.QsBit Mac B))
    (hL : sL.val.length = 800) (hB : sB.val.length = 800)
    (g : ℕ → F)
    (hg : ∀ (i : ℕ) (hi : i < 800),
      S.bitVal (sL.val[i]'(by omega)) + S.bitVal (sB.val[i]'(by omega)) = g i) :
    ∀ (k i : ℕ) (q : Q), 800 - i = k → i ≤ 800 → S.inv q →
      ∃ q', circuit.keccak800.meet_loop inst
          { fst := { slice := sL, i := i }, snd := { slice := sB, i := i } } q = .ok q' ∧
        S.inv q' ∧ S.wit q' = S.wit q ∧
        S.constraints q' = S.constraints q ++ (List.range' i k).map g := by
  intro k
  induction k with
  | zero =>
    intro i q hk hle hq
    have hge : ¬ i < sL.val.length := by omega
    have hdone : circuit.keccak800.meet_loop.body inst
        { fst := { slice := sL, i := i }, snd := { slice := sB, i := i } } q =
        .ok (.done q) := by
      simp [circuit.keccak800.meet_loop.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next, hge]
    unfold circuit.keccak800.meet_loop
    rw [loop_done _ _ _ hdone]
    exact ⟨q, rfl, hq, rfl, by simp [List.range']⟩
  | succ k ih =>
    intro i q hk hle hq
    have hi : i < 800 := by omega
    have hiL : i < sL.val.length := by omega
    have hiB : i < sB.val.length := by omega
    let l := sL[i]'hiL
    let b := sB[i]'hiB
    obtain ⟨qb, hqb, hqbv⟩ := S.bit_lift_spec B l hq hD
    obtain ⟨s, hs, hsv⟩ := S.bit_add_spec qb b hq
    obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec s hq
    obtain ⟨q1, hq1, hinv1, hwit1, hc1⟩ := S.add_constraint_spec v hq hdeg
    have hbody : circuit.keccak800.meet_loop.body inst
        { fst := { slice := sL, i := i }, snd := { slice := sB, i := i } } q =
        .ok (.cont (⟨⟨sL, i + 1⟩, ⟨sB, i + 1⟩⟩, q1)) := by
      have hnextL : core.slice.iter.IteratorSliceIter.next ⟨sL, i⟩ =
          .ok (some l, ⟨sL, i + 1⟩) := by
        unfold core.slice.iter.IteratorSliceIter.next
        exact dite_eq_left (by change i < sL.val.length; exact hiL)
      have hnextB : core.slice.iter.IteratorSliceIter.next ⟨sB, i⟩ =
          .ok (some b, ⟨sB, i + 1⟩) := by
        unfold core.slice.iter.IteratorSliceIter.next
        exact dite_eq_left (by change i < sB.val.length; exact hiB)
      have hzip :
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
            (core.iter.traits.iterator.IteratorSliceIter (voleith.qs.QsBit Mac D))
            (core.iter.traits.iterator.IteratorSliceIter (voleith.qs.QsBit Mac B))
            { fst := { slice := sL, i := i }, snd := { slice := sB, i := i } } =
          .ok (some (l, b), ⟨⟨sL, i + 1⟩, ⟨sB, i + 1⟩⟩) := by
        simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
          hnextL, hnextB]
      unfold circuit.keccak800.meet_loop.body
      rw [hzip, bind_ok]
      simp [hqb, hs, hv, hq1]
    unfold circuit.keccak800.meet_loop
    rw [loop_cont _ _ _ hbody]
    change ∃ q', circuit.keccak800.meet_loop inst _ q1 = .ok q' ∧ _
    obtain ⟨q', hq', hinv', hwit', hc'⟩ := ih (i + 1) q1 (by omega) (by omega) hinv1
    refine ⟨q', hq', hinv', hwit'.trans hwit1, ?_⟩
    have hl_eq : l = sL.val[i]'hiL := rfl
    have hb_eq : b = sB.val[i]'hiB := rfl
    rw [hc', hc1, hvv, hsv, hqbv, hl_eq, hb_eq, hg i hi, List.range'_succ, List.map_cons,
      List.append_assoc, List.singleton_append]

/-- `circuit.keccak800.meet` applies `thetaRhoPi` to `fwd` (degree `D ≤ B`), lifts to degree `B`,
and appends the 800 residual constraints `thetaRhoPi fwd + bwd` in `keccakIdx` order. -/
theorem meet_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    {D B : Std.Usize} (hD : D.val ≤ B.val) (hdeg : B.val ≤ S.maxDeg)
    (fwd : Slice (voleith.qs.QsBit Mac D)) (hfwd : fwd.val.length = 800)
    (bwd : Slice (voleith.qs.QsBit Mac B)) (hbwd : bwd.val.length = 800) :
    ∃ q', circuit.keccak800.meet inst q fwd bwd = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ List.ofFn (fun i : Fin 800 =>
        let p := keccakUnidx i
        thetaRhoPi (listToKState S.bitVal fwd.val hfwd) p.x p.y p.z +
          listToKState S.bitVal bwd.val hbwd p.x p.y p.z) := by
  obtain ⟨lin, hlin, hlin_len, hlin_eq⟩ := theta_rho_pi_spec
    (voleith.qs.QsBit.Insts.CoreMarkerCopy D inst.coremarkerCopyInst)
    (circuit.keccak800.meet.closure.Insts.CoreOpsFunctionFnPairShared4QsBitShared5QsBitQsBit
      D B inst)
    fwd q S.bitVal hfwd (fun u v => S.bit_add_spec u v hq)
  let sL := alloc.vec.Vec.deref lin
  have hsL_len : sL.val.length = 800 := by dsimp only [sL]; rw [vec_deref_val]; exact hlin_len
  let g : ℕ → F := fun i =>
    stateFlat (thetaRhoPi (listToKState S.bitVal fwd.val hfwd)) i +
      stateFlat (listToKState S.bitVal bwd.val hbwd) i
  have hsf_eq : ∀ (A : KState F) (i : ℕ) (hi : i < 800),
      stateFlat A i =
        A (keccakUnidx ⟨i, hi⟩).x (keccakUnidx ⟨i, hi⟩).y (keccakUnidx ⟨i, hi⟩).z := by
    intro A i hi; dsimp only [stateFlat, keccakUnidx]; congr 1; apply Fin.ext; dsimp only; omega
  obtain ⟨q', hq', hinv', hwit', hc'⟩ := meet_loop_spec S hD hdeg sL bwd hsL_len hbwd g
    (fun i hi => by
      dsimp only [g, sL]
      rw [hsf_eq _ i hi, hsf_eq _ i hi, ← hlin_eq,
        listToKState_unidx S.bitVal lin.val hlin_len i hi,
        listToKState_unidx S.bitVal bwd.val hbwd i hi]
      simp only [vec_deref_val])
    800 0 q rfl (by decide) hq
  refine ⟨q', ?_, hinv', hwit', ?_⟩
  · unfold circuit.keccak800.meet
    simp only [hlin, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok]
    exact hq'
  · rw [hc']
    refine congrArg (S.constraints q ++ ·) ?_
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range', List.length_ofFn]
    · intro i hi1 hi2
      simp only [List.length_map, List.length_range'] at hi1
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.zero_add,
        List.getElem_ofFn, g]
      rw [hsf_eq _ i hi1, hsf_eq _ i hi1]

/-! ### Full single-state `s7` circuit: `qs_keccak_spec` and `qs_keccak_iff` -/

private lemma listToKState_deref {T F : Type} (val : T → F) (v : alloc.vec.Vec T)
    (hv : v.val.length = 800) (hd : (alloc.vec.Vec.deref v).val.length = 800) :
    listToKState val (alloc.vec.Vec.deref v).val hd = listToKState val v.val hv := by
  funext x y z; simp only [listToKState, vec_deref_val]

/-- Algebraic refinement of `Small::qs_keccak` over any characteristic-2 commutative ring `F`:
loads the committed 800-bit state `s7` at bit offset `8 * wit_off`, appends the 800 degree-27
`meetResidual` constraints, and returns the first `n_out` bits of `forward5 keccakRC s7` as
degree-32 wires. -/
theorem qs_keccak_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q} (hq : S.inv q)
    (hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
    (hdeg : 27 ≤ S.maxDeg)
    (state : Slice (voleith.qs.QsBit Mac 1#usize)) (hstate : state.val.length = 800)
    (wit_off n_out : Std.Usize)
    (hwit : 8 * wit_off.val + 800 ≤ S.witLen)
    (hbound : 8 * wit_off.val + 799 ≤ Usize.max)
    (hnout : n_out.val ≤ 800) :
    let s0 := listToKState S.bitVal state.val hstate
    let s7 := witToKState (S.wit q) (8 * wit_off.val)
    ∃ out q',
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
        inst q state wit_off n_out = .ok (out, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ List.ofFn (fun i : Fin 800 =>
        let p := keccakUnidx i; meetResidual keccakRC s0 s7 p.x p.y p.z) ∧
      ∃ hlen : out.val.length = n_out.val,
        ∀ i : Fin n_out.val,
          S.bitVal (out.val[i.val]'(by omega)) = forward5Prefix keccakRC s7 hnout i := by
  dsimp only
  obtain ⟨boff, hboff, hboffv⟩ := usize_mul_ok (x := 8#usize) (y := wit_off)
    (by change 8 * wit_off.val ≤ _; omega)
  have hboff_eq : boff.val = 8 * wit_off.val := hboffv
  obtain ⟨vs7, hvs7, hvs7_len, hvs7_eq⟩ := load_state_spec S hq boff (by omega) (by omega)
  rw [hboff_eq] at hvs7_eq
  -- Forward 4 rounds (0..3)
  obtain ⟨f1, hf1, hf1_len, hf1_eq⟩ :=
    round_full_spec S hq 2#usize (by decide) state hstate 0#usize (by decide)
  have hsf1 : (alloc.vec.Vec.deref f1).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨f2, hf2, hf2_len, hf2_eq⟩ :=
    round_full_spec S hq 4#usize (by decide) (alloc.vec.Vec.deref f1) hsf1 1#usize (by decide)
  have hsf2 : (alloc.vec.Vec.deref f2).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨f3, hf3, hf3_len, hf3_eq⟩ :=
    round_full_spec S hq 8#usize (by decide) (alloc.vec.Vec.deref f2) hsf2 2#usize (by decide)
  have hsf3 : (alloc.vec.Vec.deref f3).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨f4, hf4, hf4_len, hf4_eq⟩ :=
    round_full_spec S hq 16#usize (by decide) (alloc.vec.Vec.deref f3) hsf3 3#usize (by decide)
  have hf4_spec : listToKState S.bitVal f4.val hf4_len =
      forward4 keccakRC (listToKState S.bitVal state.val hstate) := by
    rw [hf4_eq, listToKState_deref _ f3 hf3_len, hf3_eq, listToKState_deref _ f2 hf2_len,
      hf2_eq, listToKState_deref _ f1 hf1_len, hf1_eq, forward4_def]; rfl
  -- Backward 3 rounds (6, 5, 4) from s7
  have hseg :
      Slice.index_usize
        circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES
        0#usize = .ok 7#usize := by
    rw [circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES]
    exact slice_index_ok _ 0#usize (by simp)
  have hss7 : (alloc.vec.Vec.deref vs7).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨bwd, hbwd, hbwd_len, hbwd_eq⟩ :=
    backward3_spec S hq hclone (alloc.vec.Vec.deref vs7) hss7
  rw [listToKState_deref _ vs7 hvs7_len, hvs7_eq] at hbwd_eq
  -- Meet at degree 27
  have hsf4 : (alloc.vec.Vec.deref f4).val.length = 800 := by rwa [vec_deref_val]
  have hsbwd : (alloc.vec.Vec.deref bwd).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨q1, hq1, hinv1, hwit1, hc1⟩ :=
    meet_spec S hq (D := 16#usize) (B := 27#usize) (by decide) hdeg
      (alloc.vec.Vec.deref f4) hsf4 (alloc.vec.Vec.deref bwd) hsbwd
  -- Forward 5 rounds (7..11) from s7
  obtain ⟨g1, hg1, hg1_len, hg1_eq⟩ :=
    round_full_spec S hinv1 2#usize (by decide) (alloc.vec.Vec.deref vs7) hss7 7#usize (by decide)
  have hsg1 : (alloc.vec.Vec.deref g1).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨g2, hg2, hg2_len, hg2_eq⟩ :=
    round_full_spec S hinv1 4#usize (by decide) (alloc.vec.Vec.deref g1) hsg1 8#usize (by decide)
  have hsg2 : (alloc.vec.Vec.deref g2).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨g3, hg3, hg3_len, hg3_eq⟩ :=
    round_full_spec S hinv1 8#usize (by decide) (alloc.vec.Vec.deref g2) hsg2 9#usize (by decide)
  have hsg3 : (alloc.vec.Vec.deref g3).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨g4, hg4, hg4_len, hg4_eq⟩ :=
    round_full_spec S hinv1 16#usize (by decide) (alloc.vec.Vec.deref g3) hsg3 10#usize (by decide)
  have hsg4 : (alloc.vec.Vec.deref g4).val.length = 800 := by rwa [vec_deref_val]
  obtain ⟨out, hout, hout_len, hout_val⟩ :=
    round_spec S hinv1 32#usize (by decide) (alloc.vec.Vec.deref g4) hsg4 11#usize (by decide)
      n_out hnout
  refine ⟨out, q1, ?_, hinv1, hwit1, ?_, hout_len, fun i => ?_⟩
  · unfold circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
    simp only [circuit.keccak800.STATE_BITS.eq_1, hboff, hvs7, hf1, hf2, hf3, hf4,
      hseg, hbwd, hq1, hg1, hg2, hg3, hg4, hout, bind_ok]
  · rw [hc1, listToKState_deref _ f4 hf4_len, hf4_spec,
      listToKState_deref _ bwd hbwd_len, hbwd_eq]
    exact congrArg (S.constraints q ++ ·) (congrArg List.ofFn (funext fun i => by
      dsimp only; rw [meetResidual_apply]))
  · rw [hout_val i.val i.isLt, listToKState_deref _ g4 hg4_len, hg4_eq,
      listToKState_deref _ g3 hg3_len, hg3_eq, listToKState_deref _ g2 hg2_len, hg2_eq,
      listToKState_deref _ g1 hg1_len, hg1_eq, listToKState_deref _ vs7 hvs7_len, hvs7_eq]
    dsimp only [forward5Prefix]
    rw [forward5_def]; rfl

/-- Exact `ZMod 2` soundness and completeness of `Small::qs_keccak`: the 800 newly emitted
constraints all vanish iff the committed witness state `s7` equals
`middle3 keccakRC (forward4 keccakRC s0)`, in which case every output wire `i < n_out` equals
bit `i` of `keccakP800 keccakRC s0`. -/
theorem qs_keccak_iff {Q Mac : Type}
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst (ZMod 2)) {q : Q} (hq : S.inv q)
    (hclone : ∀ m : Mac, inst.coremarkerCopyInst.cloneInst.clone m = .ok m)
    (hdeg : 32 ≤ S.maxDeg)
    (state : Slice (voleith.qs.QsBit Mac 1#usize)) (hstate : state.val.length = 800)
    (wit_off n_out : Std.Usize)
    (hwit : 8 * wit_off.val + 800 ≤ S.witLen)
    (hbound : 8 * wit_off.val + 799 ≤ Usize.max)
    (hnout : n_out.val ≤ 800) :
    let s0 := listToKState S.bitVal state.val hstate
    let s7 := witToKState (S.wit q) (8 * wit_off.val)
    ∃ (out : alloc.vec.Vec (voleith.qs.QsBit Mac 32#usize)) (q' : Q) (newC : List (ZMod 2)),
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
        inst q state wit_off n_out = .ok (out, q') ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ newC ∧
      newC.length = 800 ∧
      ∃ hlen : out.val.length = n_out.val,
        ((∀ c ∈ newC, c = 0) ↔ s7 = middle3 keccakRC (forward4 keccakRC s0)) ∧
        ((∀ c ∈ newC, c = 0) → ∀ (i : ℕ) (hi : i < n_out.val),
          let p := keccakUnidx ⟨i, hi.trans_le hnout⟩
          S.bitVal (out.val[i]'(by omega)) = keccakP800 keccakRC s0 p.x p.y p.z) := by
  dsimp only
  let s0 := listToKState S.bitVal state.val hstate
  let s7 := witToKState (S.wit q) (8 * wit_off.val)
  obtain ⟨out, q', hok, hinv', hwit', hc', hlen, hout⟩ :=
    qs_keccak_spec S hq hclone (by omega) state hstate wit_off n_out hwit hbound hnout
  let newC : List (ZMod 2) := List.ofFn (fun i : Fin 800 =>
    let p := keccakUnidx i; meetResidual keccakRC s0 s7 p.x p.y p.z)
  have hiff : (∀ c ∈ newC, c = 0) ↔ s7 = middle3 keccakRC (forward4 keccakRC s0) := by
    rw [← meetConstraint_iff_s7_eq keccakRC s0 s7]
    constructor
    · intro h x y z
      have hm := h (meetResidual keccakRC s0 s7 x y z) (by
        rw [List.mem_ofFn]
        refine ⟨keccakIdx x y z, ?_⟩
        have hinv : keccakUnidx (keccakIdx x y z) = ⟨x, y, z⟩ :=
          keccakIdxEquiv.left_inv ⟨x, y, z⟩
        simp only [hinv])
      exact hm
    · intro h c hc
      rw [List.mem_ofFn] at hc
      rcases hc with ⟨i, rfl⟩
      exact h _ _ _
  refine ⟨out, q', newC, hok, hinv', hwit', hc', List.length_ofFn, hlen, hiff, fun hzero i hi => ?_⟩
  have hs7 : s7 = middle3 keccakRC (forward4 keccakRC s0) := hiff.mp hzero
  have hi_eq := hout ⟨i, hi⟩
  dsimp only [forward5Prefix] at hi_eq
  dsimp only [s7, s0] at hs7
  rw [hi_eq, hs7, ← keccakP800_def]

/-! ### `qs_byte` refinement (`GF(256) ↪ GF(2^128)` byte packing) -/

/-- `circuit.keccak800.qs_byte` extracts bits `8*k .. 8*k+7` of `state` and combines them into
`∑ j : Fin 8, bitVal state[8*k+j] * embedBasis j` over any `QsFieldSemantics` backend. -/
theorem qs_byte_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    [Algebra Cslib.Crypto.AnonymousToken.Circuits.UovRlc.GF128 F]
    {inst : voleith.qs.Qs Q Mac} (S : QsFieldSemantics inst F) {q : Q} (hq : S.inv q)
    {D : Std.Usize} (state : Slice (voleith.qs.QsBit Mac D)) (k : Std.Usize)
    (hk : 8 * k.val + 8 ≤ state.val.length) :
    ∃ v, circuit.keccak800.qs_byte inst q state k = .ok v ∧
      S.valVal v = ∑ j : Fin 8,
        S.bitVal (state.val[8 * k.val + j.val]'(by omega)) *
          algebraMap Cslib.Crypto.AnonymousToken.Circuits.UovRlc.GF128 F
            (Cslib.Crypto.AnonymousToken.Circuits.UovRlc.embedBasis j) := by
  have hmax : 8 * k.val + 7 ≤ Usize.max := by
    have := state.property; omega
  obtain ⟨bits, hbits, hbits_el⟩ := from_fn_stateless_spec (n := 8#usize)
    (circuit.keccak800.qs_byte.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQsBit D inst)
    ((state, k) : circuit.keccak800.qs_byte.closure Q Mac D)
    (fun j b => ∀ hj : j < 8, b = state.val[8 * k.val + j]'(by omega))
    (fun i hi => by
      have hi8 : i.val < 8 := hi
      obtain ⟨m, hm, hmv⟩ := usize_mul_ok (x := 8#usize) (y := k) (by change 8 * k.val ≤ _; omega)
      have hmv' : m.val = 8 * k.val := hmv
      obtain ⟨idx, hidx, hidxv⟩ := usize_add_ok (x := m) (y := i) (by omega)
      have hidx_eq : idx.val = 8 * k.val + i.val := by omega
      have hget := slice_index_ok state idx (by omega)
      refine ⟨state.val[idx.val]'(by omega), ?_, fun _ => by congr 1⟩
      change (do
        let i1 ← 8#usize * k
        let i2 ← i1 + i
        let qb ← Slice.index_usize state i2
        Result.ok (qb, ((state, k) : circuit.keccak800.qs_byte.closure Q Mac D))) = _
      rw [hm, bind_tc_ok, hidx, bind_tc_ok, hget, bind_tc_ok]
      rfl)
  obtain ⟨v, hv, hvv⟩ := S.combine8_spec bits hq
  refine ⟨v, ?_, ?_⟩
  · unfold circuit.keccak800.qs_byte
    rw [hbits, bind_ok, hv]
  · rw [hvv]
    exact Finset.sum_congr rfl fun j _ => by rw [hbits_el j j.isLt]

/-! ### Non-vacuity witnesses (valid and corrupted `s7`) -/

private example :
    let zeroWire : voleith.qs.QsBit Unit 1#usize :=
      ⟨Aeneas.Std.Array.repeat 1#usize (), 0#128⟩
    let state : Slice (voleith.qs.QsBit Unit 1#usize) :=
      Slice.from (List.replicate 800 zeroWire) (by
        have := usize_max_ge; rw [List.length_replicate]; omega)
    let s0 : KState (ZMod 2) := listToKState (zmod2EvalQsSemantics 800 32).bitVal state.val (by
      rw [Slice.from_val, List.length_replicate])
    let s7Good := middle3 keccakRC (forward4 keccakRC s0)
    let goodBits : ℕ → Bool := fun i =>
      if hi : i < 800 then
        let p := keccakUnidx ⟨i, hi⟩; decide (s7Good p.x p.y p.z = 1)
      else false
    let badBits : ℕ → Bool := fun i => if i = 0 then !goodBits 0 else goodBits i
    (∃ out q',
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
        zmod2EvalQs ⟨goodBits, []⟩ state 0#usize 256#usize =
        .ok (out, q') ∧ (∀ c ∈ q'.log, c = 0) ∧ out.val.length = 256) ∧
    (∃ out q',
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.qs_keccak
        zmod2EvalQs ⟨badBits, []⟩ state 0#usize 256#usize =
        .ok (out, q') ∧ ¬ (∀ c ∈ q'.log, c = 0)) := by
  dsimp only
  let sem := zmod2EvalQsSemantics 800 32
  let zeroWire : voleith.qs.QsBit Unit 1#usize :=
    ⟨Aeneas.Std.Array.repeat 1#usize (), 0#128⟩
  let state : Slice (voleith.qs.QsBit Unit 1#usize) :=
    Slice.from (List.replicate 800 zeroWire) (by
      have := usize_max_ge; rw [List.length_replicate]; omega)
  have hstate : state.val.length = 800 := by
    change (Slice.from (List.replicate 800 zeroWire) _).val.length = 800
    rw [Slice.from_val, List.length_replicate]
  let s0 := listToKState sem.bitVal state.val hstate
  let s7Good := middle3 keccakRC (forward4 keccakRC s0)
  let goodBits : ℕ → Bool := fun i =>
    if hi : i < 800 then
      let p := keccakUnidx ⟨i, hi⟩; decide (s7Good p.x p.y p.z = 1)
    else false
  let badBits : ℕ → Bool := fun i => if i = 0 then !goodBits 0 else goodBits i
  have hbound : 8 * (0#usize).val + 799 ≤ Usize.max := by
    have := usize_max_ge; change 8 * 0 + 799 ≤ _; omega
  have hs7_good : witToKState (sem.wit ⟨goodBits, []⟩) (8 * (0#usize).val) = s7Good := by
    funext x y z
    simp only [witToKState, sem, zmod2EvalQsSemantics_wit, goodBits,
      show (0#usize).val = 0 from rfl, Nat.mul_zero, Nat.zero_add,
      (keccakIdx x y z).isLt, ↓reduceDIte, boolToRing]
    have hinv : keccakUnidx (keccakIdx x y z) = ⟨x, y, z⟩ := keccakIdxEquiv.left_inv ⟨x, y, z⟩
    change (if decide (s7Good (keccakUnidx (keccakIdx x y z)).x
        (keccakUnidx (keccakIdx x y z)).y (keccakUnidx (keccakIdx x y z)).z = 1) = true
      then (1 : ZMod 2) else 0) = s7Good x y z
    rw [hinv]
    generalize s7Good x y z = v
    fin_cases v <;> rfl
  constructor
  · obtain ⟨out, q', newC, hok, _, _, hc, _, hlen, hiff, _⟩ :=
      qs_keccak_iff sem (q := ⟨goodBits, []⟩) (by simp [sem]) zmod2EvalQs_clone (by simp [sem])
        state hstate 0#usize 256#usize (by simp [sem]) hbound (by decide)
    have hlog : q'.log = newC := by simpa [sem] using hc
    exact ⟨out, q', hok, hlog ▸ hiff.mpr hs7_good, hlen⟩
  · obtain ⟨out, q', newC, hok, _, _, hc, _, _, hiff, _⟩ :=
      qs_keccak_iff sem (q := ⟨badBits, []⟩) (by simp [sem]) zmod2EvalQs_clone (by simp [sem])
        state hstate 0#usize 256#usize (by simp [sem]) hbound (by decide)
    have hlog : q'.log = newC := by simpa [sem] using hc
    refine ⟨out, q', hok, fun hall => ?_⟩
    have hbad_eq := (hiff.mp (hlog ▸ hall)).trans hs7_good.symm
    have h000 := congrFun (congrFun (congrFun hbad_eq 0) 0) 0
    simp only [witToKState, sem, zmod2EvalQsSemantics_wit, show (0#usize).val = 0 from rfl,
      Nat.mul_zero, Nat.zero_add, keccakIdx, Fin.val_zero, badBits, ↓reduceIte, boolToRing] at h000
    cases hb : goodBits 0 <;> simp [hb] at h000

end VoleMoleRefinement
