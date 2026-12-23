/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import VoleMoleRefinement.Bridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm

/-!
# Refinement of plain `Keccak-p[800, 12]` (`VoleMoleRust` → `Keccak800Mitm`)

Proves that the Aeneas-extracted Rust functions in `vole_mole.circuit.keccak800`
(`RHO`, `RC`, `round800`, `keccak_p800_rounds`, `keccak_p800`, and
`encode_committed_states`) terminate without panic and exactly match the
FIPS 202 `Keccak-p[800, 12]` specification in
`CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.Keccak800Mitm`
and `CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.VoleMoleLayout
open Cslib.Crypto.AnonymousToken.Circuits.Keccak800Mitm
open vole_mole

/-! ### `WP.spec` / range-iterator helpers and `u32` / lane-array views -/

private lemma exists_ok_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ p ⦄) : ∃ x, m = .ok x ∧ p x := by
  refine Result.cases (motive := fun r => r ⦃ p ⦄ → ∃ x, r = .ok x ∧ p x) m ?_ ?_ ?_ h
  · intro r hr; exact ⟨r, rfl, (WP.spec_ok r).mp hr⟩
  · intro i k hk; exact ((WP.spec_vis i k).mp hk).elim
  · intro hd; exact (WP.spec_div.mp hd).elim

private lemma range_next_spec (iter : core.ops.range.Range Std.Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ o iter1 =>
      (o = none ∧ iter.end.val ≤ iter.start.val) ∨
      (o = some iter.start ∧ iter.start.val < iter.end.val ∧
        iter1.start.val = iter.start.val + 1 ∧ iter1.end = iter.end) ⦄ := by
  step as ⟨o, iter1, ho, hend⟩
  by_cases h : iter.start.val < iter.end.val
  · rw [ite_eq_left h] at ho; exact .inr ⟨ho.1, h, ho.2, hend⟩
  · rw [ite_eq_right h] at ho; exact .inl ⟨ho.1, by omega⟩

private lemma lane_idx_lt (a : Aeneas.Std.Array Std.U32 25#usize) (x y : Fin 5) :
    x.val + 5 * y.val < a.val.length := by
  have h : a.val.length = 25 := a.property; omega

/-- LSB-first `Bool` bit view of an Aeneas `u32` (matching `keccakRound`'s round-constant type). -/
@[expose] def u32ToBits (x : Std.U32) : Fin 32 → Bool :=
  fun z => x.val.testBit z.val

private def u32Bit (x : Std.U32) (z : Fin 32) : ZMod 2 :=
  if x.val.testBit z.val then 1 else 0

/-- View a 25-lane Aeneas `[u32; 25]` array as a `KState (ZMod 2)` with lane `(x, y)` at index
`x + 5 * y` and LSB-first bit index `z`. -/
@[expose] def lanesToKState (a : Aeneas.Std.Array Std.U32 25#usize) : KState (ZMod 2) :=
  fun x y z =>
    if (a.val[x.val + 5 * y.val]'(by
      have h : a.val.length = 25 := a.property; omega)).val.testBit z.val then 1 else 0

/-- Apply `n` consecutive `Keccak-p[800, 12]` rounds starting at round index `first`. -/
@[expose] def keccakRounds (rc : Fin 12 → Fin 32 → Bool) :
    (first n : ℕ) → first + n ≤ 12 → KState (ZMod 2) → KState (ZMod 2)
  | _, 0, _, s => s
  | first, n + 1, h, s =>
    keccakRounds rc (first + 1) n (by omega) (keccakRound (rc ⟨first, by omega⟩) s)

private lemma keccakRounds_congr (rc : Fin 12 → Fin 32 → Bool)
    {f1 f2 n1 n2 : ℕ} (hf : f1 = f2) (hn : n1 = n2)
    (h1 : f1 + n1 ≤ 12) (h2 : f2 + n2 ≤ 12) (s : KState (ZMod 2)) :
    keccakRounds rc f1 n1 h1 s = keccakRounds rc f2 n2 h2 s := by
  subst hf; subst hn; rfl

private lemma lanesToKState_apply (a : Aeneas.Std.Array Std.U32 25#usize)
    (x y : Fin 5) (z : Fin 32) :
    lanesToKState a x y z = u32Bit (a.val[x.val + 5 * y.val]'(lane_idx_lt a x y)) z := rfl

private lemma u32_testBit_eq_getElem (x : Std.U32) (z : Fin 32) :
    x.val.testBit z.val = x.bv[z.val]'z.isLt :=
  (BitVec.getElem_eq_testBit_toNat x.bv z.val z.isLt).symm

private lemma u32Bit_xor (a b : Std.U32) (z : Fin 32) :
    u32Bit (a ^^^ b) z = u32Bit a z + u32Bit b z := by
  simp only [u32Bit, u32_testBit_eq_getElem, UScalar.bv_xor, BitVec.getElem_xor]
  cases a.bv[z.val] <;> cases b.bv[z.val] <;> decide

private lemma u32Bit_and (a b : Std.U32) (z : Fin 32) :
    u32Bit (a &&& b) z = u32Bit a z * u32Bit b z := by
  simp only [u32Bit, u32_testBit_eq_getElem, UScalar.bv_and, BitVec.getElem_and]
  cases a.bv[z.val] <;> cases b.bv[z.val] <;> decide

private lemma u32Bit_not (a : Std.U32) (z : Fin 32) :
    u32Bit (~~~a) z = u32Bit a z + 1 := by
  simp only [u32Bit, u32_testBit_eq_getElem, UScalar.bv_not, BitVec.getElem_not]
  cases a.bv[z.val] <;> decide

private lemma u32Bit_rotate_left (a r : Std.U32) (z : Fin 32) :
    u32Bit (core.num.U32.rotate_left a r) z =
      u32Bit a (z - ⟨r.val % 32, Nat.mod_lt _ (by omega)⟩) := by
  simp only [u32Bit, u32_testBit_eq_getElem, core.num.U32.rotate_left, UScalar.rotate_left]
  have hrot := BitVec.getElem_rotateLeft (x := a.bv) (r := r.val) (i := z.val) z.isLt
  change (if (a.bv.rotateLeft r.val)[z.val] = true then (1 : ZMod 2) else 0) = _
  rw [hrot]
  have hrmod : r.val % 32 < 32 := Nat.mod_lt _ (by omega)
  have hsub : (z - (⟨r.val % 32, hrmod⟩ : Fin 32)).val = (32 - r.val % 32 + z.val) % 32 := rfl
  by_cases h' : z.val < r.val % 32
  · rw [dite_eq_left h']
    simp only [show 32 - r.val % 32 + z.val = (z - (⟨r.val % 32, hrmod⟩ : Fin 32)).val by
      rw [hsub]; omega]
  · rw [dite_eq_right h']
    simp only [show z.val - r.val % 32 = (z - (⟨r.val % 32, hrmod⟩ : Fin 32)).val by
      rw [hsub]; omega]

private lemma u32_size_eq : U32.size = 2 ^ 32 := by scalar_tac

/-! ### 1. `RHO` rotation-offset table refinement -/

private structure RhoAcc where
  grid : List (List ℕ)
  x : ℕ
  y : ℕ

private def rhoState : ℕ → RhoAcc
  | 0 => ⟨List.replicate 5 (List.replicate 5 0), 1, 0⟩
  | t + 1 =>
    let s := rhoState t
    let v := (t + 1) * (t + 2) / 2 % 32
    ⟨s.grid.set s.x ((s.grid.getD s.x []).set s.y v), s.y, (2 * s.x + 3 * s.y) % 5⟩

private lemma rhoState_24_eq (x y : Fin 5) :
    ((rhoState 24).grid.getD x.val []).getD y.val 0 = (rhoOffset x y).val := by
  revert x y; decide

private lemma rho_spec :
    circuit.keccak800.RHO ⦃ rho =>
      ∀ (x y : Fin 5),
        ((rho.val[x.val]'(x.isLt.trans_eq rho.property.symm)).val[y.val]'(
          y.isLt.trans_eq (rho.val[x.val]'(x.isLt.trans_eq rho.property.symm)).property.symm)).val =
        (rhoOffset x y).val ⦄ := by
  have hmap_spec : circuit.keccak800.RHO ⦃ rho =>
      rho.val.map (fun r => r.val.map UScalar.val) = (rhoState 24).grid ⦄ := by
    unfold circuit.keccak800.RHO circuit.keccak800.RHO_loop
    apply loop.spec_decr_nat
      (measure := fun (_, _, _, t) => 24 - t.val)
      (inv := fun (out, x, y, t) =>
        t.val ≤ 24 ∧ x.val < 5 ∧ y.val < 5 ∧
        RhoAcc.mk (out.val.map (fun r => r.val.map UScalar.val)) x.val y.val = rhoState t.val)
    · rintro ⟨out, x, y, t⟩ ⟨ht, hx, hy, hst⟩
      dsimp only at ht hx hy hst ⊢
      unfold circuit.keccak800.RHO_loop.body
      simp only [circuit.keccak800.W]
      by_cases hlt : t < 24#usize
      · simp only [hlt, ↓reduceIte]
        have htv : t.val < 24 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        have hmul : i.val * i1.val ≤ 24 * 25 :=
          Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨a, back, ha, hback⟩
        step as ⟨i5, hi5⟩
        step as ⟨a1, ha1⟩
        step as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨ny, hny⟩
        refine ⟨by omega, hy, by omega, ?_, by omega⟩
        rw [hi, rhoState, ← hst]
        simp only [RhoAcc.mk.injEq, hback, ha1, ha, hi5, Array.set_val_eq, List.map_set]
        refine ⟨?_, trivial, by omega⟩
        have hlen : x.val < out.val.length := by
          have h : out.val.length = 5 := out.property; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]
        simp only [Option.map_some, Option.getD_some]
        congr 2
        rw [UScalar.cast_val_eq]
        change i4.val % 2 ^ 32 = (t.val + 1) * (t.val + 2) / 2 % 32
        rw [hi4, hi3, hi2, hi, hi1, Nat.mod_eq_of_lt (by omega)]
      · simp only [hlt, ↓reduceIte, WP.spec_ok]
        have hteq : t.val = 24 := by scalar_tac
        rw [hteq] at hst
        exact congrArg RhoAcc.grid hst
    · refine ⟨by decide, by decide, by decide, ?_⟩
      simp only [Array.repeat_val, List.map_replicate]; rfl
  refine WP.spec_mono hmap_spec fun rho hmap x y => ?_
  have h := rhoState_24_eq x y
  rw [← hmap] at h
  have hx : x.val < rho.val.length := x.isLt.trans_eq rho.property.symm
  have hy : y.val < (rho.val[x.val]'hx).val.length :=
    y.isLt.trans_eq (rho.val[x.val]'hx).property.symm
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx,
    Option.map_some, Option.getD_some, List.getElem?_eq_getElem hy] using h

/-- `vole_mole.circuit.keccak800.RHO` succeeds and its `[x][y]` entry equals
`Keccak800Mitm.rhoOffset x y` for every `x y : Fin 5`. -/
theorem rho_eq :
    ∃ rho, circuit.keccak800.RHO = .ok rho ∧
      ∀ (x y : Fin 5),
        ((rho.val[x.val]'(x.isLt.trans_eq rho.property.symm)).val[y.val]'(
          y.isLt.trans_eq (rho.val[x.val]'(x.isLt.trans_eq rho.property.symm)).property.symm)).val =
        (rhoOffset x y).val :=
  exists_ok_of_spec rho_spec

/-! ### 2. `RC` round-constant table refinement -/

private def rcLfsrStep (r : ℕ) : ℕ :=
  let r1 := (r <<< 1) % 2 ^ 32
  let r8 := (r1 >>> 8) &&& 1
  let m := r8 ||| ((r8 <<< 4) % 2 ^ 32) ||| ((r8 <<< 5) % 2 ^ 32) ||| ((r8 <<< 6) % 2 ^ 32)
  (r1 ^^^ m) &&& 255

private def rcLfsrFrom : ℕ → ℕ → ℕ
  | 0, r => r
  | n + 1, r => rcLfsrStep (rcLfsrFrom n r)

private lemma rcLfsrFrom_add (a b r : ℕ) :
    rcLfsrFrom (a + b) r = rcLfsrFrom a (rcLfsrFrom b r) := by
  induction a with
  | zero => simp only [Nat.zero_add, rcLfsrFrom]
  | succ a ih => rw [Nat.succ_add, rcLfsrFrom, rcLfsrFrom, ih]

/-- LFSR state checkpoints at multiples `7 * k` (`k = 0..21`) so kernel evaluation stays shallow
(at most 7 LFSR steps per check). -/
private def rcAt7 : List ℕ :=
  [1, 128, 216, 26, 223, 9, 53, 79, 202, 112, 65, 236, 213, 205, 99, 171, 170, 42, 242, 232, 55, 62]

private lemma rcAt7_step (k : Fin 21) :
    rcLfsrFrom 7 (rcAt7.getD k.val 0) = rcAt7.getD (k.val + 1) 0 := by
  revert k; decide

private lemma rcLfsrFrom_mul7 : ∀ k, k < 22 → rcLfsrFrom (7 * k) 1 = rcAt7.getD k 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [show 7 * (k + 1) = 7 + 7 * k by omega, rcLfsrFrom_add, rcLfsrFrom_mul7 k (by omega)]
    exact rcAt7_step ⟨k, by omega⟩

private def rcBitNat (t : ℕ) : ℕ :=
  if t % 255 = 0 then 1 else rcLfsrFrom (t % 255) 1 &&& 1

private def rcWordAux (ir : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    rcWordAux ir j ||| ((rcBitNat (j + 7 * ir) <<< ((1 <<< j) % 2 ^ 32 - 1)) % 2 ^ 32)

private def rcWordFrom (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    rcWordFrom s j ||| (((rcLfsrFrom j s &&& 1) <<< ((1 <<< j) % 2 ^ 32 - 1)) % 2 ^ 32)

private lemma rcWordAux_eq_from (ir : ℕ) (hlo : 1 ≤ ir) (hhi : ir < 22) :
    ∀ j, j ≤ 6 → rcWordAux ir j = rcWordFrom (rcAt7.getD ir 0) j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [rcWordAux, rcWordFrom, rcWordAux_eq_from ir hlo hhi j (by omega), rcBitNat]
    have hmod : (j + 7 * ir) % 255 = j + 7 * ir := Nat.mod_eq_of_lt (by omega)
    have hne : (j + 7 * ir) % 255 ≠ 0 := by omega
    rw [ite_eq_right hne, hmod, rcLfsrFrom_add, rcLfsrFrom_mul7 ir hhi]

private lemma rcWordFrom_eq_keccakRCWords (r : Fin 12) :
    rcWordFrom (rcAt7.getD (10 + r.val) 0) 6 = keccakRCWords r := by
  revert r; decide

private lemma rcWordAux_eq_keccakRCWords (r : Fin 12) :
    rcWordAux (10 + r.val) 6 = keccakRCWords r := by
  rw [rcWordAux_eq_from (10 + r.val) (by omega) (by omega) 6 le_rfl]
  exact rcWordFrom_eq_keccakRCWords r

private lemma rc_bit_loop_spec (t : Std.Usize) :
    circuit.keccak800.rc_bit_loop t 1#u32 1#usize ⦃ r =>
      r.val = rcLfsrFrom (t.val % 255) 1 ⦄ := by
  unfold circuit.keccak800.rc_bit_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => t.val % 255 + 1 - i.val)
    (inv := fun (r, i) =>
      1 ≤ i.val ∧ i.val ≤ t.val % 255 + 1 ∧ r.val = rcLfsrFrom (i.val - 1) 1)
  · rintro ⟨r, i⟩ ⟨hi1, hi2, hr⟩
    dsimp only at hi1 hi2 hr ⊢
    unfold circuit.keccak800.rc_bit_loop.body
    step as ⟨i1, hi1_eq⟩
    by_cases hle : i ≤ i1
    · simp only [hle, ↓reduceIte]
      have hile : i.val ≤ t.val % 255 := by scalar_tac
      step*
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [show i9.val - 1 = (i.val - 1) + 1 by omega, rcLfsrFrom, ← hr]
      simp only [r3_post, r2_post, i8_post, i6_post, i4_post, i7_post, i5_post, i3_post,
        r8_post, i2_post, r1_post, UScalar.val_and, UScalar.val_xor, UScalar.val_or,
        u32_size_eq, rcLfsrStep]
      rfl
    · simp only [hle, ↓reduceIte, WP.spec_ok]
      have hieq : i.val = t.val % 255 + 1 := by scalar_tac
      simpa only [hieq, Nat.add_sub_cancel] using hr
  · exact ⟨by decide, by change 1 ≤ t.val % 255 + 1; omega, rfl⟩

private lemma rc_bit_spec (t : Std.Usize) :
    circuit.keccak800.rc_bit t ⦃ b => b.val = rcBitNat t.val ⦄ := by
  unfold circuit.keccak800.rc_bit
  step as ⟨i, hi⟩
  by_cases hz : i = 0#usize
  · simp only [hz, ↓reduceIte, WP.spec_ok, rcBitNat]
    have h0 : t.val % 255 = 0 := by
      have : i.val = 0 := by rw [hz]; rfl
      omega
    simp only [h0, ↓reduceIte]; rfl
  · simp only [hz, ↓reduceIte]
    have hne : t.val % 255 ≠ 0 := fun h0 =>
      hz (UScalar.eq_of_val_eq (by rw [hi, h0]; rfl))
    step with rc_bit_loop_spec t as ⟨r, hr⟩
    simp only [rcBitNat, hne, ↓reduceIte, UScalar.val_and, hr]; rfl

private lemma one_shl_bounds (j : ℕ) (hj : j ≤ 5) :
    1 ≤ (1 <<< j) % 2 ^ 32 ∧ (1 <<< j) % 2 ^ 32 ≤ 32 := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma rc_inner_spec (ir : Std.Usize) (hir : ir.val < 22) :
    circuit.keccak800.RC_loop0_loop0 ir 0#u32 0#usize ⦃ rc =>
      rc.val = rcWordAux ir.val 6 ⦄ := by
  unfold circuit.keccak800.RC_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, j) => 6 - j.val)
    (inv := fun (rc, j) => j.val ≤ 6 ∧ rc.val = rcWordAux ir.val j.val)
  · rintro ⟨rc, j⟩ ⟨hj, hrc⟩
    dsimp only at hj hrc ⊢
    unfold circuit.keccak800.RC_loop0_loop0.body
    by_cases hle : j ≤ 5#usize
    · simp only [hle, ↓reduceIte]
      have hjv : j.val ≤ 5 := by scalar_tac
      have hbnd := one_shl_bounds j.val hjv
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step with rc_bit_spec i1 as ⟨i2, hi2⟩
      step as ⟨i3, hi3, _⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, _⟩
      step as ⟨rc1, hrc1, _⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1, rcWordAux, ← hrc, hrc1, UScalar.val_or, hi5, hi4, hi3, hi2, hi1, hi]
      simp only [u32_size_eq]
    · simp only [hle, ↓reduceIte, WP.spec_ok]
      have hjeq : j.val = 6 := by scalar_tac
      rwa [hjeq] at hrc
  · exact ⟨by decide, rfl⟩

private lemma rc_spec :
    circuit.keccak800.RC ⦃ rc =>
      ∀ (r : Fin 12),
        (rc.val[r.val]'(r.isLt.trans_eq rc.property.symm)).val = keccakRCWords r ∧
        u32ToBits (rc.val[r.val]'(r.isLt.trans_eq rc.property.symm)) = keccakRC r ⦄ := by
  unfold circuit.keccak800.RC circuit.keccak800.RC_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 12 - i.val)
    (inv := fun (out, i) =>
      i.val ≤ 12 ∧
      ∀ (k : Fin 12), k.val < i.val →
        (out.val[k.val]'(k.isLt.trans_eq out.property.symm)).val = rcWordAux (10 + k.val) 6)
  · rintro ⟨out, i⟩ ⟨hi, hinv⟩
    dsimp only at hi hinv ⊢
    unfold circuit.keccak800.RC_loop0.body
    by_cases hlt : i < 12#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 12 := by scalar_tac
      step as ⟨ir, hir⟩
      step with rc_inner_spec ir (by omega) as ⟨rc, hrc⟩
      step as ⟨a, ha⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      simp only [ha, Array.set_val_eq]
      by_cases hki : k.val = i.val
      · simp only [hki, List.getElem_set_self]; rwa [hir] at hrc
      · rw [List.getElem_set_ne (Ne.symm hki)]; exact hinv k (by omega)
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hieq : i.val = 12 := by scalar_tac
      intro r
      have hw : (out.val[r.val]'(r.isLt.trans_eq out.property.symm)).val = keccakRCWords r := by
        rw [hinv r (by omega), rcWordAux_eq_keccakRCWords]
      exact ⟨hw, funext fun z => by simp only [u32ToBits, keccakRC, hw]⟩
  · exact ⟨by decide, fun _ hk => by change _ < 0 at hk; omega⟩

/-- `vole_mole.circuit.keccak800.RC` succeeds and all 12 `u32` round constants match
`Keccak800Mitm.keccakRCWords` and `Keccak800Mitm.keccakRC` bit-for-bit. -/
theorem rc_eq :
    ∃ rc, circuit.keccak800.RC = .ok rc ∧
      ∀ (r : Fin 12),
        (rc.val[r.val]'(r.isLt.trans_eq rc.property.symm)).val = keccakRCWords r ∧
        u32ToBits (rc.val[r.val]'(r.isLt.trans_eq rc.property.symm)) = keccakRC r :=
  exists_ok_of_spec rc_spec

/-! ### 3. Single-round `round800` refinement -/

private def colXor (a : Aeneas.Std.Array Std.U32 25#usize) (x : Fin 5) : Std.U32 :=
  a.val[x.val]'(by have h : a.val.length = 25 := a.property; omega) ^^^
  a.val[x.val + 5]'(by have h : a.val.length = 25 := a.property; omega) ^^^
  a.val[x.val + 10]'(by have h : a.val.length = 25 := a.property; omega) ^^^
  a.val[x.val + 15]'(by have h : a.val.length = 25 := a.property; omega) ^^^
  a.val[x.val + 20]'(by have h : a.val.length = 25 := a.property; omega)

private lemma u32Bit_colXor (a : Aeneas.Std.Array Std.U32 25#usize) (x : Fin 5) (z : Fin 32) :
    u32Bit (colXor a x) z =
      lanesToKState a x 0 z + lanesToKState a x 1 z + lanesToKState a x 2 z +
      lanesToKState a x 3 z + lanesToKState a x 4 z := by
  simp only [colXor, u32Bit_xor, lanesToKState_apply]; rfl

private lemma round800_loop0_spec (a : Aeneas.Std.Array Std.U32 25#usize)
    (c0 : Aeneas.Std.Array Std.U32 5#usize) :
    circuit.keccak800.round800_loop0 { start := 0#usize, «end» := 5#usize } a c0 ⦃ c =>
      ∀ x : Fin 5, c.val[x.val]'(x.isLt.trans_eq c.property.symm) = colXor a x ⦄ := by
  unfold circuit.keccak800.round800_loop0
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, c) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ x : Fin 5, x.val < iter.start.val →
        c.val[x.val]'(x.isLt.trans_eq c.property.symm) = colXor a x)
  · rintro ⟨iter, c⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop0.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      exact fun k => hinv k (by omega)
    · have hxlt : iter.start.val < 5 := by rwa [hend] at hlt
      step*
      refine ⟨hend1.trans hend, by omega, fun k hk => ?_, by omega⟩
      simp only [a1_post, Array.set_val_eq]
      by_cases hkx : k.val = iter.start.val
      · simp only [hkx, List.getElem_set_self]
        apply UScalar.eq_of_val_eq
        simp only [colXor, hkx, i12_post, i9_post, i6_post, i3_post, UScalar.val_xor,
          i_post, i2_post, i5_post, i8_post, i11_post, i1_post, i4_post, i7_post, i10_post]
      · rw [List.getElem_set_ne (Ne.symm hkx)]; exact hinv k (by omega)
  · exact ⟨rfl, by decide, fun _ hk => by change _ < 0 at hk; omega⟩

private lemma round800_loop1_loop0_spec (a0 : Aeneas.Std.Array Std.U32 25#usize)
    (x : Std.Usize) (hx : x.val < 5) (d : Std.U32) :
    circuit.keccak800.round800_loop1_loop0 { start := 0#usize, «end» := 5#usize } a0 x d ⦃ a =>
      ∀ (x' y' : Fin 5),
        a.val[x'.val + 5 * y'.val]'(lane_idx_lt a x' y') =
          if x'.val = x.val then a0.val[x'.val + 5 * y'.val]'(lane_idx_lt a0 x' y') ^^^ d
          else a0.val[x'.val + 5 * y'.val]'(lane_idx_lt a0 x' y') ⦄ := by
  unfold circuit.keccak800.round800_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, a) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5),
        a.val[x'.val + 5 * y'.val]'(lane_idx_lt a x' y') =
          if x'.val = x.val ∧ y'.val < iter.start.val then
            a0.val[x'.val + 5 * y'.val]'(lane_idx_lt a0 x' y') ^^^ d
          else a0.val[x'.val + 5 * y'.val]'(lane_idx_lt a0 x' y'))
  · rintro ⟨iter, a⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop1_loop0.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      intro x' y'; rw [hinv x' y']
      by_cases hxe : x'.val = x.val
      · rw [ite_eq_left ⟨hxe, by omega⟩, ite_eq_left hxe]
      · rw [ite_eq_right (by omega), ite_eq_right hxe]
    · have hylt : iter.start.val < 5 := by rwa [hend] at hlt
      step*
      refine ⟨hend1.trans hend, by omega, fun x' y' => ?_, by omega⟩
      simp only [a1_post, Array.set_val_eq, i1_post, i_post]
      by_cases heq : x'.val + 5 * y'.val = x.val + 5 * iter.start.val
      · simp only [← heq, List.getElem_set_self]
        rw [ite_eq_left (by omega : x'.val = x.val ∧ y'.val < iter1.start.val)]
        have hold := hinv x' y'
        rw [ite_eq_right (by omega : ¬(x'.val = x.val ∧ y'.val < iter.start.val))] at hold
        apply UScalar.eq_of_val_eq
        simp only [i3_post, i2_post, i1_post, i_post, ← heq, hold]
      · rw [List.getElem_set_ne (Ne.symm heq), hinv x' y']
        by_cases hc : x'.val = x.val ∧ y'.val < iter.start.val
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · exact ⟨rfl, by decide, fun x' y' => by rw [ite_eq_right (by change ¬(_ ∧ y'.val < 0); omega)]⟩

private lemma round800_loop1_spec (a0 : Aeneas.Std.Array Std.U32 25#usize)
    (c : Aeneas.Std.Array Std.U32 5#usize)
    (hc : ∀ x : Fin 5, c.val[x.val]'(x.isLt.trans_eq c.property.symm) = colXor a0 x) :
    circuit.keccak800.round800_loop1 { start := 0#usize, «end» := 5#usize } a0 c ⦃ a1 =>
      lanesToKState a1 = theta (lanesToKState a0) ⦄ := by
  unfold circuit.keccak800.round800_loop1
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, a) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5) (z : Fin 32),
        lanesToKState a x' y' z =
          if x'.val < iter.start.val then theta (lanesToKState a0) x' y' z
          else lanesToKState a0 x' y' z)
  · rintro ⟨iter, a⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop1.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      funext x' y' z; rw [hinv x' y' z, ite_eq_left (by omega)]
    · have hxlt : iter.start.val < 5 := by rwa [hend] at hlt
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨d, hd, _⟩
      step with round800_loop1_loop0_spec a iter.start hxlt d as ⟨a1, ha1⟩
      refine ⟨hend1.trans hend, by omega, fun x' y' z => ?_, by omega⟩
      rw [lanesToKState_apply, ha1 x' y']
      by_cases hxe : x'.val = iter.start.val
      · rw [ite_eq_left hxe, ite_eq_left (by omega : x'.val < iter1.start.val)]
        rw [u32Bit_xor, ← lanesToKState_apply, hinv x' y' z,
          ite_eq_right (by omega : ¬x'.val < iter.start.val)]
        have hdeq : d = i2 ^^^ i6 := UScalar.eq_of_val_eq hd
        rw [theta_apply, colParity_apply, colParity_apply, hdeq, u32Bit_xor, hi6,
          u32Bit_rotate_left, hi2, hi5]
        have hm1 : i1.val = (x' - 1).val := by change i1.val = (5 - 1 + x'.val) % 5; omega
        have hp1 : i4.val = (x' + 1).val := by change i4.val = (x'.val + 1) % 5; omega
        simp only [hm1, hp1, hc (x' - 1), hc (x' + 1), u32Bit_colXor]; rfl
      · rw [ite_eq_right hxe, ← lanesToKState_apply, hinv x' y' z]
        by_cases h : x'.val < iter.start.val
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
  · exact ⟨rfl, by decide, fun x' _ _ => by rw [ite_eq_right (by change ¬x'.val < 0; omega)]⟩

private lemma round800_loop2_loop0_spec (a b0 : Aeneas.Std.Array Std.U32 25#usize)
    (x : Std.Usize) (hx : x.val < 5) :
    circuit.keccak800.round800_loop2_loop0 { start := 0#usize, «end» := 5#usize } a b0 x ⦃ b =>
      ∀ (x' y' : Fin 5) (z : Fin 32),
        lanesToKState b x' y' z =
          if x'.val = x.val then rhoPi (lanesToKState a) x' y' z
          else lanesToKState b0 x' y' z ⦄ := by
  unfold circuit.keccak800.round800_loop2_loop0
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, b) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5) (z : Fin 32),
        lanesToKState b x' y' z =
          if x'.val = x.val ∧ y'.val < iter.start.val then rhoPi (lanesToKState a) x' y' z
          else lanesToKState b0 x' y' z)
  · rintro ⟨iter, b⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop2_loop0.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      intro x' y' z; rw [hinv x' y' z]
      by_cases hxe : x'.val = x.val
      · rw [ite_eq_left ⟨hxe, by omega⟩, ite_eq_left hxe]
      · rw [ite_eq_right (by omega), ite_eq_right hxe]
    · have hylt : iter.start.val < 5 := by rwa [hend] at hlt
      step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨sx, hsx⟩
      step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
      step with rho_spec as ⟨rho, hrho⟩
      step as ⟨a2, ha2⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩; step as ⟨i8, hi8⟩; step as ⟨a3, ha3⟩
      refine ⟨hend1.trans hend, by omega, fun x' y' z => ?_, by omega⟩
      rw [lanesToKState_apply]
      simp only [ha3, Array.set_val_eq, hi8, hi7]
      by_cases heq : x'.val + 5 * y'.val = x.val + 5 * iter.start.val
      · have hxe : x'.val = x.val := by omega
        simp only [← heq, List.getElem_set_self]
        rw [ite_eq_left ⟨hxe, by omega⟩, rhoPi_apply, hi6, u32Bit_rotate_left, hi4,
          lanesToKState_apply]
        have hsx_eq : sx.val = (x' + 3 * y').val := by
          change sx.val = (x'.val + (3 * y'.val) % 5) % 5; omega
        have hi5_eq : i5.val = (rhoOffset (x' + 3 * y') x').val := by
          rw [hi5, ha2]; simpa only [hsx_eq, hxe.symm] using hrho (x' + 3 * y') x'
        have hroff : (⟨i5.val % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) =
            rhoOffset (x' + 3 * y') x' :=
          Fin.ext (by dsimp only; rw [hi5_eq, Nat.mod_eq_of_lt (rhoOffset _ _).isLt])
        simp only [show i3.val = (x' + 3 * y').val + 5 * x'.val by omega, hroff]
      · rw [List.getElem_set_ne (Ne.symm heq), ← lanesToKState_apply, hinv x' y' z]
        by_cases hc : x'.val = x.val ∧ y'.val < iter.start.val
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · exact ⟨rfl, by decide, fun _ y' _ => by rw [ite_eq_right (by change ¬(_ ∧ y'.val < 0); omega)]⟩

private lemma round800_loop2_spec (a b0 : Aeneas.Std.Array Std.U32 25#usize) :
    circuit.keccak800.round800_loop2 { start := 0#usize, «end» := 5#usize } a b0 ⦃ b1 =>
      lanesToKState b1 = rhoPi (lanesToKState a) ⦄ := by
  unfold circuit.keccak800.round800_loop2
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, b) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5) (z : Fin 32), x'.val < iter.start.val →
        lanesToKState b x' y' z = rhoPi (lanesToKState a) x' y' z)
  · rintro ⟨iter, b⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop2.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      exact funext fun x' => funext fun y' => funext fun z => hinv x' y' z (by omega)
    · have hxlt : iter.start.val < 5 := by rwa [hend] at hlt
      step with round800_loop2_loop0_spec a b iter.start hxlt as ⟨b1, hb1⟩
      refine ⟨hend1.trans hend, by omega, fun x' y' z hx' => ?_, by omega⟩
      rw [hb1 x' y' z]
      by_cases hxe : x'.val = iter.start.val
      · rw [ite_eq_left hxe]
      · rw [ite_eq_right hxe]; exact hinv x' y' z (by omega)
  · exact ⟨rfl, by decide, fun _ _ _ hx' => by change _ < 0 at hx'; omega⟩

private lemma round800_loop3_loop0_spec (a0 b : Aeneas.Std.Array Std.U32 25#usize)
    (y : Std.Usize) (hy : y.val < 5) :
    circuit.keccak800.round800_loop3_loop0 { start := 0#usize, «end» := 5#usize } a0 b y ⦃ a =>
      ∀ (x' y' : Fin 5) (z : Fin 32),
        lanesToKState a x' y' z =
          if y'.val = y.val then chi (lanesToKState b) x' y' z
          else lanesToKState a0 x' y' z ⦄ := by
  unfold circuit.keccak800.round800_loop3_loop0
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, a) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5) (z : Fin 32),
        lanesToKState a x' y' z =
          if y'.val = y.val ∧ x'.val < iter.start.val then chi (lanesToKState b) x' y' z
          else lanesToKState a0 x' y' z)
  · rintro ⟨iter, a⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop3_loop0.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      intro x' y' z; rw [hinv x' y' z]
      by_cases hye : y'.val = y.val
      · rw [ite_eq_left ⟨hye, by omega⟩, ite_eq_left hye]
      · rw [ite_eq_right (by omega), ite_eq_right hye]
    · have hxlt : iter.start.val < 5 := by rwa [hend] at hlt
      step*
      refine ⟨hend1.trans hend, by omega, fun x' y' z => ?_, by omega⟩
      rw [lanesToKState_apply]
      simp only [a1_post, Array.set_val_eq, i13_post, i_post]
      by_cases heq : x'.val + 5 * y'.val = iter.start.val + 5 * y.val
      · simp only [← heq, List.getElem_set_self]
        rw [ite_eq_left ⟨by omega, by omega⟩, chi_apply]
        have hi14 : i14 = i2 ^^^ i12 := UScalar.eq_of_val_eq i14_post
        have hi12 : i12 = i7 &&& i11 := UScalar.eq_of_val_eq i12_post
        rw [hi14, u32Bit_xor, hi12, u32Bit_and, i7_post, u32Bit_not, i2_post, i6_post, i11_post]
        simp only [lanesToKState_apply]
        have hidx0 : i1.val = x'.val + 5 * y'.val := by omega
        have hidx1 : i5.val = (x' + 1).val + 5 * y'.val := by
          change i5.val = (x'.val + 1) % 5 + 5 * y'.val; omega
        have hidx2 : i10.val = (x' + 2).val + 5 * y'.val := by
          change i10.val = (x'.val + 2) % 5 + 5 * y'.val; omega
        simp only [hidx0, hidx1, hidx2]
      · rw [List.getElem_set_ne (Ne.symm heq), ← lanesToKState_apply, hinv x' y' z]
        by_cases hc : y'.val = y.val ∧ x'.val < iter.start.val
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by omega⟩]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
  · exact ⟨rfl, by decide, fun x' _ _ => by rw [ite_eq_right (by change ¬(_ ∧ x'.val < 0); omega)]⟩

private lemma round800_loop3_spec (a0 b : Aeneas.Std.Array Std.U32 25#usize) :
    circuit.keccak800.round800_loop3 { start := 0#usize, «end» := 5#usize } a0 b ⦃ a2 =>
      lanesToKState a2 = chi (lanesToKState b) ⦄ := by
  unfold circuit.keccak800.round800_loop3
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 5 - iter.start.val)
    (inv := fun (iter, a) =>
      iter.end = 5#usize ∧ iter.start.val ≤ 5 ∧
      ∀ (x' y' : Fin 5) (z : Fin 32), y'.val < iter.start.val →
        lanesToKState a x' y' z = chi (lanesToKState b) x' y' z)
  · rintro ⟨iter, a⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.round800_loop3.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h5 : iter.end.val = 5 := by rw [hend]; rfl
      exact funext fun x' => funext fun y' => funext fun z => hinv x' y' z (by omega)
    · have hylt : iter.start.val < 5 := by rwa [hend] at hlt
      step with round800_loop3_loop0_spec a b iter.start hylt as ⟨a1, ha1⟩
      refine ⟨hend1.trans hend, by omega, fun x' y' z hy' => ?_, by omega⟩
      rw [ha1 x' y' z]
      by_cases hye : y'.val = iter.start.val
      · rw [ite_eq_left hye]
      · rw [ite_eq_right hye]; exact hinv x' y' z (by omega)
  · exact ⟨rfl, by decide, fun _ _ _ hy' => by change _ < 0 at hy'; omega⟩

private lemma round800_spec (a : Aeneas.Std.Array Std.U32 25#usize) (rc : Std.U32) :
    circuit.keccak800.round800 a rc ⦃ a' =>
      lanesToKState a' = keccakRound (u32ToBits rc) (lanesToKState a) ⦄ := by
  unfold circuit.keccak800.round800
  step with round800_loop0_spec a (Array.repeat 5#usize 0#u32) as ⟨c1, hc1⟩
  step with round800_loop1_spec a c1 hc1 as ⟨a1, ha1⟩
  step with round800_loop2_spec a1 (Array.repeat 25#usize 0#u32) as ⟨b1, hb1⟩
  step with round800_loop3_spec a1 b1 as ⟨a2, ha2⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨a', ha'⟩
  rw [keccakRound_def, thetaRhoPi_def, ← ha1, ← hb1, ← ha2]
  funext x y z
  rw [iota_apply, lanesToKState_apply]
  simp only [ha', Array.set_val_eq]
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩
    change u32Bit ((a2.val.set 0 i1)[0]'_) z = _
    have hi1_eq : i1 = i ^^^ rc := UScalar.eq_of_val_eq hi1
    rw [List.getElem_set_self, hi1_eq, u32Bit_xor, hi, lanesToKState_apply]
    simp only [true_and, u32ToBits, u32Bit]
    cases rc.val.testBit z.val <;> (simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; rfl)
  · have hne : (0#usize).val ≠ x.val + 5 * y.val := by
      change (0 : ℕ) ≠ x.val + 5 * y.val
      intro heq; exact h0 ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    rw [List.getElem_set_ne hne, ← lanesToKState_apply]
    rw [ite_eq_right (fun ⟨hx, hy, _⟩ => h0 ⟨hx, hy⟩)]

/-- `vole_mole.circuit.keccak800.round800` succeeds on every 25-lane state and round constant,
and its `KState (ZMod 2)` view equals `keccakRound (u32ToBits rc) (lanesToKState a)`. -/
theorem round800_eq (a : Aeneas.Std.Array Std.U32 25#usize) (rc : Std.U32) :
    ∃ a', circuit.keccak800.round800 a rc = .ok a' ∧
      lanesToKState a' = keccakRound (u32ToBits rc) (lanesToKState a) :=
  exists_ok_of_spec (round800_spec a rc)

/-! ### 4 & 5. `keccak_p800_rounds` and `keccak_p800` refinement -/

private lemma load_lane_closure_spec (state : Aeneas.Std.Array Std.U8 100#usize)
    (k : Std.Usize) (hk : k.val < 25) :
    circuit.keccak800.keccak_p800_rounds.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
      state k ⦃ p =>
        p.2 = state ∧
        ∀ z : Fin 32,
          p.1.val.testBit z.val =
            (state.val[4 * k.val + z.val / 8]'(by
              have h : state.val.length = 100 := state.property; omega)).val.testBit
              (z.val % 8) ⦄ := by
  unfold
    circuit.keccak800.keccak_p800_rounds.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨s, hs⟩
  have hst : state.to_slice.val.length = 100 := by
    simp only [Array.to_slice, Slice.from_val]; exact state.property
  have hslen : s.length = (4#usize).val := by
    change s.val.length = 4
    simp only [hs, List.slice_length, hi, hi1, hst]; omega
  simp only [core.array.TryFromArrayCopySlice.try_from, hslen, ↓reduceDIte,
    core.result.Result.unwrap]
  step as ⟨i2, hi2⟩
  intro z
  rw [u32_testBit_eq_getElem, hi2, BitVec.getElem_cast]
  have hlen_a : (Array.from s.val hslen).val.length = 4 := (Array.from s.val hslen).property
  rw [BitVec.fromLEBytes_getElem _ z.val (by simp only [List.length_map, hlen_a]; omega)]
  simp only [List.getElem_map, Byte.testBit, Array.from_val, hs, Array.to_slice, Slice.from_val,
    hi, hi1]
  rw [List.getElem_slice _ _ _ _ (by
    have h : state.val.length = 100 := state.property; omega)]
  rfl

private lemma load_lanes_spec (state : Aeneas.Std.Array Std.U8 100#usize) :
    core.array.from_fn 25#usize
      circuit.keccak800.keccak_p800_rounds.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
      state ⦃ lanes =>
        lanesToKState lanes = fixedBytes100ToKState (arrayToFixedBytes state) ⦄ := by
  have h := core.array.from_fn.spec_stateless 25#usize
    circuit.keccak800.keccak_p800_rounds.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU32
    state
    (post := fun k p =>
      p.2 = state ∧
      ∀ (hk : k < 25) (z : Fin 32),
        p.1.val.testBit z.val =
          (state.val[4 * k + z.val / 8]'(by
            have hs : state.val.length = 100 := state.property; omega)).val.testBit
            (z.val % 8))
    (fun k hk => WP.spec_mono (load_lane_closure_spec state k hk)
      (fun p hp => ⟨hp.1, fun _ => hp.2⟩))
    (fun _ _ hp => hp.1)
  refine WP.spec_mono h fun lanes hl => ?_
  funext x y z
  have hbit := (hl (x.val + 5 * y.val) (lane_idx_lt lanes x y)).2 (by omega) z
  dsimp only at hbit
  have heq : (lanes.val[x.val + 5 * y.val]'(lane_idx_lt lanes x y)).val.testBit z.val =
      stateBit (arrayToFixedBytes state) (keccakIdx x y z) := by
    simp only [stateBit, keccakIdx, arrayToFixedBytes_apply, u8ToByte_val, hbit]
    have hdiv : 4 * (x.val + 5 * y.val) + z.val / 8 =
        (32 * (5 * y.val + x.val) + z.val) / 8 := by omega
    have hmod : z.val % 8 = (32 * (5 * y.val + x.val) + z.val) % 8 := by omega
    simp only [hdiv, hmod]
  simp only [lanesToKState, fixedBytes100ToKState, heq]
  cases stateBit (arrayToFixedBytes state) (keccakIdx x y z) <;> simp

private lemma keccak_p800_rounds_loop0_spec
    (first stop : Std.Usize) (hfs : first.val ≤ stop.val) (hstop : stop.val ≤ 12)
    (lanes0 : Aeneas.Std.Array Std.U32 25#usize) :
    circuit.keccak800.keccak_p800_rounds_loop0
      { start := first, «end» := stop } lanes0 ⦃ lanes1 =>
        lanesToKState lanes1 =
          keccakRounds keccakRC first.val (stop.val - first.val) (by omega)
            (lanesToKState lanes0) ⦄ := by
  unfold circuit.keccak800.keccak_p800_rounds_loop0
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => stop.val - iter.start.val)
    (inv := fun (iter, lanes) =>
      iter.end = stop ∧ iter.start.val ≤ stop.val ∧
      ∀ (hle : iter.start.val + (stop.val - iter.start.val) ≤ 12),
        keccakRounds keccakRC iter.start.val (stop.val - iter.start.val) hle (lanesToKState lanes) =
          keccakRounds keccakRC first.val (stop.val - first.val) (by omega)
            (lanesToKState lanes0))
  · rintro ⟨iter, lanes⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.keccak_p800_rounds_loop0.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      rw [hend] at hge
      have hprev := hinv (by omega)
      rw [keccakRounds_congr keccakRC rfl (show stop.val - iter.start.val = 0 by omega)
        (by omega) (by omega)] at hprev
      exact hprev
    · rw [hend] at hlt
      have hr12 : iter.start.val < 12 := by omega
      step with rc_spec as ⟨rcArr, hrc⟩
      step as ⟨rcw, hrcw⟩
      step with round800_spec lanes rcw as ⟨lanes1, hlanes1⟩
      refine ⟨hend1.trans hend, by omega, fun hle => ?_, by omega⟩
      have hrc_bit : u32ToBits rcw = keccakRC ⟨iter.start.val, hr12⟩ := by
        rw [hrcw]; exact (hrc ⟨iter.start.val, hr12⟩).2
      rw [hlanes1, hrc_bit, ← hinv (by omega)]
      rw [keccakRounds_congr keccakRC hsucc
        (show stop.val - iter1.start.val = stop.val - (iter.start.val + 1) by omega)
        hle (by omega)]
      rw [keccakRounds_congr keccakRC rfl
        (show stop.val - iter.start.val = (stop.val - (iter.start.val + 1)) + 1 by omega)
        (by omega) (by omega)]
      rfl
  · exact ⟨rfl, hfs, fun _ => rfl⟩

private lemma keccak_p800_rounds_loop1_spec
    (state0 : Aeneas.Std.Array Std.U8 100#usize)
    (lanes : Aeneas.Std.Array Std.U32 25#usize) :
    circuit.keccak800.keccak_p800_rounds_loop1
      { start := 0#usize, «end» := 25#usize } state0 lanes ⦃ out =>
        arrayToFixedBytes out = kStateToFixedBytes100 (lanesToKState lanes) ⦄ := by
  unfold circuit.keccak800.keccak_p800_rounds_loop1
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => 25 - iter.start.val)
    (inv := fun (iter, st) =>
      iter.end = 25#usize ∧ iter.start.val ≤ 25 ∧
      ∀ (j : Fin 100), j.val < 4 * iter.start.val → ∀ (b : Fin 8),
        (st.val[j.val]'(j.isLt.trans_eq st.property.symm)).val.testBit b.val =
          (lanes.val[j.val / 4]'(by
            have h : lanes.val.length = 25 := lanes.property; omega)).val.testBit
            (8 * (j.val % 4) + b.val))
  · rintro ⟨iter, st⟩ ⟨hend, hst, hinv⟩
    dsimp only at hend hst hinv ⊢
    unfold circuit.keccak800.keccak_p800_rounds_loop1.body
    step with range_next_spec iter as ⟨o, iter1, hn⟩
    rcases hn with ⟨rfl, hge⟩ | ⟨rfl, hlt, hsucc, hend1⟩
    · simp only [WP.spec_ok]
      have h25 : iter.end.val = 25 := by rw [hend]; rfl
      have hks : fixedBytes100ToKState (arrayToFixedBytes st) = lanesToKState lanes := by
        funext x y z
        have heq : stateBit (arrayToFixedBytes st) (keccakIdx x y z) =
            (lanes.val[x.val + 5 * y.val]'(lane_idx_lt lanes x y)).val.testBit z.val := by
          simp only [stateBit, keccakIdx, arrayToFixedBytes_apply, u8ToByte_val]
          have hb := hinv ⟨(32 * (5 * y.val + x.val) + z.val) / 8, by omega⟩ (by omega)
            ⟨(32 * (5 * y.val + x.val) + z.val) % 8, by omega⟩
          dsimp only at hb; rw [hb]
          have hdiv : (32 * (5 * y.val + x.val) + z.val) / 8 / 4 = x.val + 5 * y.val := by omega
          have hrem : 8 * ((32 * (5 * y.val + x.val) + z.val) / 8 % 4) +
              (32 * (5 * y.val + x.val) + z.val) % 8 = z.val := by omega
          simp only [hdiv, hrem]
        simp only [fixedBytes100ToKState, lanesToKState, ← heq]
        cases stateBit (arrayToFixedBytes st) (keccakIdx x y z) <;> simp
      rw [← hks]; exact (kStateToFixedBytes100_left_inv (arrayToFixedBytes st)).symm
    · have hilt : iter.start.val < 25 := by rwa [hend] at hlt
      step*
      refine ⟨hend1.trans hend, by omega, fun j hj b => ?_, by omega⟩
      have hst_len : st.val.length = 100 := st.property
      have hle_len : i3.bv.toLEBytes.length = 4 := by
        rw [BitVec.toLEBytes_length]
      have hs2_val : s2.val = i3.bv.toLEBytes.map (@UScalar.mk .U8) := by
        simp_all
      have hs2_len : s2.val.length = 4 := by
        simp only [hs2_val, List.length_map, hle_len]
      have hback : (index_mut_back s2).val = st.val.setSlice! (4 * iter.start.val) s2.val := by
        simp_all
      simp only [hback]
      by_cases hjp : j.val < 4 * iter.start.val
      · rw [List.getElem_setSlice!_prefix _ _ _ _ ⟨hjp, by omega⟩]
        exact hinv j hjp b
      · rw [List.getElem_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
        simp only [hs2_val, List.getElem_map]
        have hidx_lt : j.val - 4 * iter.start.val < i3.bv.toLEBytes.length := by omega
        have htb := BitVec.toLEBytes_getElem_testBit i3.bv (j.val - 4 * iter.start.val) b.val
          hidx_lt ⟨b.isLt, by omega⟩
        change (i3.bv.toLEBytes[j.val - 4 * iter.start.val]'hidx_lt).testBit b.val = _
        rw [htb, BitVec.getElem_eq_testBit_toNat, i3_post]
        have hdiv : j.val / 4 = iter.start.val := by omega
        have hmod : j.val % 4 = j.val - 4 * iter.start.val := by omega
        simp only [hdiv, hmod, UScalar.val]
  · exact ⟨rfl, by decide, fun _ hj _ => by change _ < 0 at hj; omega⟩

private lemma keccak_p800_rounds_spec (s : Aeneas.Std.Array Std.U8 100#usize)
    (first n : Std.Usize) (h : first.val + n.val ≤ 12) :
    circuit.keccak800.keccak_p800_rounds s first n ⦃ out =>
      arrayToFixedBytes out =
        kStateToFixedBytes100
          (keccakRounds keccakRC first.val n.val h
            (fixedBytes100ToKState (arrayToFixedBytes s))) ⦄ := by
  unfold circuit.keccak800.keccak_p800_rounds
  simp only [circuit.keccak800.ROUNDS]
  step; step as ⟨i, hi⟩; step
  step with load_lanes_spec s as ⟨lanes, hlanes⟩
  step as ⟨i1, hi1⟩
  step with keccak_p800_rounds_loop0_spec first i1 (by omega) (by omega) lanes as ⟨lanes1, hlanes1⟩
  step with keccak_p800_rounds_loop1_spec s lanes1 as ⟨out, hout⟩
  rw [hout, hlanes1, hlanes]
  exact congrArg kStateToFixedBytes100
    (keccakRounds_congr keccakRC rfl (by omega) (by omega) h _)

/-- `vole_mole.circuit.keccak800.keccak_p800_rounds` succeeds whenever `first + n ≤ 12` and
applies `n` consecutive `Keccak-p[800, 12]` rounds starting at round `first`. -/
theorem keccak_p800_rounds_eq (s : Aeneas.Std.Array Std.U8 100#usize)
    (first n : Std.Usize) (h : first.val + n.val ≤ 12) :
    ∃ out, circuit.keccak800.keccak_p800_rounds s first n = .ok out ∧
      arrayToFixedBytes out =
        kStateToFixedBytes100
          (keccakRounds keccakRC first.val n.val h
            (fixedBytes100ToKState (arrayToFixedBytes s))) :=
  exists_ok_of_spec (keccak_p800_rounds_spec s first n h)

private lemma keccakRounds_zero_seven (rc : Fin 12 → Fin 32 → Bool) (s0 : KState (ZMod 2)) :
    keccakRounds rc 0 7 (by omega) s0 = middle3 rc (forward4 rc s0) := by
  rw [middle3_def, forward4_def]; rfl

private lemma keccakRounds_zero_twelve (rc : Fin 12 → Fin 32 → Bool) (s0 : KState (ZMod 2)) :
    keccakRounds rc 0 12 (by omega) s0 = keccakP800 rc s0 := by
  rw [keccakP800_def, forward5_def, middle3_def, forward4_def]; rfl

/-- `vole_mole.circuit.keccak800.keccak_p800` succeeds on every 100-byte state and computes
`keccakP800Bytes keccakRC`. -/
theorem keccak_p800_eq (s : Aeneas.Std.Array Std.U8 100#usize) :
    ∃ out, circuit.keccak800.keccak_p800 s = .ok out ∧
      arrayToFixedBytes out = keccakP800Bytes keccakRC (arrayToFixedBytes s) := by
  unfold circuit.keccak800.keccak_p800
  simp only [circuit.keccak800.ROUNDS]
  obtain ⟨out, hok, heq⟩ := keccak_p800_rounds_eq s 0#usize 12#usize (by decide)
  refine ⟨out, hok, ?_⟩
  rw [heq, keccakP800Bytes]
  exact congrArg kStateToFixedBytes100 (keccakRounds_zero_twelve keccakRC _)

/-! ### 6. `Small::encode_committed_states` refinement -/

/-- `vole_mole.circuit.keccak800.Params.encode_committed_states.default` instantiated at `Small`
(`COMMITTED_STATES = &[7]`) succeeds whenever `100 ≤ out.val.length`, writes the exact 7-round
intermediate state `s7 = middle3 keccakRC (forward4 keccakRC s0)` into `out[0..100]`, and
preserves `out[100..]` and the total slice length. -/
theorem encode_committed_states_eq (out : Slice Std.U8)
    (s : Aeneas.Std.Array Std.U8 100#usize) (hout : 100 ≤ out.val.length) :
    ∃ out',
      circuit.keccak800.Params.encode_committed_states.default
        circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32 out s = .ok out' ∧
      out'.val.length = out.val.length ∧
      out'.val.take 100 =
        (fixedBytesToArray 100#usize
          (kStateToFixedBytes100
            (middle3 keccakRC
              (forward4 keccakRC (fixedBytes100ToKState (arrayToFixedBytes s)))))).val ∧
      out'.val.drop 100 = out.val.drop 100 := by
  let s7Bytes : FixedBytes 100 :=
    kStateToFixedBytes100
      (middle3 keccakRC (forward4 keccakRC (fixedBytes100ToKState (arrayToFixedBytes s))))
  have hcm :
      circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES =
        Array.to_slice (Array.make 1#usize [ 7#usize ]) := by
    rw [circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES]
  let cs : Slice Std.Usize := Array.to_slice (Array.make 1#usize [ 7#usize ])
  obtain ⟨state1, hstate1_ok, hstate1_fb⟩ := keccak_p800_rounds_eq s 0#usize 7#usize (by decide)
  have hstate1_eq : state1 = fixedBytesToArray 100#usize s7Bytes := by
    have hfb : arrayToFixedBytes state1 = s7Bytes := by
      rw [hstate1_fb]
      exact congrArg kStateToFixedBytes100
        ((keccakRounds_congr keccakRC rfl (by decide) (by decide) (by decide) _).trans
          (keccakRounds_zero_seven keccakRC _))
    rw [← hfb, fixedBytesToArray_arrayToFixedBytes]
  obtain ⟨⟨sl, back⟩, hsl_eq, hsl_val, hsl_len, hback⟩ := exists_ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 0#usize, «end» := 100#usize } out (by decide)
      (by change 100 ≤ out.val.length; exact hout))
  have hs1_len : (Array.to_slice state1).val.length = 100 := by
    simp only [Array.to_slice, Slice.from_val, state1.property]; rfl
  have hlen_eq : sl.len = (Array.to_slice state1).len := by
    apply UScalar.eq_of_val_eq
    change sl.val.length = (Array.to_slice state1).val.length
    change sl.val.length = 100 - 0 at hsl_len
    omega
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sl (Array.to_slice state1) =
      .ok (Array.to_slice state1) := by
    unfold core.slice.Slice.copy_from_slice
    simp only [hlen_eq, ↓reduceIte]
  have hmax_u32 : 2 ^ 32 - 1 ≤ Usize.max := by
    rw [Usize.max_def, Usize.numBits_eq]
    rcases System.Platform.numBits_eq with h | h
    · rw [h]
    · rw [h]; decide
  have hadd1 : (0#usize + 1#usize : Result Std.Usize) = .ok 1#usize := by
    obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by change 0 + 1 ≤ _; omega))
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  have hsub : (7#usize - 0#usize : Result Std.Usize) = .ok 7#usize := by
    obtain ⟨z, hz, hzv, _⟩ := exists_ok_of_spec
      (Usize.sub_spec (x := 7#usize) (y := 0#usize) (by decide))
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  have hmul0 : (0#usize * 100#usize : Result Std.Usize) = .ok 0#usize := by
    obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec
      (Usize.mul_spec (x := 0#usize) (y := 100#usize) (by change 0 * 100 ≤ _; omega))
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  have hmul1 : (1#usize * 100#usize : Result Std.Usize) = .ok 100#usize := by
    obtain ⟨z, hz, hzv⟩ := exists_ok_of_spec
      (Usize.mul_spec (x := 1#usize) (y := 100#usize) (by change 1 * 100 ≤ _; omega))
    exact hz.trans (congrArg Result.ok (UScalar.eq_of_val_eq (by rw [hzv]; rfl)))
  have hnext0 :
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        { iter := { slice := cs, i := 0 }, count := 0#usize } =
        .ok (some (0#usize, 7#usize), { iter := { slice := cs, i := 1 }, count := 1#usize }) := by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, cs, Array.to_slice, Slice.from_val, hadd1]
  have hnext1 :
      core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        { iter := { slice := cs, i := 1 }, count := 1#usize } =
        .ok (none, { iter := { slice := cs, i := 1 }, count := 1#usize }) := by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, cs, Array.to_slice, Slice.from_val]
  have hbody0 :
      circuit.keccak800.Params.encode_committed_states.default_loop.body
        { iter := { slice := cs, i := 0 }, count := 0#usize } out s 0#usize =
        .ok (.cont ({ iter := { slice := cs, i := 1 }, count := 1#usize },
          back (Array.to_slice state1), state1, 7#usize)) := by
    simp only [circuit.keccak800.Params.encode_committed_states.default_loop.body,
      hnext0, bind_ok, uncurry_apply_pair, circuit.keccak800.STATE_BYTES, hsub, hstate1_ok, hmul0,
      hadd1, hmul1, Slice.index_mut_SliceIndexRangeUsizeSliceInst, hsl_eq, lift, hcopy]
  have hbody1 :
      circuit.keccak800.Params.encode_committed_states.default_loop.body
        { iter := { slice := cs, i := 1 }, count := 1#usize }
        (back (Array.to_slice state1)) state1 7#usize =
        .ok (.done (back (Array.to_slice state1))) := by
    simp [circuit.keccak800.Params.encode_committed_states.default_loop.body, hnext1]
  have hloop :
      circuit.keccak800.Params.encode_committed_states.default_loop
        { iter := { slice := cs, i := 0 }, count := 0#usize } out s 0#usize =
        .ok (back (Array.to_slice state1)) := by
    unfold circuit.keccak800.Params.encode_committed_states.default_loop
    rw [loop.eq_1]; dsimp
    rw [hbody0, bind_ok]; dsimp
    rw [loop.eq_1]; dsimp
    rw [hbody1, bind_ok]
  have hcur_val : (back (Array.to_slice state1)).val = out.val.setSlice! 0 state1.val := by
    have hb := hback (Array.to_slice state1)
    rw [hb]
    simp [Slice.setSlice!, Array.to_slice, Slice.from_val]
  have hst_len : state1.val.length = 100 := state1.property
  refine ⟨back (Array.to_slice state1), ?_, ?_, ?_, ?_⟩
  · unfold circuit.keccak800.Params.encode_committed_states.default
    change (do
      let s_1 ← Result.ok
        circuit.keccak800.Small.Insts.Vole_moleCircuitKeccak800Params32.COMMITTED_STATES
      let i ← core.slice.Slice.iter s_1
      let iter ←
        core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorSliceIter Std.Usize) i
      circuit.keccak800.Params.encode_committed_states.default_loop iter out s 0#usize) = _
    rw [hcm]
    simp only [bind_tc_ok, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    exact hloop
  · rw [hcur_val, List.length_setSlice!]
  · rw [hcur_val, ← hstate1_eq]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_setSlice!, hst_len]; omega
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_setSlice!_middle _ _ _ _
        ⟨Nat.zero_le j, by omega, by omega⟩]
      simp only [Nat.sub_zero]
  · rw [hcur_val]
    apply List.ext_getElem
    · simp only [List.length_drop, List.length_setSlice!]
    · intro j hj1 hj2
      simp only [List.length_drop] at hj2
      rw [List.getElem_drop, List.getElem_drop,
        List.getElem_setSlice!_suffix _ _ _ _ ⟨by omega, by omega⟩]

end VoleMoleRefinement
