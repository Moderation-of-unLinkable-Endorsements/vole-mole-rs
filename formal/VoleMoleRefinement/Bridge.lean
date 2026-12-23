/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import Aeneas
public import VoleMoleRust.Funs
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleLayout
public import CslibFrontier.Crypto.Protocols.AnonymousToken.VoleMoleCommon
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.VoleMoleCircuits
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Circuits.UovRlc

/-!
# Shared bridge between Aeneas-extracted Rust (`VoleMoleRust`) and `CslibFrontier`

Provides:
1. Canonical conversions between Aeneas scalar/array/block types (`Std.U8`, `Array Std.U8 n`,
   `Std.U16`, `Std.U64`, `voleith.block.Block`) and `CslibFrontier` types (`Byte`, `FixedBytes n`,
   `BitString w`, `Fin w → ZMod 2`, `GF128`).
2. `QsSemantics`: a degree-checked, backend-polymorphic semantic specification for the
   Aeneas-extracted `vole_mole.voleith.qs.Qs` trait over any characteristic-2 commutative ring `F`,
   together with concrete non-vacuity witness `zmod2EvalQsSemantics`.
3. `QsFieldSemantics`: an extension of `QsSemantics` over any `GF128`-algebra `F` (such as `GF128`
   itself or `MvPolynomial σ GF128`) tracking `val_const`, `val_scale`, `combine8`, and
   `witness_byte`, together with concrete non-vacuity witness `gf128EvalQsSemantics`.
-/

public section

namespace VoleMoleRefinement

open Aeneas Aeneas.Std
open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken.VoleMole
open Cslib.Crypto.AnonymousToken.Circuits.UovRlc
open vole_mole

/-! ### Byte, fixed-array, and `Block ↔ GF128` conversions -/

/-- Convert an Aeneas `u8` to a `Cslib.Crypto.Byte` (`Fin (2 ^ 8)`). -/
@[expose] def u8ToByte (x : Std.U8) : Cslib.Crypto.Byte :=
  ⟨x.val, x.hmax⟩

/-- Convert a `Cslib.Crypto.Byte` to an Aeneas `u8`. -/
@[expose] def byteToU8 (b : Cslib.Crypto.Byte) : Std.U8 :=
  UScalar.ofNatCore b.val b.isLt

@[simp] theorem u8ToByte_val (x : Std.U8) : (u8ToByte x).val = x.val := rfl

@[simp] theorem byteToU8_val (b : Cslib.Crypto.Byte) : (byteToU8 b).val = b.val := rfl

@[simp] theorem u8ToByte_byteToU8 (b : Cslib.Crypto.Byte) : u8ToByte (byteToU8 b) = b :=
  Fin.ext rfl

@[simp] theorem byteToU8_u8ToByte (x : Std.U8) : byteToU8 (u8ToByte x) = x := by
  apply UScalar.eq_of_val_eq
  rfl

/-- Convert an Aeneas `[u8; n]` array to `FixedBytes n.val`. -/
@[expose] def arrayToFixedBytes {n : Std.Usize} (a : Aeneas.Std.Array Std.U8 n) :
    FixedBytes n.val :=
  fun i => u8ToByte (a.val[i.val]'(by have := a.property; omega))

/-- Convert `FixedBytes n.val` to an Aeneas `[u8; n]` array. -/
@[expose] def fixedBytesToArray (n : Std.Usize) (b : FixedBytes n.val) :
    Aeneas.Std.Array Std.U8 n :=
  Aeneas.Std.Array.make n (List.ofFn (fun i : Fin n.val => byteToU8 (b i))) (by simp)

@[simp] theorem arrayToFixedBytes_apply {n : Std.Usize} (a : Aeneas.Std.Array Std.U8 n)
    (i : Fin n.val) :
    arrayToFixedBytes a i = u8ToByte (a.val[i.val]'(by have := a.property; omega)) := rfl

@[simp] theorem arrayToFixedBytes_fixedBytesToArray (n : Std.Usize) (b : FixedBytes n.val) :
    arrayToFixedBytes (fixedBytesToArray n b) = b := by
  funext i
  simp [arrayToFixedBytes, fixedBytesToArray]

@[simp] theorem fixedBytesToArray_arrayToFixedBytes {n : Std.Usize}
    (a : Aeneas.Std.Array Std.U8 n) :
    fixedBytesToArray n (arrayToFixedBytes a) = a := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · simp [fixedBytesToArray, a.property]
  · intro i hi1 hi2
    simp [fixedBytesToArray, arrayToFixedBytes]

/-- Little-endian `FixedBytes 8` encoding of an Aeneas `u64`. -/
@[expose] def u64ToFixedBytesLE (x : Std.U64) : FixedBytes 8 :=
  natToFixedBytesLE 8 x.val

/-- Little-endian `FixedBytes 2` encoding of an Aeneas `u16`. -/
@[expose] def u16ToFixedBytesLE (x : Std.U16) : FixedBytes 2 :=
  natToFixedBytesLE 2 x.val

/-- LSB-first `ZMod 2` bit vector of an Aeneas `u64`. -/
@[expose] def u64ToBits (x : Std.U64) : Fin 64 → ZMod 2 :=
  fun i => if x.val.testBit i.val then 1 else 0

/-- LSB-first `BitString 16` of an Aeneas `u16`. -/
@[expose] def u16ToBitString (x : Std.U16) : BitString 16 :=
  fun i => x.val.testBit i.val

/-- LSB-first `BitString 32` of a 4-byte little-endian Aeneas array `[u8; 4]`. -/
@[expose] def array4ToBitString32 (a : Aeneas.Std.Array Std.U8 4#usize) : BitString 32 :=
  fun i =>
    let b := a.val[i.val / 8]'(by
      have h := a.property; change a.val.length = 4 at h; omega)
    b.val.testBit (i.val % 8)

/-- Convert a `Bool` to `0` or `1` in any ring `F`. -/
@[expose] def boolToRing (F : Type*) [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- Interpret a 128-bit `Block` (`BitVec 128`) as an element of `GF128 = BinaryField 128`. -/
@[expose] noncomputable def blockToGF128 (x : BitVec 128) : GF128 :=
  gf128EquivFin.symm x.toFin

/-- Encode an element of `GF128` as its canonical 128-bit `Block` (`BitVec 128`). -/
@[expose] noncomputable def gf128ToBlock (x : GF128) : BitVec 128 :=
  BitVec.ofFin (gf128EquivFin x)

@[simp] theorem blockToGF128_gf128ToBlock (x : GF128) :
    blockToGF128 (gf128ToBlock x) = x := by
  simp only [blockToGF128, gf128ToBlock, BitVec.toFin_ofFin, Equiv.symm_apply_apply]

@[simp] theorem gf128ToBlock_blockToGF128 (x : BitVec 128) :
    gf128ToBlock (blockToGF128 x) = x := by
  simp only [blockToGF128, gf128ToBlock, Equiv.apply_symm_apply, BitVec.ofFin_toFin]

theorem blockToGF128_zero : blockToGF128 0#128 = 0 := by
  apply gf128EquivFin.injective
  apply Fin.ext
  rw [blockToGF128, Equiv.apply_symm_apply]
  have h0 : (gf128EquivFin (0 : GF128)).val = 0 := by
    simpa only [gf128EquivFin, Cslib.polyOfCode_zero, map_zero] using
      Cslib.BinaryField.val_equivFin_mk_polyOfCode (w := 128) (c := 0) (by decide) (by decide)
  exact h0.symm

theorem blockToGF128_one : blockToGF128 1#128 = 1 := by
  apply gf128EquivFin.injective
  apply Fin.ext
  rw [blockToGF128, Equiv.apply_symm_apply]
  have h1 : (gf128EquivFin (1 : GF128)).val = 1 := by
    simpa only [gf128EquivFin, Cslib.polyOfCode_one, map_one] using
      Cslib.BinaryField.val_equivFin_mk_polyOfCode (w := 128) (c := 1) (by decide) (by decide)
  exact h1.symm

theorem blockToGF128_xor (a b : BitVec 128) :
    blockToGF128 (a ^^^ b) = blockToGF128 a + blockToGF128 b := by
  apply gf128EquivFin.injective
  apply Fin.ext
  change (gf128EquivFin (blockToGF128 (a ^^^ b))).val =
    (Cslib.BinaryField.equivFin (w := 128) (by decide) (blockToGF128 a + blockToGF128 b)).val
  rw [Cslib.GF2Pow128.val_equivFin_add_128]
  change (gf128EquivFin (blockToGF128 (a ^^^ b))).val =
    (gf128EquivFin (blockToGF128 a)).val ^^^ (gf128EquivFin (blockToGF128 b)).val
  simp only [blockToGF128, Equiv.apply_symm_apply, BitVec.val_toFin, BitVec.toNat_xor]

/-! ### Degree-checked semantic interface for `vole_mole.voleith.qs.Qs` -/

/-- Semantic specification of a `vole_mole.voleith.qs.Qs Q Mac` backend over a characteristic-2
commutative ring `F`, tracking witness bits, degree preconditions, and emitted constraints. -/
structure QsSemantics {Q Mac : Type} (inst : voleith.qs.Qs Q Mac)
    (F : Type) [CommRing F] [CharP F 2] where
  /-- State invariant (e.g., witness/key slice length and `qs_degree` bound). -/
  inv : Q → Prop
  /-- Number of addressable witness bits. -/
  witLen : ℕ
  /-- Maximum allowed constraint degree (`qs_degree`, e.g. `32`). -/
  maxDeg : ℕ
  /-- Witness bit stream interpreted in `F`. -/
  wit : Q → ℕ → F
  /-- Semantic value of a degree-`D` bit wire. -/
  bitVal : ∀ {D : Std.Usize}, voleith.qs.QsBit Mac D → F
  /-- Semantic value of a degree-`D` field wire. -/
  valVal : ∀ {D : Std.Usize}, voleith.qs.QsVal Mac D → F
  /-- Ordered list of constraint values emitted so far (satisfied iff all equal `0`). -/
  constraints : Q → List F
  witness_bit_spec : ∀ {q i}, inv q → i.val < witLen →
    ∃ r, inst.witness_bit q i = .ok r ∧ bitVal r = wit q i.val
  bit_const_spec : ∀ {q D b}, inv q →
    ∃ r, inst.bit_const D q b = .ok r ∧ bitVal r = boolToRing F b
  bit_add_spec : ∀ {q D} (a b : voleith.qs.QsBit Mac D), inv q →
    ∃ r, inst.bit_add q a b = .ok r ∧ bitVal r = bitVal a + bitVal b
  bit_add_one_spec : ∀ {q D} (a : voleith.qs.QsBit Mac D), inv q →
    ∃ r, inst.bit_add_one q a = .ok r ∧ bitVal r = bitVal a + 1
  bit_lift_spec : ∀ {q D} (E : Std.Usize) (a : voleith.qs.QsBit Mac D), inv q → D.val ≤ E.val →
    ∃ r, inst.bit_lift E q a = .ok r ∧ bitVal r = bitVal a
  bit_mul_spec : ∀ {q A B} (C : Std.Usize) (a : voleith.qs.QsBit Mac A)
    (b : voleith.qs.QsBit Mac B), inv q → C.val = A.val + B.val →
    ∃ r, inst.bit_mul C q a b = .ok r ∧ bitVal r = bitVal a * bitVal b
  bit_to_val_spec : ∀ {q D} (a : voleith.qs.QsBit Mac D), inv q →
    ∃ r, inst.bit_to_val q a = .ok r ∧ valVal r = bitVal a
  bit_val_mul_spec : ∀ {q A B} (C : Std.Usize) (a : voleith.qs.QsBit Mac A)
    (b : voleith.qs.QsVal Mac B), inv q → C.val = A.val + B.val →
    ∃ r, inst.bit_val_mul C q a b = .ok r ∧ valVal r = bitVal a * valVal b
  val_add_spec : ∀ {q D} (a b : voleith.qs.QsVal Mac D), inv q →
    ∃ r, inst.val_add q a b = .ok r ∧ valVal r = valVal a + valVal b
  val_lift_spec : ∀ {q D} (E : Std.Usize) (a : voleith.qs.QsVal Mac D), inv q → D.val ≤ E.val →
    ∃ r, inst.val_lift E q a = .ok r ∧ valVal r = valVal a
  val_mul_spec : ∀ {q A B} (C : Std.Usize) (a : voleith.qs.QsVal Mac A)
    (b : voleith.qs.QsVal Mac B), inv q → C.val = A.val + B.val →
    ∃ r, inst.val_mul C q a b = .ok r ∧ valVal r = valVal a * valVal b
  add_constraint_spec : ∀ {q D} (x : voleith.qs.QsVal Mac D), inv q → D.val ≤ maxDeg →
    ∃ q', inst.add_constraint q x = .ok q' ∧ inv q' ∧ wit q' = wit q ∧
      constraints q' = constraints q ++ [valVal x]
  add_bit_constraint_spec : ∀ {q} (x : voleith.qs.QsBit Mac 1#usize), inv q → 2 ≤ maxDeg →
    ∃ q', inst.add_bit_constraint q x = .ok q' ∧ inv q' ∧ wit q' = wit q ∧
      constraints q' = constraints q ++ [bitVal x * (bitVal x + 1)]

/-- Extension of `QsSemantics` over any `GF128`-algebra `F` (e.g. `GF128` or
`MvPolynomial σ GF128`), adding specifications for field constants, constant scaling, `combine8`
(`GF(256) ↪ GF(2^128)`), and `witness_byte`. -/
structure QsFieldSemantics {Q Mac : Type} (inst : voleith.qs.Qs Q Mac)
    (F : Type) [CommRing F] [CharP F 2] [Algebra GF128 F]
    extends QsSemantics inst F where
  val_const_spec : ∀ {q D} (c : voleith.block.Block), inv q →
    ∃ r, inst.val_const D q c = .ok r ∧ valVal r = algebraMap GF128 F (blockToGF128 c)
  val_scale_spec : ∀ {q D} (c : voleith.block.Block) (a : voleith.qs.QsVal Mac D), inv q →
    ∃ r, inst.val_scale q c a = .ok r ∧ valVal r = algebraMap GF128 F (blockToGF128 c) * valVal a
  combine8_spec : ∀ {q D} (bits : Aeneas.Std.Array (voleith.qs.QsBit Mac D) 8#usize), inv q →
    ∃ r, inst.combine8 q bits = .ok r ∧
      valVal r = ∑ j : Fin 8,
        bitVal (bits.val[j.val]'(by
          have := bits.property; change bits.val.length = 8 at this; omega)) *
          algebraMap GF128 F (embedBasis j)
  witness_byte_spec : ∀ {q i}, inv q → 8 * i.val + 7 < witLen →
    ∃ r, inst.witness_byte q i = .ok r ∧
      valVal r = ∑ j : Fin 8, wit q (8 * i.val + j.val) * algebraMap GF128 F (embedBasis j)

/-- Concrete `ZMod 2` constraint-recording evaluator state (non-vacuity witness). -/
structure ZMod2EvalState where
  /-- Witness bit function. -/
  bits : ℕ → Bool
  /-- Recorded constraints (in `ZMod 2`). -/
  log : List (ZMod 2)

private def mkUnitArray (D : Std.Usize) : Aeneas.Std.Array Unit D :=
  Aeneas.Std.Array.make D (List.replicate D.val ()) List.length_replicate

private def boolBlock (b : Bool) : BitVec 128 := if b then 1#128 else 0#128

private def blockToZMod2 (x : BitVec 128) : ZMod 2 := if x.getLsbD 0 then 1 else 0

/-- Concrete `ZMod 2` evaluator implementing the extracted `vole_mole.voleith.qs.Qs` trait. -/
def zmod2EvalQs : voleith.qs.Qs ZMod2EvalState Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => .ok () } }
  witness_bit := fun q i => .ok ⟨mkUnitArray 1#usize, boolBlock (q.bits i.val)⟩
  bit_const := fun D _ b => .ok ⟨mkUnitArray D, boolBlock b⟩
  bit_add := fun {D} _ a b => .ok ⟨mkUnitArray D, a.v ^^^ b.v⟩
  bit_add_one := fun {D} _ a => .ok ⟨mkUnitArray D, a.v ^^^ 1#128⟩
  bit_lift := fun E _ a => .ok ⟨mkUnitArray E, a.v⟩
  bit_mul := fun C _ a b => .ok ⟨mkUnitArray C, a.v &&& b.v⟩
  bit_to_val := fun {D} _ a => .ok ⟨mkUnitArray D, a.v⟩
  bit_val_mul := fun C _ a b => .ok ⟨mkUnitArray C, a.v &&& b.top⟩
  val_const := fun D _ c => .ok ⟨mkUnitArray D, c⟩
  val_add := fun {D} _ a b => .ok ⟨mkUnitArray D, a.top ^^^ b.top⟩
  val_lift := fun E _ a => .ok ⟨mkUnitArray E, a.top⟩
  val_mul := fun C _ a b => .ok ⟨mkUnitArray C, a.top &&& b.top⟩
  val_scale := fun {D} _ c a => .ok ⟨mkUnitArray D, c &&& a.top⟩
  combine8 := fun {D} _ bits => .ok ⟨mkUnitArray D, (bits.val[0]'(by
    have := bits.property; change bits.val.length = 8 at this; omega)).v⟩
  add_constraint := fun q x => .ok { q with log := q.log ++ [blockToZMod2 x.top] }
  witness_byte := fun q i => .ok ⟨mkUnitArray 1#usize, boolBlock (q.bits (8 * i.val))⟩
  add_bit_constraint := fun q x =>
    .ok { q with log := q.log ++ [blockToZMod2 x.v * (blockToZMod2 x.v + 1)] }

private lemma blockToZMod2_xor (a b : BitVec 128) :
    blockToZMod2 (a ^^^ b) = blockToZMod2 a + blockToZMod2 b := by
  simp only [blockToZMod2, BitVec.getLsbD_xor]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide

private lemma blockToZMod2_and (a b : BitVec 128) :
    blockToZMod2 (a &&& b) = blockToZMod2 a * blockToZMod2 b := by
  simp only [blockToZMod2, BitVec.getLsbD_and]
  cases a.getLsbD 0 <;> cases b.getLsbD 0 <;> decide

private lemma blockToZMod2_boolBlock (b : Bool) :
    blockToZMod2 (boolBlock b) = boolToRing (ZMod 2) b := by
  cases b <;> simp [blockToZMod2, boolBlock, boolToRing]

/-- Non-vacuity witness: `zmod2EvalQs` satisfies `QsSemantics` for any `witLen` and `maxDeg`. -/
def zmod2EvalQsSemantics (witLen maxDeg : ℕ) : QsSemantics zmod2EvalQs (ZMod 2) where
  inv := fun _ => True
  witLen := witLen
  maxDeg := maxDeg
  wit := fun q i => boolToRing (ZMod 2) (q.bits i)
  bitVal := fun x => blockToZMod2 x.v
  valVal := fun x => blockToZMod2 x.top
  constraints := fun q => q.log
  witness_bit_spec := fun _ _ => ⟨_, rfl, blockToZMod2_boolBlock _⟩
  bit_const_spec := fun _ => ⟨_, rfl, blockToZMod2_boolBlock _⟩
  bit_add_spec := fun a b _ => ⟨_, rfl, blockToZMod2_xor a.v b.v⟩
  bit_add_one_spec := fun a _ => ⟨_, rfl, by rw [blockToZMod2_xor]; rfl⟩
  bit_lift_spec := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  bit_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToZMod2_and a.v b.v⟩
  bit_to_val_spec := fun _ _ => ⟨_, rfl, rfl⟩
  bit_val_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToZMod2_and a.v b.top⟩
  val_add_spec := fun a b _ => ⟨_, rfl, blockToZMod2_xor a.top b.top⟩
  val_lift_spec := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  val_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToZMod2_and a.top b.top⟩
  add_constraint_spec := fun _ _ _ => ⟨_, rfl, trivial, rfl, rfl⟩
  add_bit_constraint_spec := fun _ _ _ => ⟨_, rfl, trivial, rfl, rfl⟩

@[simp] theorem zmod2EvalQsSemantics_inv (witLen maxDeg : ℕ) (q : ZMod2EvalState) :
    (zmod2EvalQsSemantics witLen maxDeg).inv q = True := by rfl

@[simp] theorem zmod2EvalQsSemantics_witLen (witLen maxDeg : ℕ) :
    (zmod2EvalQsSemantics witLen maxDeg).witLen = witLen := by rfl

@[simp] theorem zmod2EvalQsSemantics_maxDeg (witLen maxDeg : ℕ) :
    (zmod2EvalQsSemantics witLen maxDeg).maxDeg = maxDeg := by rfl

@[simp] theorem zmod2EvalQsSemantics_wit (witLen maxDeg : ℕ) (q : ZMod2EvalState) (i : ℕ) :
    (zmod2EvalQsSemantics witLen maxDeg).wit q i = boolToRing (ZMod 2) (q.bits i) := by rfl

@[simp] theorem zmod2EvalQsSemantics_constraints (witLen maxDeg : ℕ) (q : ZMod2EvalState) :
    (zmod2EvalQsSemantics witLen maxDeg).constraints q = q.log := by rfl

@[simp] theorem zmod2EvalQs_clone (u : Unit) :
    zmod2EvalQs.coremarkerCopyInst.cloneInst.clone u = .ok u := by rfl

/-- Concrete `GF128` constraint-recording evaluator state (non-vacuity witness for
`QsFieldSemantics`). -/
structure GF128EvalState where
  /-- Witness bit function. -/
  bits : ℕ → Bool
  /-- Recorded constraints (in `GF128`). -/
  log : List GF128

/-- Concrete `GF128` evaluator implementing the extracted `vole_mole.voleith.qs.Qs` trait. -/
noncomputable def gf128EvalQs : voleith.qs.Qs GF128EvalState Unit where
  coremarkerCopyInst := { cloneInst := { clone := fun _ => .ok () } }
  witness_bit := fun q i => .ok ⟨mkUnitArray 1#usize, boolBlock (q.bits i.val)⟩
  bit_const := fun D _ b => .ok ⟨mkUnitArray D, boolBlock b⟩
  bit_add := fun {D} _ a b => .ok ⟨mkUnitArray D, a.v ^^^ b.v⟩
  bit_add_one := fun {D} _ a => .ok ⟨mkUnitArray D, a.v ^^^ 1#128⟩
  bit_lift := fun E _ a => .ok ⟨mkUnitArray E, a.v⟩
  bit_mul := fun C _ a b => .ok ⟨mkUnitArray C, gf128ToBlock (blockToGF128 a.v * blockToGF128 b.v)⟩
  bit_to_val := fun {D} _ a => .ok ⟨mkUnitArray D, a.v⟩
  bit_val_mul := fun C _ a b =>
    .ok ⟨mkUnitArray C, gf128ToBlock (blockToGF128 a.v * blockToGF128 b.top)⟩
  val_const := fun D _ c => .ok ⟨mkUnitArray D, c⟩
  val_add := fun {D} _ a b => .ok ⟨mkUnitArray D, a.top ^^^ b.top⟩
  val_lift := fun E _ a => .ok ⟨mkUnitArray E, a.top⟩
  val_mul := fun C _ a b =>
    .ok ⟨mkUnitArray C, gf128ToBlock (blockToGF128 a.top * blockToGF128 b.top)⟩
  val_scale := fun {D} _ c a =>
    .ok ⟨mkUnitArray D, gf128ToBlock (blockToGF128 c * blockToGF128 a.top)⟩
  combine8 := fun {D} _ bits =>
    .ok ⟨mkUnitArray D, gf128ToBlock (∑ j : Fin 8,
      blockToGF128 (bits.val[j.val]'(by
        have := bits.property; change bits.val.length = 8 at this; omega)).v * embedBasis j)⟩
  add_constraint := fun q x => .ok { q with log := q.log ++ [blockToGF128 x.top] }
  witness_byte := fun q i =>
    .ok ⟨mkUnitArray 1#usize, gf128ToBlock (∑ j : Fin 8,
      boolToRing GF128 (q.bits (8 * i.val + j.val)) * embedBasis j)⟩
  add_bit_constraint := fun q x =>
    .ok { q with log := q.log ++ [blockToGF128 x.v * (blockToGF128 x.v + 1)] }

private lemma blockToGF128_boolBlock (b : Bool) :
    blockToGF128 (boolBlock b) = boolToRing GF128 b := by
  cases b
  · exact blockToGF128_zero
  · exact blockToGF128_one

/-- Non-vacuity witness: `gf128EvalQs` satisfies `QsFieldSemantics` over `GF128`. -/
noncomputable def gf128EvalQsSemantics (witLen maxDeg : ℕ) :
    QsFieldSemantics gf128EvalQs GF128 where
  inv := fun _ => True
  witLen := witLen
  maxDeg := maxDeg
  wit := fun q i => boolToRing GF128 (q.bits i)
  bitVal := fun x => blockToGF128 x.v
  valVal := fun x => blockToGF128 x.top
  constraints := fun q => q.log
  witness_bit_spec := fun _ _ => ⟨_, rfl, blockToGF128_boolBlock _⟩
  bit_const_spec := fun _ => ⟨_, rfl, blockToGF128_boolBlock _⟩
  bit_add_spec := fun a b _ => ⟨_, rfl, blockToGF128_xor a.v b.v⟩
  bit_add_one_spec := fun a _ => ⟨_, rfl, by rw [blockToGF128_xor, blockToGF128_one]⟩
  bit_lift_spec := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  bit_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩
  bit_to_val_spec := fun _ _ => ⟨_, rfl, rfl⟩
  bit_val_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩
  val_add_spec := fun a b _ => ⟨_, rfl, blockToGF128_xor a.top b.top⟩
  val_lift_spec := fun _ _ _ _ => ⟨_, rfl, rfl⟩
  val_mul_spec := fun _ a b _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩
  add_constraint_spec := fun _ _ _ => ⟨_, rfl, trivial, rfl, rfl⟩
  add_bit_constraint_spec := fun _ _ _ => ⟨_, rfl, trivial, rfl, rfl⟩
  val_const_spec := fun _ _ => ⟨_, rfl, rfl⟩
  val_scale_spec := fun _ _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩
  combine8_spec := fun _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩
  witness_byte_spec := fun _ _ => ⟨_, rfl, blockToGF128_gf128ToBlock _⟩

@[simp] theorem gf128EvalQsSemantics_inv (witLen maxDeg : ℕ) (q : GF128EvalState) :
    (gf128EvalQsSemantics witLen maxDeg).inv q = True := by rfl

@[simp] theorem gf128EvalQsSemantics_witLen (witLen maxDeg : ℕ) :
    (gf128EvalQsSemantics witLen maxDeg).witLen = witLen := by rfl

@[simp] theorem gf128EvalQsSemantics_maxDeg (witLen maxDeg : ℕ) :
    (gf128EvalQsSemantics witLen maxDeg).maxDeg = maxDeg := by rfl

@[simp] theorem gf128EvalQsSemantics_wit (witLen maxDeg : ℕ) (q : GF128EvalState) (i : ℕ) :
    (gf128EvalQsSemantics witLen maxDeg).wit q i = boolToRing GF128 (q.bits i) := by rfl

@[simp] theorem gf128EvalQsSemantics_constraints (witLen maxDeg : ℕ) (q : GF128EvalState) :
    (gf128EvalQsSemantics witLen maxDeg).constraints q = q.log := by rfl

/-- The Aeneas-extracted default `Qs.add_bit_constraint.default` matches `x * (x + 1) = 0`. -/
theorem add_bit_constraint_default_spec {Q Mac F : Type} [CommRing F] [CharP F 2]
    {inst : voleith.qs.Qs Q Mac} (S : QsSemantics inst F) {q : Q}
    (x : voleith.qs.QsBit Mac 1#usize) (hq : S.inv q) (hdeg : 2 ≤ S.maxDeg) :
    ∃ q', voleith.qs.Qs.add_bit_constraint.default inst q x = .ok q' ∧
      S.inv q' ∧ S.wit q' = S.wit q ∧
      S.constraints q' = S.constraints q ++ [S.bitVal x * (S.bitVal x + 1)] := by
  unfold voleith.qs.Qs.add_bit_constraint.default
  obtain ⟨y, hy, hyv⟩ := S.bit_add_one_spec x hq
  obtain ⟨p, hp, hpv⟩ := S.bit_mul_spec 2#usize x y hq (by decide)
  obtain ⟨v, hv, hvv⟩ := S.bit_to_val_spec p hq
  obtain ⟨q', hq', hinv', hwit', hc'⟩ := S.add_constraint_spec v hq hdeg
  refine ⟨q', ?_, hinv', hwit', ?_⟩
  · simp [hy, hp, hv, hq']
  · rw [hc', hvv, hpv, hyv]

/-- Stateless `core::array::from_fn` wrapper returning an explicit `Result.ok` array whose
elements satisfy `P`. -/
theorem from_fn_stateless_spec.{u} {α Env : Type u} {n : Std.Usize}
    (fnInst : core.ops.function.FnMut Env Std.Usize α) (env : Env)
    (P : ℕ → α → Prop)
    (hstep : ∀ (i : Std.Usize), i.val < n.val →
      ∃ x, fnInst.call_mut env i = .ok (x, env) ∧ P i.val x) :
    ∃ arr : Aeneas.Std.Array α n,
      core.array.from_fn n fnInst env = .ok arr ∧
      ∀ k : Fin n.val, P k.val (arr.val[k.val]'(by rw [arr.property]; exact k.isLt)) := by
  have hs := core.array.from_fn.spec n fnInst env (fun _ g => g = env) P rfl (by
    rintro i g hi rfl
    obtain ⟨x, hx, hPx⟩ := hstep i hi
    rw [hx, WP.spec_ok]
    exact ⟨hPx, rfl⟩)
  cases hres : core.array.from_fn n fnInst env with
  | ret arr =>
    have hp := (WP.spec_ok arr).mp (hres ▸ hs)
    exact ⟨arr, rfl, fun k => hp k.val (by rw [arr.property]; exact k.isLt)⟩
  | vis e k => exact ((WP.spec_vis e k).mp (hres ▸ hs)).elim
  | div => exact (WP.spec_div.mp (hres ▸ hs)).elim

end VoleMoleRefinement
