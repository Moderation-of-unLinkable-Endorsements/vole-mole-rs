/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Concrete, axiom-free Lean models for the opaque external functions referenced by `VoleMoleRust`.
module
public import Aeneas
public import VoleMoleRust.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

open vole_mole

/-! ### Standard library & `subtle` shims -/

/-- `[core::iter::traits::iterator::Iterator::map]`. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::map"]
def core.iter.traits.iterator.Iterator.map.default
  {Self : Type _} {B : Type _} {F : Type _} {Clause0_Item : Type _}
  (_IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
  (_opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F Clause0_Item B)
  (iter : Self) (f : F) : Result (core.iter.adapters.map.Map Self F) :=
  ok ⟨iter, f⟩

/-- `[core::iter::adapters::map::Map::next]`. -/
@[rust_fun
  "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
  {B : Type _} {I : Type _} {F : Type _} {Clause0_Item : Type _}
  (traitsiteratorIteratorInst : core.iter.traits.iterator.Iterator I Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemBInst : core.ops.function.FnMut F Clause0_Item B)
  (m : core.iter.adapters.map.Map I F) :
  Result ((Option B) × (core.iter.adapters.map.Map I F)) := do
  let (item?, iter') ← traitsiteratorIteratorInst.next m.iter
  match item? with
  | none => ok (none, ⟨iter', m.f⟩)
  | some x =>
    let (y, f') ← opsfunctionFnMutFTupleClause0_ItemBInst.call_mut m.f x
    ok (some y, ⟨iter', f'⟩)

/-- `[core::num::error::TryFromIntError::fmt]` (`Debug` impl used only by `Result::expect`). -/
@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
  (_e : core.num.error.TryFromIntError) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (.Ok (), f)

/-- Bounded trailing-zero bit counter on natural numbers (exact for `n < 2 ^ limit`). -/
def natTrailingZeros (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if n % 2 = 1 then 0 else 1 + natTrailingZeros (n / 2) k

private lemma natTrailingZeros_le (n k : Nat) : natTrailingZeros n k ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold natTrailingZeros
    split_ifs
    · exact Nat.zero_le _
    · have := ih (n / 2); omega

/-- `[core::num::{usize}::trailing_zeros]`. -/
@[rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros (x : Std.Usize) : Result Std.U32 :=
  ok (UScalar.ofNatCore (ty := .U32) (natTrailingZeros x.val System.Platform.numBits) (by
    have h1 := natTrailingZeros_le x.val System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;>
      (simp only [UScalarTy.numBits, h] at h1 ⊢; omega)))

/-- `[std::sync::once_lock::OnceLock::new]`. -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::new"]
def std.sync.once_lock.OnceLock.new (T : Type _) :
  Result (std.sync.once_lock.OnceLock T) :=
  ok none

/-- `[std::sync::once_lock::OnceLock::get_or_init]`. -/
@[rust_fun
  "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
def std.sync.once_lock.OnceLock.get_or_init
  {T : Type _} {F : Type _}
  (fnOnceInst : core.ops.function.FnOnce F Unit T)
  (cell : std.sync.once_lock.OnceLock T) (f : F) : Result T :=
  match cell with
  | some v => ok v
  | none => fnOnceInst.call_once f ()

/-- `[subtle::ConstantTimeEq for u64]::ct_eq`. -/
@[rust_fun "subtle::{subtle::ConstantTimeEq<u64>}::ct_eq"]
def U64.Insts.SubtleConstantTimeEq.ct_eq (a b : Std.U64) : Result subtle.Choice :=
  ok (a == b)

/-- `[subtle::ConditionallySelectable for u8]::conditional_select`. -/
@[rust_fun "subtle::{subtle::ConditionallySelectable<u8>}::conditional_select"]
def U8.Insts.SubtleConditionallySelectable.conditional_select
  (a b : Std.U8) (choice : subtle.Choice) : Result Std.U8 :=
  ok (if choice then b else a)

/-! ### Exact FIPS 202 `Keccak-f[1600]` / `SHAKE` sponge model (`vole_mole::voleith::hash`) -/

def voleith.hash.keccakF1600RC : List (BitVec 64) :=
  [ 0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808a#64, 0x8000000080008000#64,
    0x000000000000808b#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
    0x000000000000008a#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000a#64,
    0x000000008000808b#64, 0x800000000000008b#64, 0x8000000000008089#64, 0x8000000000008003#64,
    0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800a#64, 0x800000008000000a#64,
    0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64 ]

def voleith.hash.keccakF1600Rho (x y : Nat) : Nat :=
  match x, y with
  | 0, 0 => 0  | 1, 0 => 1  | 2, 0 => 62 | 3, 0 => 28 | 4, 0 => 27
  | 0, 1 => 36 | 1, 1 => 44 | 2, 1 => 6  | 3, 1 => 55 | 4, 1 => 20
  | 0, 2 => 3  | 1, 2 => 10 | 2, 2 => 43 | 3, 2 => 25 | 4, 2 => 39
  | 0, 3 => 41 | 1, 3 => 45 | 2, 3 => 15 | 3, 3 => 21 | 4, 3 => 8
  | 0, 4 => 18 | 1, 4 => 2  | 2, 4 => 61 | 3, 4 => 56 | 4, 4 => 14
  | _, _ => 0

def voleith.hash.keccakF1600Round (a : List (BitVec 64)) (rc : BitVec 64) : List (BitVec 64) :=
  let get (st : List (BitVec 64)) (x y : Nat) : BitVec 64 := st.getD (x + 5 * y) 0#64
  let c (x : Nat) : BitVec 64 :=
    get a x 0 ^^^ get a x 1 ^^^ get a x 2 ^^^ get a x 3 ^^^ get a x 4
  let d (x : Nat) : BitVec 64 :=
    c ((x + 4) % 5) ^^^ (c ((x + 1) % 5)).rotateLeft 1
  let a1 : List (BitVec 64) :=
    (List.range 25).map fun i => (a.getD i 0#64) ^^^ d (i % 5)
  let b : List (BitVec 64) :=
    (List.range 25).map fun i =>
      let x := i % 5
      let y := i / 5
      let sx := (x + 3 * y) % 5
      let sy := x
      (get a1 sx sy).rotateLeft (voleith.hash.keccakF1600Rho sx sy)
  (List.range 25).map fun i =>
    let x := i % 5
    let y := i / 5
    let v := get b x y ^^^ (~~~(get b ((x + 1) % 5) y) &&& get b ((x + 2) % 5) y)
    if i == 0 then v ^^^ rc else v

def voleith.hash.keccakF1600 (st : List (BitVec 64)) : List (BitVec 64) :=
  voleith.hash.keccakF1600RC.foldl voleith.hash.keccakF1600Round st

def voleith.hash.xorStateByte (st : List (BitVec 64)) (pos : Nat) (b : Std.U8) :
    List (BitVec 64) :=
  let idx := pos / 8
  let shift := 8 * (pos % 8)
  st.set idx ((st.getD idx 0#64) ^^^ (b.bv.setWidth 64 <<< shift))

def voleith.hash.getStateByte (st : List (BitVec 64)) (pos : Nat) : Std.U8 :=
  let w := st.getD (pos / 8) 0#64
  UScalar.mk ((w >>> (8 * (pos % 8))).setWidth 8)

def voleith.hash.shakeAbsorbAux (rate : Nat) (st : List (BitVec 64)) (pos : Nat) :
    List Std.U8 → List (BitVec 64) × Nat
  | [] => (st, pos)
  | b :: bs =>
    let st' := voleith.hash.xorStateByte st pos b
    let pos' := pos + 1
    if pos' == rate then voleith.hash.shakeAbsorbAux rate (voleith.hash.keccakF1600 st') 0 bs
    else voleith.hash.shakeAbsorbAux rate st' pos' bs

def voleith.hash.shakeSqueezeBlock (rate : Nat) (st : List (BitVec 64)) : List Std.U8 :=
  (List.range rate).map (voleith.hash.getStateByte st)

def voleith.hash.shakeSqueezeFrom (rate : Nat) (st : List (BitVec 64)) : Nat → List Std.U8
  | 0 => []
  | blocks + 1 =>
    voleith.hash.shakeSqueezeBlock rate st ++
      voleith.hash.shakeSqueezeFrom rate (voleith.hash.keccakF1600 st) blocks

/-- Exact FIPS 202 SHAKE sponge output bytes `[offset .. offset + len)` for `rate`-byte SHAKE
(`168` for SHAKE128, `136` for SHAKE256) with domain suffix `0x1f` and final bit `0x80`. -/
def voleith.hash.shakeBytes (rate : Nat) (absorbed : List Std.U8) (offset len : Nat) :
    List Std.U8 :=
  if rate = 0 ∨ rate > 200 then
    List.replicate len 0#u8
  else
    let (st0, pos0) := voleith.hash.shakeAbsorbAux rate (List.replicate 25 0#64) 0 absorbed
    let st1 := voleith.hash.xorStateByte st0 pos0 0x1f#u8
    let st2 := voleith.hash.xorStateByte st1 (rate - 1) 0x80#u8
    let stP := voleith.hash.keccakF1600 st2
    let total := offset + len
    let blocks := (total + rate - 1) / rate
    ((voleith.hash.shakeSqueezeFrom rate stP blocks).drop offset).take len

private lemma length_shakeSqueezeFrom (rate : Nat) (st : List (BitVec 64)) (blocks : Nat) :
    (voleith.hash.shakeSqueezeFrom rate st blocks).length = blocks * rate := by
  induction blocks generalizing st with
  | zero => simp [voleith.hash.shakeSqueezeFrom]
  | succ b ih =>
    simp [voleith.hash.shakeSqueezeFrom, voleith.hash.shakeSqueezeBlock, ih, Nat.succ_mul,
      Nat.add_comm]

theorem voleith.hash.length_shakeBytes (rate : Nat) (absorbed : List Std.U8) (offset len : Nat) :
    (voleith.hash.shakeBytes rate absorbed offset len).length = len := by
  unfold voleith.hash.shakeBytes
  split_ifs with h
  · simp
  · have hr : 0 < rate := by omega
    rw [List.length_take, List.length_drop, length_shakeSqueezeFrom]
    have hmul : offset + len ≤ ((offset + len + rate - 1) / rate) * rate := by
      have hdiv := Nat.div_add_mod (offset + len + rate - 1) rate
      have hmod := Nat.mod_lt (offset + len + rate - 1) hr
      rw [Nat.mul_comm] at hdiv
      omega
    omega

/-- `[vole_mole::voleith::hash::Shake::new]`. -/
def voleith.hash.Shake.new (RATE : Std.Usize) : Result (voleith.hash.Shake RATE) :=
  ok ⟨[], 0⟩

/-- `[vole_mole::voleith::hash::Shake::update]`. -/
def voleith.hash.Shake.update {RATE : Std.Usize}
  (h : voleith.hash.Shake RATE) (data : Slice Std.U8) :
  Result (voleith.hash.Shake RATE × (voleith.hash.Shake RATE → voleith.hash.Shake RATE)) :=
  ok (⟨h.absorbed ++ data.val, h.offset⟩, id)

/-- `[vole_mole::voleith::hash::Shake::update_byte]`. -/
def voleith.hash.Shake.update_byte {RATE : Std.Usize}
  (h : voleith.hash.Shake RATE) (b : Std.U8) :
  Result (voleith.hash.Shake RATE × (voleith.hash.Shake RATE → voleith.hash.Shake RATE)) :=
  ok (⟨h.absorbed ++ [b], h.offset⟩, id)

/-- `[vole_mole::voleith::hash::Shake::squeeze]`. -/
def voleith.hash.Shake.squeeze {RATE : Std.Usize}
  (h : voleith.hash.Shake RATE) (out : Slice Std.U8) :
  Result (voleith.hash.Shake RATE × Slice Std.U8) :=
  let bs := voleith.hash.shakeBytes RATE.val h.absorbed h.offset out.val.length
  let out' : Slice Std.U8 := Slice.from bs (by
    rw [voleith.hash.length_shakeBytes]; exact out.property)
  ok (⟨h.absorbed, h.offset + out.val.length⟩, out')

/-- `[vole_mole::voleith::hash::Shake::finalize]`. -/
def voleith.hash.Shake.finalize {RATE : Std.Usize} (N : Std.Usize)
  (h : voleith.hash.Shake RATE) : Result (Array Std.U8 N) :=
  let bs := voleith.hash.shakeBytes RATE.val h.absorbed h.offset N.val
  ok (Array.make N bs (voleith.hash.length_shakeBytes RATE.val h.absorbed h.offset N.val))

/-! ### Abstract UOV key interface (`vole_mole::uov`) -/

/-- `[vole_mole::uov::SecretKey::derive_preimage]`. -/
def uov.SecretKey.derive_preimage
  (sk : uov.SecretKey) (pk : uov.PublicKey) (target : Array Std.U8 45#usize) :
  Result (core.result.Result (Array Std.U8 119#usize) uov.Error) :=
  ok (sk.signFn pk target)

/-- `[vole_mole::uov::PublicKey::eval]`. -/
def uov.PublicKey.eval
  (pk : uov.PublicKey) (s : Array Std.U8 119#usize) : Result (Array Std.U8 45#usize) :=
  ok (pk.evalFn s)

/-- `[vole_mole::uov::PublicKey::expanded]`. -/
def uov.PublicKey.expanded (pk : uov.PublicKey) : Result (Slice Std.U8) :=
  ok pk.expandedBytes

/-- `[vole_mole::uov::PublicKey::digest]`. -/
def uov.PublicKey.digest (pk : uov.PublicKey) : Result (Array Std.U8 32#usize) :=
  ok pk.digestBytes

/-! ### Exact 128-bit carry-less SIMD block model (`vole_mole::voleith::block`) -/

/-- Exact 64×64 → 128 carry-less multiplication over `GF(2)`. -/
def voleith.block.clmul64 (a b : BitVec 64) : BitVec 128 :=
  (List.range 64).foldl
    (fun acc i => if a.getLsbD i then acc ^^^ (b.setWidth 128 <<< i) else acc)
    0#128

/-- `[vole_mole::voleith::block::Block::clone]`. -/
def voleith.block.Block.Insts.CoreCloneClone.clone
  (a : voleith.block.Block) : Result voleith.block.Block := ok a

/-- `[vole_mole::voleith::block::Block::ZERO]`. -/
def voleith.block.Block.ZERO : Result voleith.block.Block := ok 0#128

/-- `[vole_mole::voleith::block::Block::from_u128_const]`. -/
def voleith.block.Block.from_u128_const (x : Std.U128) : Result voleith.block.Block :=
  ok x.bv

/-- `[vole_mole::voleith::block::Block::load]`: little-endian load of the first 16 bytes. -/
def voleith.block.Block.load (s : Slice Std.U8) : Result voleith.block.Block :=
  if h : 16 ≤ s.val.length then
    let bs : List (BitVec 8) := (s.val.take 16).map UScalar.bv
    let hlen : bs.length = 16 := by simp [bs, h]
    ok (BitVec.cast (by rw [hlen]) (BitVec.fromLEBytes bs))
  else
    fail .panic

/-- `[vole_mole::voleith::block::Block::clmul_ll]`: `a.lo * b.lo` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_ll
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.setWidth 64) (b.setWidth 64))

/-- `[vole_mole::voleith::block::Block::clmul_hh]`: `a.hi * b.hi` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_hh
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.extractLsb' 64 64) (b.extractLsb' 64 64))

/-- `[vole_mole::voleith::block::Block::clmul_lh]`: `a.lo * b.hi` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_lh
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.setWidth 64) (b.extractLsb' 64 64))

/-- `[vole_mole::voleith::block::Block::clmul_hl]`: `a.hi * b.lo` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_hl
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.extractLsb' 64 64) (b.setWidth 64))

/-- `[vole_mole::voleith::block::Block::shl64]`: shift left by 64 bits `(0, self.lo)`. -/
def voleith.block.Block.shl64 (a : voleith.block.Block) : Result voleith.block.Block :=
  ok (a <<< 64)

/-- `[vole_mole::voleith::block::Block::shr64]`: shift right by 64 bits `(self.hi, 0)`. -/
def voleith.block.Block.shr64 (a : voleith.block.Block) : Result voleith.block.Block :=
  ok (a >>> 64)

/-- `[vole_mole::voleith::block::Block::bitxor]`. -/
def voleith.block.Block.Insts.CoreOpsBitBitXorBlockBlock.bitxor
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (a ^^^ b)

/-- `[vole_mole::voleith::block::Block::bitxor_assign]`. -/
def voleith.block.Block.Insts.CoreOpsBitBitXorAssignBlock.bitxor_assign
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (a ^^^ b)

/-! ### CRT table constants (`vole_mole::voleith::crt_tables`) -/

/-- `[vole_mole::voleith::crt::Crt::new]`. -/
def voleith.crt.Crt.new (_t : voleith.crt.CrtTables) : Result voleith.crt.Crt := ok ()

/-- `[vole_mole::voleith::crt_tables::em128f::TAU]` (`src/voleith/crt_tables/em128f.rs:19`). -/
def voleith.crt_tables.em128f.TAU : Result Std.Usize := ok 17#usize

/-- `[vole_mole::voleith::crt_tables::em128f::DELTA_BITS]` (`src/voleith/crt_tables/em128f.rs:20`). -/
def voleith.crt_tables.em128f.DELTA_BITS : Result Std.Usize := ok 120#usize

/-- `[vole_mole::voleith::crt_tables::em128f::N_MULT]` (`src/voleith/crt_tables/em128f.rs:21`). -/
def voleith.crt_tables.em128f.N_MULT : Result Std.Usize := ok 312#usize

/-- `[vole_mole::voleith::crt_tables::em128f::TABLES]`. -/
def voleith.crt_tables.em128f.TABLES : Result voleith.crt.CrtTables := ok ()

/-- `[vole_mole::voleith::crt_tables::em128s::TAU]` (`src/voleith/crt_tables/em128s.rs:19`). -/
def voleith.crt_tables.em128s.TAU : Result Std.Usize := ok 11#usize

/-- `[vole_mole::voleith::crt_tables::em128s::DELTA_BITS]` (`src/voleith/crt_tables/em128s.rs:20`). -/
def voleith.crt_tables.em128s.DELTA_BITS : Result Std.Usize := ok 121#usize

/-- `[vole_mole::voleith::crt_tables::em128s::N_MULT]` (`src/voleith/crt_tables/em128s.rs:21`). -/
def voleith.crt_tables.em128s.N_MULT : Result Std.Usize := ok 312#usize

/-- `[vole_mole::voleith::crt_tables::em128s::TABLES]`. -/
def voleith.crt_tables.em128s.TABLES : Result voleith.crt.CrtTables := ok ()
