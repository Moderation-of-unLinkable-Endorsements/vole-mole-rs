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

/-- `[core::num::{usize}::ilog2]`: floor `log2`, panicking on `0`. -/
@[rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (x : Std.Usize) : Result Std.U32 :=
  if h0 : x.val = 0 then
    fail .panic
  else
    ok (UScalar.ofNatCore (ty := .U32) x.val.log2 (by
      have hx : x.val < 2 ^ 64 := by
        have h := x.hmax
        have hs : System.Platform.numBits = 32 ∨ System.Platform.numBits = 64 :=
          System.Platform.numBits_eq
        rcases hs with hs | hs
        · simp_all [UScalarTy.numBits]; omega
        · simp_all [UScalarTy.numBits]
      have hlog : x.val.log2 < 64 := by
        by_contra hge
        have hle : 2 ^ 64 ≤ 2 ^ x.val.log2 := Nat.pow_le_pow_right (by omega) (by omega)
        have hpow : 2 ^ x.val.log2 ≤ x.val := Nat.log2_self_le h0
        omega
      simp only [UScalarTy.numBits]
      omega))

/-- `[core::option::Option::branch]` (`Try` trait for `?` on `Option`). -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch
  {T : Type _} (o : Option T) :
  Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some x => ok (.Continue x)
  | none => ok (.Break none)

/-- `[core::option::Option::from_residual]`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  (T : Type _) (_r : Option Never) : Result (Option T) :=
  ok none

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

/-- `[vole_mole::uov::M]` (`src/uov/mod.rs:42`). -/
def uov.M : Result Std.Usize := ok 45#usize

/-- `[vole_mole::uov::N]` (`src/uov/mod.rs:40`). -/
def uov.N : Result Std.Usize := ok 119#usize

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

/-- `[vole_mole::voleith::block::Block::clmul_ll]`: `a.lo * b.lo` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_ll
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.setWidth 64) (b.setWidth 64))

/-- `[vole_mole::voleith::block::Block::clmul_hh]`: `a.hi * b.hi` in `GF(2)[X]`. -/
def voleith.block.Block.clmul_hh
  (a b : voleith.block.Block) : Result voleith.block.Block :=
  ok (voleith.block.clmul64 (a.extractLsb' 64 64) (b.extractLsb' 64 64))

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
