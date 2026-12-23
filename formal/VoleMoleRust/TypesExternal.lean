/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Concrete, axiom-free Lean models for the opaque external types referenced by `VoleMoleRust`.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-- `[std::sync::once_lock::OnceLock]` (only referenced by `ParamSet::crt`). -/
@[rust_type "std::sync::once_lock::OnceLock"]
def std.sync.once_lock.OnceLock.{u} (T : Type u) : Type u := Option T

/-- `[subtle::Choice]`: constant-time boolean choice (`Choice(0) = false`, `Choice(1) = true`). -/
@[rust_type "subtle::Choice"]
abbrev subtle.Choice : Type := Bool

/-- `[vole_mole::voleith::hash::Shake]`: absorbed byte transcript and squeeze offset. -/
structure voleith.hash.Shake (RATE : Std.Usize) where
  absorbed : List Std.U8
  offset : Nat

/-- `[vole_mole::uov::Error]`. -/
def uov.Error : Type := Unit

/-- `[vole_mole::uov::PublicKey]`: abstract UOV public key with evaluation map, expanded
monomial table, and 32-byte public-key digest. -/
structure uov.PublicKey where
  evalFn : Array Std.U8 119#usize → Array Std.U8 45#usize
  expandedBytes : Slice Std.U8
  digestBytes : Array Std.U8 32#usize

/-- `[vole_mole::uov::SecretKey]`: abstract UOV preimage solver `(pk, t) ↦ Result s Error`. -/
structure uov.SecretKey where
  signFn : uov.PublicKey → Array Std.U8 45#usize →
    core.result.Result (Array Std.U8 119#usize) uov.Error

/-- `[vole_mole::voleith::block::Block]`: 128-bit little-endian SIMD block (`[u64; 2]`). -/
abbrev voleith.block.Block : Type := BitVec 128

/-- `[vole_mole::voleith::crt::CrtTables]` (opaque precomputed table handle, unused in proofs). -/
def voleith.crt.CrtTables : Type := Unit

/-- `[vole_mole::voleith::crt::Crt]` (opaque CRT runtime handle, unused in proofs). -/
def voleith.crt.Crt : Type := Unit
