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

/-- `[vole_mole::voleith::block::Block]`: 128-bit little-endian SIMD block (`[u64; 2]`). -/
abbrev voleith.block.Block : Type := BitVec 128

/-- `[vole_mole::voleith::crt::CrtTables]` (opaque precomputed table handle, unused in proofs). -/
def voleith.crt.CrtTables : Type := Unit

/-- `[vole_mole::voleith::crt::Crt]` (opaque CRT runtime handle, unused in proofs). -/
def voleith.crt.Crt : Type := Unit
