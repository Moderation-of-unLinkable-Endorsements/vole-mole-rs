/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Concrete, axiom-free models for the opaque external functions of PR #45 (`4d1ea28`) ACT issuance.
-- `keccak_p800` delegates directly to the Aeneas-extracted `vole_mole.circuit.keccak800.keccak_p800`.
module
public import Aeneas
public import VoleMoleRust.Funs
public import VoleMoleRustPR45.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

open vole_mole_pr45

/-- `[vole_mole::voleith::hash::Shake::new]`. -/
def voleith.hash.Shake.new (RATE : Std.Usize) : Result (voleith.hash.Shake RATE) :=
  ok ⟨[], 0⟩

/-- `[vole_mole::voleith::hash::Shake::update]`. -/
def voleith.hash.Shake.update {RATE : Std.Usize}
  (h : voleith.hash.Shake RATE) (data : Slice Std.U8) :
  Result (voleith.hash.Shake RATE × (voleith.hash.Shake RATE → voleith.hash.Shake RATE)) :=
  ok (⟨h.absorbed ++ data.val, h.offset⟩, id)

/-- `[vole_mole::voleith::hash::Shake::squeeze]`: parameterized output placeholder (same length). -/
def voleith.hash.Shake.squeeze {RATE : Std.Usize}
  (h : voleith.hash.Shake RATE) (out : Slice Std.U8) :
  Result (voleith.hash.Shake RATE × Slice Std.U8) :=
  ok (⟨h.absorbed, h.offset + out.val.length⟩, out)

/-- `[vole_mole::circuit::keccak800::keccak_p800]`: reuses the extracted Rust permutation. -/
noncomputable def circuit.keccak800.keccak_p800
  (s : Array Std.U8 100#usize) : Result (Array Std.U8 100#usize) :=
  vole_mole.circuit.keccak800.keccak_p800 s

/-- `[vole_mole::uov::SecretKey::derive_preimage]`. -/
def uov.SecretKey.derive_preimage
  (sk : uov.SecretKey) (pk : uov.PublicKey) (target : Array Std.U8 45#usize) :
  Result (core.result.Result (Array Std.U8 119#usize) uov.Error) :=
  ok (sk.signFn pk target)

/-- `[vole_mole::uov::PublicKey::eval]`. -/
def uov.PublicKey.eval
  (pk : uov.PublicKey) (s : Array Std.U8 119#usize) : Result (Array Std.U8 45#usize) :=
  ok (pk.evalFn s)
