/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Concrete, axiom-free models for the opaque external types of PR #45 (`4d1ea28`) ACT issuance.
-- `uov.PublicKey` and `uov.SecretKey` are modeled as arbitrary evaluation/signing functions so
-- refinement theorems hold universally over every UOV implementation with zero custom axioms.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/-- `[vole_mole::voleith::hash::Shake]`: transcript of absorbed bytes and squeeze offset. -/
structure voleith.hash.Shake (RATE : Std.Usize) where
  absorbed : List Std.U8
  offset : Nat

/-- `[vole_mole::uov::Error]`. -/
def uov.Error : Type := Unit

/-- `[vole_mole::uov::PublicKey]`: abstract UOV public-map evaluator `s ↦ P(s)`. -/
structure uov.PublicKey where
  evalFn : Array Std.U8 119#usize → Array Std.U8 45#usize

/-- `[vole_mole::uov::SecretKey]`: abstract UOV preimage solver `(pk, t) ↦ Result s Error`. -/
structure uov.SecretKey where
  signFn : uov.PublicKey → Array Std.U8 45#usize →
    core.result.Result (Array Std.U8 119#usize) uov.Error
