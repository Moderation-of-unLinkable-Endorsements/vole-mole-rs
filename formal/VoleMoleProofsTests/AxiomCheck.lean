/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Lean
import VoleMoleRefinement.Bridge
import VoleMoleRefinement.Layout
import VoleMoleRefinement.Grinding
import VoleMoleRefinement.KeccakPlain
import VoleMoleRefinement.KeccakCircuit
import VoleMoleRefinement.SparseBalance
import VoleMoleRefinement.RangeAndSelector
import VoleMoleRefinement.Karatsuba
import VoleMoleRefinement.Protocol

/-!
# Axiom audit for `VoleMoleRefinement`

Verifies that every theorem in every `VoleMoleRefinement.*` module (and transitively every
referenced `CslibFrontier.*`, `VoleMoleRust.*`, and `VoleMoleRustPR45.*` declaration) depends
only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`,
no `Lean.ofReduceBool` / `Lean.trustCompiler`, and no custom axioms (including zero custom axioms
in the Aeneas external models `VoleMoleRust.*External` and `VoleMoleRustPR45.*External`).
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut refineCount : Nat := 0
  let mut seen : List Name := []
  let mut bad : Array (Name × List Name) := #[]
  for h : idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]
    let isRefine := modName == `VoleMoleRefinement || (`VoleMoleRefinement).isPrefixOf modName
    if isRefine then
      let modData := env.header.moduleData[idx]!
      for cname in modData.constNames do
        if cname.isInternal then continue
        let some (.thmInfo _) := env.find? cname | continue
        let axioms ← liftCoreM (collectAxioms cname)
        refineCount := refineCount + 1
        for ax in axioms do
          if ax ∉ seen then seen := ax :: seen
        let unexpected := axioms.toList.filter (· ∉ allowed)
        if !unexpected.isEmpty then
          bad := bad.push (cname, unexpected)
  if !bad.isEmpty then
    let msg := bad.toList.map (fun (c, ax) => s!"  {c}: {ax}") |> String.intercalate "\n"
    throwError "Unexpected axioms found:\n{msg}"
  if refineCount == 0 then
    throwError "Axiom audit found 0 VoleMoleRefinement theorems."
  logInfo m!"Axiom audit passed: {refineCount} VoleMoleRefinement theorems checked; \
    axioms used: {seen.reverse}."
