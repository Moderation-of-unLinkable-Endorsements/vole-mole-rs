/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import Lean
import VoleMoleRefinement.Bridge
import VoleMoleRefinement.Grinding
import VoleMoleRefinement.KeccakPlain
import VoleMoleRefinement.KeccakCircuit
import VoleMoleRefinement.Gf128AndPolyMul
import VoleMoleRefinement.VoleMoleCircuits
import VoleMoleRefinement.Layout
import VoleMoleRefinement.UovRlc
import VoleMoleRefinement.Protocol

/-!
# Axiom audit and NIST FIPS 202 SHAKE KATs for `VoleMoleRefinement`

1. Verifies that every theorem across all 9 `VoleMoleRefinement.*` modules (and transitively every
   referenced `CslibFrontier.*` and `VoleMoleRust.*` declaration) depends only on the three
   standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero
   `Lean.ofReduceBool` / `Lean.trustCompiler`, and zero custom axioms in `VoleMoleRust.*External`.
2. Checks that `VoleMoleRust.*` declares zero custom `axiom`s.
3. Evaluates NIST FIPS 202 SHAKE128 / SHAKE256 Known-Answer Tests on the concrete external model
   `voleith.hash.shakeBytes` (including multi-block squeezing past the 168-byte rate).
-/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut refineCount : Nat := 0
  let mut seen : List Name := []
  let mut bad : Array (Name × List Name) := #[]
  let mut rustAxioms : Array Name := #[]
  for h : idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]
    let isRefine := modName == `VoleMoleRefinement || (`VoleMoleRefinement).isPrefixOf modName
    let isRust := modName == `VoleMoleRust || (`VoleMoleRust).isPrefixOf modName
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
    if isRust then
      let modData := env.header.moduleData[idx]!
      for cname in modData.constNames do
        if cname.isInternal then continue
        if let some (.axiomInfo _) := env.find? cname then
          rustAxioms := rustAxioms.push cname
  if !rustAxioms.isEmpty then
    throwError "Unexpected axioms in VoleMoleRust: {rustAxioms.toList}"
  if !bad.isEmpty then
    let msg := bad.toList.map (fun (c, ax) => s!"  {c}: {ax}") |> String.intercalate "\n"
    throwError "Unexpected axioms found:\n{msg}"
  if refineCount == 0 then
    throwError "Axiom audit found 0 VoleMoleRefinement theorems."
  -- NIST FIPS 202 SHAKE128 / SHAKE256 KATs on `voleith.hash.shakeBytes`
  let toNats (bs : List Aeneas.Std.U8) : List Nat := bs.map (fun b => b.val)
  let s128Empty := toNats (voleith.hash.shakeBytes 168 [] 0 32)
  let exp128Empty : List Nat :=
    [127, 156, 43, 164, 232, 143, 130, 125, 97, 96, 69, 80, 118, 5, 133, 62,
     215, 59, 128, 147, 246, 239, 188, 136, 235, 26, 110, 172, 250, 102, 239, 38]
  if s128Empty != exp128Empty then
    throwError "SHAKE128('') KAT mismatch:\n  got: {s128Empty}\n  exp: {exp128Empty}"
  let s256Empty := toNats (voleith.hash.shakeBytes 136 [] 0 32)
  let exp256Empty : List Nat :=
    [70, 185, 221, 43, 11, 168, 141, 19, 35, 59, 63, 235, 116, 62, 235, 36,
     63, 205, 82, 234, 98, 184, 27, 130, 181, 12, 39, 100, 110, 213, 118, 47]
  if s256Empty != exp256Empty then
    throwError "SHAKE256('') KAT mismatch:\n  got: {s256Empty}\n  exp: {exp256Empty}"
  let abc : List Aeneas.Std.U8 := [97#u8, 98#u8, 99#u8]
  let s128Abc := toNats (voleith.hash.shakeBytes 168 abc 0 32)
  let exp128Abc : List Nat :=
    [88, 129, 9, 45, 216, 24, 191, 92, 248, 163, 221, 183, 147, 251, 203, 167,
     64, 151, 213, 197, 38, 166, 211, 95, 151, 184, 51, 81, 148, 15, 44, 200]
  if s128Abc != exp128Abc then
    throwError "SHAKE128('abc') KAT mismatch:\n  got: {s128Abc}\n  exp: {exp128Abc}"
  let s128AbcBlk2 := toNats (voleith.hash.shakeBytes 168 abc 168 32)
  let exp128AbcBlk2 : List Nat :=
    [106, 160, 27, 63, 90, 240, 87, 128, 95, 151, 63, 248, 236, 184, 178, 38,
     172, 50, 173, 166, 240, 28, 31, 205, 72, 24, 203, 0, 106, 165, 180, 205]
  if s128AbcBlk2 != exp128AbcBlk2 then
    throwError
      "SHAKE128('abc')[168..200] KAT mismatch:\n  got: {s128AbcBlk2}\n  exp: {exp128AbcBlk2}"
  logInfo m!"Axiom & FIPS 202 KAT audit passed: {refineCount} VoleMoleRefinement theorems checked; \
    0 VoleMoleRust axioms; axioms used: {seen.reverse}; 4/4 SHAKE128/256 KATs passed."
