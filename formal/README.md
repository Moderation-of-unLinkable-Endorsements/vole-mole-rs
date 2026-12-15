# Aeneas Rust Refinement against `cslib-frontier` (`formal/`)

This directory contains a standalone Lean 4 (`v4.37.0-rc2`) refinement package proving that
Charon + Aeneas extractions of the `vole-mole` Rust codebase terminate without panic or integer
overflow and match the semantic definitions, layouts, and degree-32 circuit specifications in
[`cslib-community/cslib-frontier`](https://github.com/cslib-community/cslib-frontier).

- **`VoleMoleRust` / `VoleMoleRustPR45`** (8,489 LOC total: 7,576 + 613 verbatim generated LOC, plus
  216 + 84 LOC of axiom-free `*External.lean` models): Charon + Aeneas extraction of the PR #46
  (`9f778b0`, plus the zero-cost `Qs` refactor) codebase and unmodified PR #45 (`4d1ea28`) ACT
  issuance.
- **`VoleMoleRefinement`** (9 modules, 11,883 LOC, 254 audited theorems / 117 public `theorem`s):
  machine-checked equivalence proofs linking the extracted Rust functions directly to
  `CslibFrontier.Crypto.Protocols.AnonymousToken.*` and
  `CslibFrontier.Crypto.Protocols.FAEST.ExtendedGrinding`.
- **Total Lean code:** 20,428 LOC (including `VoleMoleProofsTests/AxiomCheck.lean`, 56 LOC).

The cryptographic specifications, circuit-equivalence theorems, and security proofs live upstream in
`cslib-frontier` rather than in this repository:

- [`cslib-frontier#17459`](https://github.com/cslib-community/cslib-frontier/pull/17459):
  bidirectional ideal-permutation collision and keyed-PRF bounds (`IdealPerm.Collision`,
  `PRF.IdealPermModel`).
- [`cslib-frontier#17460`](https://github.com/cslib-community/cslib-frontier/pull/17460):
  extended challenge grinding and ideal-commitment 5-move VOLEitH bounds (`FAEST.ExtendedGrinding`).
- [`cslib-frontier#17461`](https://github.com/cslib-community/cslib-frontier/pull/17461):
  `VOLE-MOLE` KP800 layouts, degree-32 circuits (with public equation lemmas), `MintPresent`
  `IHAT`/`ACT` scheme definitions, correctness, and proof-free-issuance necessity ablations.
- Follow-up `cslib-frontier` PRs (staged separately): protocol-level computational security
  reductions (`IHAT` OMUF / challenge binding / unlinkability, `ACT` conservation / challenge
  binding / unlinkability, and concrete `VOLE-ACT` / `VOLE-IHAT` instantiations) with word-level
  PPT efficiency witnesses.

`cslib-frontier` is consumed as a pinned, **unmodified** Lake dependency (zero upstream patches,
**zero `import all` on `CslibFrontier.*`**), alongside
[`AeneasVerif/aeneas`](https://github.com/AeneasVerif/aeneas) (`b89ab1eb`, release
`nightly-2026.12.14-b89ab1e`, `subDir = "backends/lean"`) with a 2-line Lean 4.37 compatibility
patch (`patches/aeneas-v437.patch`: replaces `env.constants.find! n` with `env.find? n` in
`AeneasMeta/Utils.lean:77` and sets `preferReleaseBuild := false`).

`lake test` (`VoleMoleProofsTests/AxiomCheck.lean`) verifies that all **254** `VoleMoleRefinement`
theorems — and transitively every referenced `CslibFrontier.*`, `VoleMoleRust.*`, and
`VoleMoleRustPR45.*` declaration — depend exclusively on the three standard Lean axioms:
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool` /
`Lean.trustCompiler`, and zero custom axioms in either the proofs or the Aeneas external models).

## Quick Start

Requires [elan](https://github.com/leanprover/elan). From `formal/`:

```bash
# 1. Resolve dependencies and apply the Aeneas Lean 4.37 compatibility patch
lake resolve-deps
git -C .lake/packages/aeneas apply "$PWD/patches/aeneas-v437.patch"

# 2. Fetch Mathlib's prebuilt cache
lake exe cache get

# 3. Fetch cslib-frontier's prebuilt Lake artifact cache (no upstream recompilation)
lake cache get \
  --service=cslib-frontier \
  --package=cslib-frontier \
  --repo=cslib-community/complexitylib

# 4. Build VoleMoleRust, VoleMoleRustPR45, and VoleMoleRefinement
lake build

# 5. Run the transitive axiom audit across all 254 VoleMoleRefinement theorems
lake test
```

*(Note: `lake build` is invoked without `--wfail` on the full workspace only because upstream
`Aeneas/Std/Scalar/Core.lean` emits `linter.deprecated.syntax` warnings on Lean 4.37 and the
auto-generated `VoleMoleRust/Funs.lean:4752` emits one `linter.checkUnivs` warning. All 9
`VoleMoleRefinement` modules and `VoleMoleRustPR45` build with zero errors and zero warnings.)*

### Re-running Charon + Aeneas Extraction

With `aeneas`, `charon`, and `charon-driver` from `nightly-2026.12.14-b89ab1e` and Rust toolchain
`nightly-2026-11-25` (`rustc-dev`, `llvm-tools`, `rust-src`):

```bash
AENEAS_BIN_DIR=/path/to/aeneas ./scripts/extract.sh
```

`VoleMoleRust/{Types,Funs}.lean` (7,576 LOC) are checked in verbatim with zero hand edits.
`VoleMoleRustPR45/{Types,Funs}.lean` (613 LOC) were extracted separately from the unmodified PR #45
commit (`4d1ea28`) with `--start-from` on `vole_mole::act::{com_state,tag_state,commit,tag}` and
`vole_mole::act::issue::{issue_request_with_seed,issue_response,PendingToken::finalize_issue}`
(namespace `vole_mole_pr45`), delegating `keccak_p800` directly to the extracted
`vole_mole.circuit.keccak800.keccak_p800` in `VoleMoleRustPR45/FunsExternal.lean`.

### Minimal Zero-Cost Rust Changes for Extraction

To make the PR #46 Rust source extractable by Charon/Aeneas with zero `#[cfg]` splits and identical
runtime memory layout (all 73 `cargo test --lib` tests and KATs pass unchanged), the accompanying
`refactor(qs)` commit (`10 files, +412/-246`) makes three small refactors:

1. Replaces `trait Qs`'s const-generic GATs (`type Bit<const D: usize>`, `type Val<const D: usize>`)
   with a single `type Mac: Copy` and concrete `QsBit<M, D> { mac: [M; D], v: Block }` /
   `QsVal<M, D> { c: [M; D], top: Block }` (`Prover`: `Mac = Block`; `Verifier` / `EvalQs`:
   `Mac = ()` ZST).
2. In `src/circuit/keccak800.rs`, inlines a 1-line reference-returning closure in the inverse `χ`
   step and replaces `a.iter_mut().enumerate()` with an indexed `for i in 0..a.len()` loop.
3. In `src/ihat/mod.rs`, chunks the 30-step `constrain_index_lt` and `mux_select` chains into six
   `#[inline(always)]` 5-step helpers (`lt_chunk_*`, `mux_chunk_*`) using explicit `let Some ... else`
   / `match` instead of `?`.

## Package Layout

```text
formal/
├── lakefile.toml                                # Pins mathlib, cslib-frontier, and aeneas @ b89ab1eb
├── lake-manifest.json                           # Locked transitive revisions (zero local paths)
├── lean-toolchain                               # leanprover/lean4:v4.37.0-rc2
├── patches/
│   └── aeneas-v437.patch                        # 2-line Lean 4.37 compatibility patch for Aeneas
├── scripts/
│   └── extract.sh                               # Reproducible Charon + Aeneas extraction for VoleMoleRust
├── VoleMoleRust/                                # Generated PR #46 extraction + axiom-free *External.lean
│   ├── {Types,Funs}.lean                        # Auto-generated by Charon + Aeneas (0 hand edits, 0 sorry)
│   └── {TypesExternal,FunsExternal}.lean        # Concrete models (Block := BitVec 128, exact clmul64, constants)
├── VoleMoleRustPR45/                            # Generated unmodified PR #45 (4d1ea28) ACT issuance extraction
│   ├── {Types,Funs}.lean                        # Auto-generated by Charon + Aeneas (0 hand edits, 0 sorry)
│   └── {TypesExternal,FunsExternal}.lean        # Abstract UOV {evalFn}/{signFn}, Shake model, shared keccak_p800
├── VoleMoleRefinement/                          # Rust MIR <-> CslibFrontier equivalence proofs (9 modules)
│   ├── Bridge.lean                              # Byte/array conversions, QsSemantics, zmod2EvalQs witness
│   ├── Layout.lean                              # KP800 state encodings (PR #45 & #46), selector & wire layouts
│   ├── Grinding.lean                            # extra_grinding_ok, extra_grind_bits_for_degree, grinding_ok
│   ├── KeccakPlain.lean                         # RHO, RC (from rc_bit LFSR), round800, keccak_p800, s7 encoder
│   ├── KeccakCircuit.lean                       # qs_keccak s7 MitM circuit (theta/rho/pi, inverse, backward3)
│   ├── SparseBalance.lean                       # carries, encode_carries, carry_step, add_balance_constraints
│   ├── RangeAndSelector.lean                    # cmp_pair, add_range_constraints, encode_selector, lt, mux_select
│   ├── Karatsuba.lean                           # GF(2^128) Wide (mod 0x87), gf128::mul, kmul_*, poly_mul
│   └── Protocol.lean                            # commit/tag/derive, PR #45 issue roundtrip, Act/IhatConfig bridge
└── VoleMoleProofsTests/
    └── AxiomCheck.lean                          # Transitive axiom audit over all 254 VoleMoleRefinement theorems
```

## Key Aeneas Refinement Theorems (`VoleMoleRefinement`)

Zero Rust-vs-Lean discrepancies were found across all refined functions:

| Module | LOC | Public `theorem`s | Upstream `CslibFrontier` target | Headline Results |
| --- | ---: | ---: | --- | --- |
| `Bridge` | 258 | 1 | `VoleMoleLayout`, `VoleMoleCommon`, `SparseCarryAndRange` | `QsSemantics`, `zmod2EvalQsSemantics` (non-vacuity), `add_bit_constraint_default_spec` |
| `Layout` | 1,258 | 17 | `AnonymousToken.VoleMoleLayout` | `act_{com,tag}_state_eq`, `pr45_act_{com,tag}_state_eq`, `pr45_act_tag_state_initBit`, `ihat_{com,derive}_state_eq`, `ihat_redeem_witness_bytes_eq`, `layout_with_degree_em128{f,s}_d32`, `layout_with_degree_fail_of_not_valid` |
| `Grinding` | 455 | 11 | `FAEST.ExtendedGrinding` | `extra_grinding_ok_eq`, `extra_grind_bits_for_degree_{spec,9,32}`, `grinding_ok_em128{f,s}_eq_grindingAccepted` |
| `KeccakPlain` | 1,055 | 6 | `Circuits.Keccak800Mitm`, `VoleMoleCommon` | `rho_eq`, `rc_eq` (from `rc_bit` LFSR), `round800_eq`, `keccak_p800_eq`, `encode_committed_states_eq` |
| `KeccakCircuit` | 2,599 | 11 | `Circuits.Keccak800Mitm` | `theta_rho_pi_spec`, `theta_rho_pi_inverse_spec`, `iota_chi_inverse_spec`, `qs_input_spec`, `backward3_spec`, `meet_spec`, `qs_keccak_spec`, `qs_keccak_iff` |
| `SparseBalance` | 1,643 | 17 | `Circuits.SparseCarryAndRange` | `carries_eq_carryChain`, `encode_carries_spec`, `carry_step_spec`, `add_balance_constraints_{spec,iff,complete}`, `add_{bit,output}_constraints_spec` |
| `RangeAndSelector` | 1,896 | 19 | `Circuits.SparseCarryAndRange` | `cmp_pair_spec`, `add_range_constraints_{spec,bool_iff,iff}`, `encode_selector_spec`, `constrain_index_lt_{spec,iff}`, `add_selector_constraints_{spec,field_iff,zmod2_iff}`, `mux_level_spec`, `mux_select_{spec,bool_spec}` |
| `Karatsuba` | 1,782 | 20 | Mathlib `Polynomial` / `ZMod 2` | `clmul64_toPoly`, `wide_{zero,xor,mul,add_mul,reduce}_spec`, `gf128_mul_spec`, `kmul_{2,3,4,8}_spec`, `kmul_{9,16}_add_spec`, `poly_mul_poly_spec`, `poly_mul_spec` (all 8 fast paths + 7 schoolbook fallbacks) |
| `Protocol` | 937 | 15 | `VoleAct.Scheme`, `VoleIhatD32.Scheme` | `act_{commit,tag}_eq`, `pr45_act_{commit,tag}_eq`, `ihat_{prefix,commit,derive}_eq`, `pr45_issue_{request_with_seed,response}_spec`, `pr45_finalize_issue_{spec,ok_iff}`, `pr45_issue_roundtrip`, `qs_keccak_matches_keccak_p800`, `rust_{act,ihat}_primitives_eq_vole{Act,Ihat}Config` |

## Trusted / Opaque Boundary & Remaining Unextracted Code

The Aeneas layer proves refinement for the extracted functions listed above; it is **not yet** a
whole-crate proof. Specifically, the following remain modeled/opaque or unextracted:

- **Opaque external models (`*External.lean`, axiom-free):**
  - `voleith::block::Block` (SIMD intrinsics, 3 `unsafe` lines, BearSSL `bmul64`) is modeled as
    `BitVec 128` with exact bit-level `clmul64` in `VoleMoleRust/FunsExternal.lean`.
  - `uov` (contains `unsafe` SIMD/raw-pointer `load45`/`store45` in `keygen`/`map`/`preimage`/`backend`)
    is modeled abstractly as `{ evalFn }` / `{ signFn }` in `VoleMoleRustPR45/TypesExternal.lean`;
    constants `uov::{M = 45, N = 119}` and `crt_tables::em128{f,s}::{TAU, DELTA_BITS, N_MULT}` are
    stated in `VoleMoleRust/FunsExternal.lean`.
  - `voleith::hash::Shake` (uses `hybrid_array` GATs) is modeled in `VoleMoleRustPR45/FunsExternal.lean`
    with a length-preserving placeholder `Shake.squeeze` (returns `out` unchanged;
    `pr45_issue_request_with_seed_spec` proves commitment/request consistency without relying on
    specific squeezed byte values).
  - Standard-library shims in `VoleMoleRust/FunsExternal.lean`: `Iterator::map`, `Map::next`,
    `usize::ilog2`, `Option::{branch,from_residual}`, and `OnceLock::{new,get_or_init}`.
- **Not yet extracted from Rust:**
  - `voleith::{aes, hash, bavc, crt, kos, vole}` and top-level
    `voleith::{prove, prove_commit, verify, verify_commit}` (`prove_commit` uses a labeled
    break-to-outer-loop).
  - `impl Qs for Prover` and `impl Qs for Verifier` (`combine8` / `val_mul` / `bit_val_mul` hit an
    Aeneas shared-loan-containing-borrow restriction on `&self: &Prover<'a>`). Circuit builders are
    proved against any `QsSemantics` backend (with `zmod2EvalQs` as a concrete non-vacuity witness),
    and the underlying `gf128::mul` + `qs::poly_mul` Karatsuba engine is verified directly.
  - Top-level relation wiring (`SpendRelation::constraints`, including PR #45's `is_init * t_j = 0`
    loop; `RedeemRelation::constraints`; `IssueRelation::constraints`),
    `circuit::uov::qs_eval_combined_public_map`, `ihat::add_signature_constraint` (nested
    `&[&PublicKey]` borrow), `act::spend::{spend_request, spend_response, finalize_spend}`, and
    `ihat::{issue, redeem}` wrappers.
  - `voleith::make_dst`, `circuit::keccak800::input_map`, and `circuit::keccak800::qs_byte` are
    extracted in `VoleMoleRust/Funs.lean` but do not yet have standalone refinement theorems.
- **Caller contract & protocol notes:**
  - **PR #45 `finalize_issue` initial-balance check:** `PendingToken::finalize_issue` accepts
    whichever `t_init` the issuer encodes and signs in `resp[0..8]`; callers must verify
    `tok.x == expected_c0` to match the fixed-count `ACT.unlinkExperiment` contract.
  - **Upstream security reductions:** `cslib-frontier#17461` supplies the scheme definitions,
    circuit equivalences, correctness theorems, and proof-free-issuance necessity ablations; the
    full protocol-level computational security reductions are staged separately in follow-up
    `cslib-frontier` PRs.
- **Private `import all` usage:** **Zero** `import all` on `CslibFrontier.*`. The sole remaining
  `import all` is `import all Aeneas.Std.Alloc.Vec.IntoIter` in `VoleMoleRefinement/KeccakCircuit.lean`
  (for `alloc.vec.FromIteratorVec.iterToList.eq_1`).
- **Toolchain TCB:** Lean 4 kernel, Charon/Aeneas translation fidelity, and `rustc`.
