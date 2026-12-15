#!/usr/bin/env bash
# Reproducibly extract the vole-mole Rust crate to Lean 4 using Charon + Aeneas.
#
# Tested with Aeneas release `nightly-2026.12.14-b89ab1e` (which bundles the matching
# `charon` and `charon-driver` binaries) and Rust toolchain `nightly-2026-11-25`.
#
# Environment:
#   AENEAS_BIN_DIR  Optional directory containing `charon` and `aeneas` (defaults to PATH).
set -euo pipefail

script_dir="$(cd "$(dirname "$0")" && pwd)"
formal_dir="$(cd "$script_dir/.." && pwd)"
repo_root="$(cd "$formal_dir/.." && pwd)"

if [[ -n "${AENEAS_BIN_DIR:-}" ]]; then
  export PATH="$AENEAS_BIN_DIR:$PATH"
fi

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

llbc="$work/VoleMoleRust.llbc"

(
  cd "$repo_root"
  charon cargo --preset=aeneas \
    --dest-file "$llbc" \
    --start-from 'vole_mole::voleith::make_dst' \
    --start-from 'vole_mole::voleith::grinding_ok' \
    --start-from 'vole_mole::voleith::extra_grinding_ok' \
    --start-from 'vole_mole::voleith::params' \
    --start-from 'vole_mole::voleith::gf128::mul' \
    --start-from 'vole_mole::voleith::qs::poly_mul' \
    --start-from 'vole_mole::circuit::add_bit_constraints' \
    --start-from 'vole_mole::circuit::add_output_constraints' \
    --start-from 'vole_mole::circuit::keccak800::keccak_p800' \
    --start-from 'vole_mole::circuit::keccak800::encode_committed_states' \
    --start-from 'vole_mole::circuit::keccak800::input_map' \
    --start-from 'vole_mole::circuit::keccak800::qs_input' \
    --start-from 'vole_mole::circuit::keccak800::qs_keccak' \
    --start-from 'vole_mole::circuit::keccak800::qs_byte' \
    --start-from 'vole_mole::act::com_state' \
    --start-from 'vole_mole::act::tag_state' \
    --start-from 'vole_mole::act::commit' \
    --start-from 'vole_mole::act::tag' \
    --start-from 'vole_mole::act::spend::carries' \
    --start-from 'vole_mole::act::spend::encode_carries' \
    --start-from 'vole_mole::act::spend::add_balance_constraints' \
    --start-from 'vole_mole::ihat::com_state' \
    --start-from 'vole_mole::ihat::derive_state' \
    --start-from 'vole_mole::ihat::commit' \
    --start-from 'vole_mole::ihat::derive' \
    --start-from 'vole_mole::ihat::selector_bits' \
    --start-from 'vole_mole::ihat::selector_bytes' \
    --start-from 'vole_mole::ihat::encode_selector' \
    --start-from 'vole_mole::ihat::constrain_index_lt' \
    --start-from 'vole_mole::ihat::add_selector_constraints' \
    --start-from 'vole_mole::ihat::mux_select' \
    --start-from 'vole_mole::ihat::redeem::add_range_constraints' \
    --start-from 'vole_mole::ihat::redeem::redeem_witness_bytes' \
    --opaque 'vole_mole::uov' \
    --opaque 'vole_mole::voleith::aes' \
    --opaque 'vole_mole::voleith::block' \
    --opaque 'vole_mole::voleith::hash' \
    --opaque 'vole_mole::voleith::crt' \
    --opaque 'vole_mole::voleith::crt_tables' \
    --opaque 'vole_mole::kat' \
    -- --lib
)

mkdir -p "$formal_dir/VoleMoleRust"
aeneas -backend lean -split-files -filter-trait-methods \
  -dest "$formal_dir/VoleMoleRust" \
  -namespace vole_mole \
  "$llbc"

# Keep only the hand-written TypesExternal.lean / FunsExternal.lean once present.
if [[ -f "$formal_dir/VoleMoleRust/TypesExternal.lean" ]]; then
  rm -f "$formal_dir/VoleMoleRust/TypesExternal_Template.lean"
fi
if [[ -f "$formal_dir/VoleMoleRust/FunsExternal.lean" ]]; then
  rm -f "$formal_dir/VoleMoleRust/FunsExternal_Template.lean"
fi

echo "Extraction complete in $formal_dir/VoleMoleRust"
