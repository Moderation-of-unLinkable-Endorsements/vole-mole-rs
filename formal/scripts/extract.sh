#!/usr/bin/env bash
# Reproducibly extract the vole-mole Rust crate (main, 653e0e88) to Lean 4 using Charon + Aeneas.
#
# Tested with Aeneas release `nightly-2026.12.14-b89ab1e` (which bundles the matching
# `charon` and `charon-driver` binaries) and Rust toolchain `rustc 1.100.1`.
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
    --start-from 'vole_mole::dst::ihat' \
    --start-from 'vole_mole::dst::act' \
    --start-from 'vole_mole::dst::blind_sign' \
    --start-from 'vole_mole::dst::uov' \
    --start-from 'vole_mole::voleith::grinding_ok' \
    --start-from 'vole_mole::voleith::params' \
    --start-from 'vole_mole::voleith::gf128::mul' \
    --start-from 'vole_mole::voleith::gf128::EMBED_BASIS' \
    --start-from 'vole_mole::voleith::gf128::embed8' \
    --start-from 'vole_mole::voleith::qs::poly_mul_into' \
    --start-from 'vole_mole::circuit::add_bit_constraints' \
    --start-from 'vole_mole::circuit::add_output_constraints' \
    --start-from 'vole_mole::circuit::keccak800::init_state' \
    --start-from 'vole_mole::circuit::keccak800::init_state_with_fixed' \
    --start-from 'vole_mole::circuit::keccak800::keccak_p800' \
    --start-from 'vole_mole::circuit::keccak800::Params' \
    --start-from 'vole_mole::circuit::keccak800::small' \
    --start-from 'vole_mole::circuit::keccak800::input_map' \
    --start-from 'vole_mole::circuit::keccak800::qs_input' \
    --start-from 'vole_mole::circuit::keccak800::qs_byte' \
    --start-from 'vole_mole::circuit::keccak800::backward2' \
    --start-from 'vole_mole::circuit::keccak800::backward3' \
    --start-from 'vole_mole::circuit::uov::Combination::from_coeffs' \
    --start-from 'vole_mole::circuit::uov::Combination::coeff' \
    --start-from 'vole_mole::circuit::uov::Combination::combine' \
    --start-from 'vole_mole::circuit::uov::qs_eval_combined_public_map' \
    --start-from 'vole_mole::act::com_state' \
    --start-from 'vole_mole::act::tag_state' \
    --start-from 'vole_mole::act::commit' \
    --start-from 'vole_mole::act::tag' \
    --start-from 'vole_mole::act::issue::issue_request_with_seed' \
    --start-from 'vole_mole::act::issue::issue_response_with_salt' \
    --start-from 'vole_mole::act::PendingCredential::finalize_issue' \
    --start-from 'vole_mole::act::spend::carries' \
    --start-from 'vole_mole::act::spend::add_balances' \
    --start-from 'vole_mole::act::spend::SPEND_WITNESS_BYTES' \
    --start-from 'vole_mole::act::spend::SPEND_RESPONSE_BYTES' \
    --start-from 'vole_mole::act::PendingRefund::issue_refund_with_salt' \
    --start-from 'vole_mole::act::PendingSpend::finalize_spend' \
    --start-from 'vole_mole::ihat::com_state' \
    --start-from 'vole_mole::ihat::tag_state' \
    --start-from 'vole_mole::ihat::derive_state' \
    --start-from 'vole_mole::ihat::commit' \
    --start-from 'vole_mole::ihat::tag' \
    --start-from 'vole_mole::ihat::derive' \
    --start-from 'vole_mole::ihat::selector_bytes' \
    --start-from 'vole_mole::ihat::encode_selector' \
    --start-from 'vole_mole::ihat::add_selector_constraints' \
    --start-from 'vole_mole::ihat::issue::issue_request_with_seed' \
    --start-from 'vole_mole::ihat::issue::issue_response_with_salt' \
    --start-from 'vole_mole::ihat::PendingEndorsement::finalize_issue' \
    --start-from 'vole_mole::ihat::redeem::add_range_constraints' \
    --start-from 'vole_mole::ihat::redeem::redeem_wit_off_eq' \
    --start-from 'vole_mole::ihat::redeem::redeem_witness_bytes' \
    --start-from 'vole_mole::blind_sign::WITNESS_BYTES' \
    --start-from 'vole_mole::blind_sign::PROOF_BYTES' \
    --start-from 'vole_mole::blind_sign::SIGNATURE_BYTES' \
    --start-from 'vole_mole::blind_sign::eval_sig_constraint' \
    --start-from 'vole_mole::blind_sign::SigRelation' \
    --start-from 'vole_mole::blind_sign::commit_to_refresher' \
    --start-from 'vole_mole::blind_sign::hash_to_target' \
    --start-from 'vole_mole::blind_sign::issue::issue_response' \
    --opaque 'vole_mole::uov' \
    --include 'vole_mole::uov::fold_monomials' \
    --include 'vole_mole::uov::N' \
    --include 'vole_mole::uov::M' \
    --include 'vole_mole::uov::V' \
    --include 'vole_mole::uov::O' \
    --include 'vole_mole::uov::P1_BYTES' \
    --include 'vole_mole::uov::P2_BYTES' \
    --include 'vole_mole::uov::P3_BYTES' \
    --include 'vole_mole::uov::EXPANDED_PUBLIC_KEY_BYTES' \
    --include 'vole_mole::uov::PUBLIC_KEY_DIGEST_BYTES' \
    --include 'vole_mole::uov::VERSION' \
    --opaque 'vole_mole::keypair' \
    --opaque 'vole_mole::voleith::aes' \
    --opaque 'vole_mole::voleith::block' \
    --opaque 'vole_mole::voleith::hash' \
    --opaque 'vole_mole::voleith::crt' \
    --opaque 'vole_mole::voleith::crt_tables' \
    --opaque 'vole_mole::kat' \
    --opaque 'subtle' \
    -- --lib
)

mkdir -p "$formal_dir/VoleMoleRust"
aeneas -backend lean -split-files -filter-trait-methods \
  -dest "$formal_dir/VoleMoleRust" \
  -namespace vole_mole \
  "$llbc"

if [[ -f "$formal_dir/VoleMoleRust/TypesExternal.lean" ]]; then
  rm -f "$formal_dir/VoleMoleRust/TypesExternal_Template.lean"
fi
if [[ -f "$formal_dir/VoleMoleRust/FunsExternal.lean" ]]; then
  rm -f "$formal_dir/VoleMoleRust/FunsExternal_Template.lean"
fi

echo "Extraction complete in $formal_dir/VoleMoleRust"
