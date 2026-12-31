#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run from a Lean environment with the observation modules built.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/tests/observations"
for unit in tests/observations/{Producer,Client} tests/{Observation,ObservationFold,StreamObservation} tests/observations/Bins; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
echo 'PASS observable continuations, source footprints, recursive folds, ANF fusion and ordered bins'
