#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, after lake build Sinter.Elab.ObservationAuto sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == "Linux x86_64" ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cli=${SINTERC:-.lake/build/bin/sinterc}
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$lib${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=2
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
lean -DwarningAsError=true -o "$out/Block.olean" tests/ObservationBlock.lean
for entry in launch quick bySeven high wide; do
  "$cli" compile-olean --lib-list "$out/init" \
    "$lib"/Sinter/Core/Observation{Block,Selector}.olean "$out/Block.olean" \
    --entry "BlockTest.$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
lean -DwarningAsError=true --run tests/ObservationKernelsGate.lean blocks "$out"
