#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Build sinterc and Sinter.Elab.ObservationDriver first.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
lean -DwarningAsError=true -o "$out/tests/observations/Dispatch.olean" -c "$out/Dispatch.c" tests/observations/Dispatch.lean
leanc -O3 -DNDEBUG "$out/Dispatch.c" -o "$out/stock"
driver=(lean --run tools/SinterOptimize.lean tests.observations.Dispatch --entry Dispatch.run)
"${driver[@]}" --brief --tune 180000 --report "$out/record.json" -o "$out/best" > "$out/brief.json"
"${driver[@]}" --prefer _recurrence --skip block --require-change --report "$out/forced.json" -o "$out/forced"
# A forced miss must not publish anything over an existing executable.
cp "$out/best" "$out/kept"
if "${driver[@]}" --attempts 0 --tune 17 --require-change -o "$out/best"; then exit 1; fi
cmp "$out/kept" "$out/best"
lean --run tests/ObservationNativeGate.lean steer "$out"
