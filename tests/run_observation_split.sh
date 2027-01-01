#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run under lake env after building Sinter.Elab.ObservationDriver and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
lean -DwarningAsError=true -o "$out/tests/observations/Queries.olean" -c "$out/Queries.c" tests/observations/Queries.lean
leanc -O3 -DNDEBUG "$out/Queries.c" -o "$out/stock"
driver=(lean --run tools/SinterOptimize.lean tests.observations.Queries --entry Queries.queryLoop --brief)
"${driver[@]}" --require-change -o "$out/default" >"$out/default.json"
"${driver[@]}" --skip _bank --prefer _streamRuns --require-change -o "$out/direct"
"${driver[@]}" --tune 16 --tune 260 --tune 4096 --tune-split --report "$out/profile.json" -o "$out/measured"
lean --run tests/ObservationSplitGate.lean "$out"
