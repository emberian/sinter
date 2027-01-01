#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, via lake env after building Sinter.Elab.ObservationAuto and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$out:$lib${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
src=tests/observations/SpineClients
plans=tests/observations/SpineAuto
lean -DwarningAsError=true -o "$out/$src.olean" -c "$out/source.c" "$src.lean"
leanc -O3 -DNDEBUG "$out/source.c" -o "$out/stock"
lean -DwarningAsError=true -o "$out/ObservationSpine.olean" Sinter/Core/ObservationSpine.lean
lean -DwarningAsError=true -o "$out/$plans.olean" "$plans.lean"
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
for entry in {tally,first,nested,codes}{,Fast}; do
  "$cli" compile-olean --lib-list "$out/init" "$out/ObservationSpine.olean" \
    "$out/$src.olean" "$out/$plans.olean" --entry "$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
lean -DwarningAsError=true --run tests/ObservationKernelsGate.lean spines "$out"
