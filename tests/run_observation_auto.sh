#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 after lake build Sinter.Elab.ObservationDriver sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
mod=tests.observations.SpineClients
lean -DwarningAsError=true -o "$out/tests/observations/SpineClients.olean" tests/observations/SpineClients.lean
driver=(lean --run tools/SinterOptimize.lean "$mod" --entry nested)
"${driver[@]}" -o "$out/auto" --require-change --report "$out/auto.json"
"${driver[@]}" -o "$out/control" --attempts 0 --report "$out/control.json"
"${driver[@]}" --plan-only --report "$out/query.json" --require-change --sinterc "$out/unused"
cp "$out/auto" "$out/kept"
if "${driver[@]}" -o "$out/auto" --attempts 0 --require-change; then
  echo "expected an empty budget to refuse the mandatory rewrite" >&2
  exit 1
fi
cmp "$out/kept" "$out/auto"
lean --run tests/ObservationNativeGate.lean auto "$out"

# Both plans import exactly the same rules. Only the ability to retry
# the previously visited caller changes.
for unit in Difference WakeClient; do
  lean -DwarningAsError=true -o "$out/tests/observations/$unit.olean" "tests/observations/$unit.lean"
done
wake=(lean --run tools/SinterOptimize.lean tests.observations.WakeClient --entry seeded
      --laws tests.observations.Difference)
"${wake[@]}" --wakeups 0 --report "$out/once.json" -o "$out/once"
"${wake[@]}" --require-change --report "$out/retry.json" -o "$out/retry"
lean --run tests/ObservationNativeGate.lean wake "$out"
