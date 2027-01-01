#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Build sinterc, Sinter.Core.ObservationDifference and Sinter.Elab.ObservationSession first.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 2
compiler=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_NUM_THREADS=2 LEAN_PATH="$out:$lib${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out"/tests/observations
for unit in tests/observations/{Library,Difference,Derived,Consumer,Reuse} \
    tests/Observation{Discharge,Tabling,Abduction}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
args=(--lib-list "$out/init" "$lib/Sinter/Core/ObservationDifference.olean"
      "$out"/tests/observations/{Difference,Derived,Consumer}.olean
      --entry resumeEntry --no-catalog --jobs 2 --exe --verify)
"$compiler" compile-olean "${args[@]}" -o "$out/fast" >"$out/fast.log"
"$compiler" compile-olean "${args[@]}" --no-csimp -o "$out/public" >"$out/public.log"
grep -q '1 csimps' "$out/fast.log"
grep -q '0 csimps' "$out/public.log"
for log in fast public; do grep -q 'containsPartialDefs=false' "$out/$log.log"; done
if cmp -s "$out/public" "$out/fast"; then
  echo "Expected distinct executables with and without csimp" >&2
  exit 1
elif [[ $? != 1 ]]; then
  echo "Cannot compare compiled executable bytes" >&2
  exit 1
fi
# The largest binomial numerator here fits in signed 64-bit arithmetic.
for n in 0 1 2 3 11 17 101 777 4096 10000; do
  expected=$((16 + (n+7)*(n+6)*(n+5)/6))
  for version in fast public; do
    actual=$(timeout --foreground 12 "$out/$version" "$n")
    if [[ $actual != "$expected" ]]; then
      echo "$version($n) returned $actual, expected $expected" >&2
      exit 1
    fi
  done
done
echo 'PASS conditional export, caller discharge and strict native differential'
lean --run tests/ObservationSessionGate.lean inspect
