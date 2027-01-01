#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run after lake build sinterc on Linux x86-64.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
compiler=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_NUM_THREADS=2
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$out:$lib${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out"/{Sinter/Core,Sinter/Elab,tests/observations}
for unit in Sinter/Core/Observation{Finite,Recurrence,Branch,Array,Affine,Selector} Sinter/Elab/Observation{,Synthesis,Library,Discharge,Abduction,Affine,Recurrence,Selector,Factor,Abstract,Finite} \
    tests/Observation{Finite,Recurrence,Branch,Array,Affine,Selector,Choices,Factor,Abstract} tests/observations/{Producer,Client,Alternatives}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
LEAN_PATH="$lib" lean -DwarningAsError=true tests/ProofBudget.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/init"

args=(--lib-list "$out/init" "$out"/tests/observations/{Producer,Client}.olean
      --no-catalog --jobs 2 --exe --verify)
for entry in benchmark firstEntry countEntry; do
  "$compiler" compile-olean "${args[@]}" --entry "$entry" -o "$out/$entry" >"$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
grep -q '1 csimps' "$out/benchmark.log"
"$compiler" compile-olean "${args[@]}" --no-csimp --entry benchmark -o "$out/control"
finite=(--lib-list "$out/init" "$out"/Sinter/Core/ObservationFinite.olean
        "$out"/tests/ObservationFinite.olean --entry finiteEntry --no-catalog --jobs 2 --exe --verify)
"$compiler" compile-olean "${finite[@]}" -o "$out/finite" >"$out/finite.log"
"$compiler" compile-olean "${finite[@]}" --no-csimp -o "$out/original" >"$out/original.log"
grep -q '2 csimps' "$out/finite.log"
grep -q '0 csimps' "$out/original.log"
for entry in recurrenceEntry pairedEntry guardedEntry branchEntry arrayEntry affineEntry; do
  case "$entry" in
    branchEntry) unit=Branch ;;
    arrayEntry) unit=Array ;;
    affineEntry) unit=Affine ;;
    *) unit=Recurrence ;;
  esac
  loop=(--lib-list "$out/init" "$out"/Sinter/Core/Observation{Recurrence,Branch,Array,Affine}.olean
        "$out/tests/Observation$unit.olean" --entry "$entry" --no-catalog --jobs 2 --exe --verify)
  "$compiler" compile-olean "${loop[@]}" -o "$out/$entry" >"$out/$entry.log"
  "$compiler" compile-olean "${loop[@]}" --no-csimp -o "$out/$entry.orig" >"$out/$entry.orig.log"
  grep -q '1 csimps' "$out/$entry.log"
  grep -q '0 csimps' "$out/$entry.orig.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
for entry in chooseIndex chooseCases; do
  "$compiler" compile-olean --lib-list "$out/init" \
    "$out"/Sinter/Core/Observation{Affine,Selector,Recurrence}.olean \
    "$out"/tests/ObservationChoices.olean --entry "$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" >"$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
lean -DwarningAsError=true --run tests/ObservationKernelsGate.lean observations "$out"
