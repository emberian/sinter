#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# After lake build sinterc Sinter.Elab.ObservationIterator, pass the
# directory containing the unmodified Work.olean for wide/up_sigma.
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
p=$(cd "${1:?expected the staged up_sigma directory}" && pwd)
cd "$(dirname "$0")/.."
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$out:$p:$lib${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true -o "$out/IteratorSigma.olean" tests/observations/IteratorSigma.lean
lean -DwarningAsError=true -o "$out/ObservationIterator.olean" tests/ObservationIterator.lean
lean --run tests/real_apps_bench/Imports.lean Std >"$out/init"
for unit in Spine Iterator; do
  lean -DwarningAsError=true -o "$out/Core$unit.olean" "Sinter/Core/Observation$unit.lean"
done
for name in bench IteratorSigma.{standardBench,accelerated} IterTest.{projected,filtered,ranged,generated};do
  flags=()
  case "$name" in
    bench|IteratorSigma.standardBench) flags+=(--allow-partial) ;;
  esac
  "$cli" compile-olean --lib-list "$out/init" "$out"/Core{Spine,Iterator}.olean "$p/Work.olean" \
    "$out"/{IteratorSigma,ObservationIterator}.olean --entry "$name" --no-catalog --jobs 2 --exe --verify \
    "${flags[@]}" -o "$out/$name" | tee "$out/$name.log"
  if (( ${#flags[@]} == 0 )); then grep -q 'containsPartialDefs=false' "$out/$name.log"; fi
done
lean -DwarningAsError=true --run tests/ObservationKernelsGate.lean iterators "$out"
