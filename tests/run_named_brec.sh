#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 with GNU time. After building sinterc, run under lake env.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/Sinter/Elab" "$out/tests"
for unit in Sinter/Elab/ObservationRelink tests/NamedBrec; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for mode in strict ordinary; do
  opts=()
  if [[ $mode == ordinary ]]; then opts+=(--allow-partial); fi
  for name in fast history; do
    path="$out/$mode-$name"
    "$cli" compile-olean --lib-list "$out/init" "$out/tests/NamedBrec.olean" \
      --entry "NamedBrec.$name" --no-catalog --jobs 2 --exe --verify "${opts[@]}" \
      -o "$path" | tee "$path.log"
    grep -q 'containsPartialDefs=false' "$path.log"
  done
done
lean --run tests/ObservationNativeGate.lean named "$out"
