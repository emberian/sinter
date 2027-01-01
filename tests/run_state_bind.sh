#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run through lake env on Linux x86-64 after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/tests"
lean -DwarningAsError=true -o "$out/tests/StateBind.olean" tests/StateBind.lean
lean -DwarningAsError=true tests/StateBindCheck.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for method in check reject wrapped; do
  for mode in ordinary strict; do
    flags=()
    if [[ "$mode" == ordinary ]]; then flags+=(--allow-partial); fi
    bin="$out/$method-$mode"
    "$cli" compile-olean --lib-list "$out/init" "$out/tests/StateBind.olean" \
      --no-catalog --entry "StateBindTest.$method" --jobs 2 --verify --exe \
      "${flags[@]}" -o "$bin" | tee "$bin.log"
    grep -q 'containsPartialDefs=false' "$bin.log"
    for n in 0 1 2 3 5 113 3333 65532 73658; do
      case "$method" in
        check) expected=$((20*n+341)) ;;
        wrapped) expected=$(((5*n+6)%65536)) ;;
        reject) expected=2 ;;
      esac
      actual=$(timeout 12s "$bin" "$n")
      if [[ "$actual" != "$expected" ]]; then
        echo "$method $mode at $n got $actual, expected $expected" >&2
        exit 1
      fi
    done
  done
done
echo 'PASS strict and ordinary state chains, nonstandard dictionary and UInt16 wraparound'
