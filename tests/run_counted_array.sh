#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run via lake env after building Sinter.Elab.CountedArray,
# Sinter.Foundry.NativeReport and Sinter.Cert.CheckNative.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lean -DwarningAsError=true --run tests/CountedArray.lean "$out/maps.so"
objdump -d "$out/maps.so" >"$out/maps.asm"
for op in pxor paddq psubq por pand; do
  grep -qw "$op" "$out/maps.asm"
done
cc -Wall -Wextra -Werror -O2 tests/counted_array.c -ldl -o "$out/probe"
"$out/probe" "$out/maps.so"
