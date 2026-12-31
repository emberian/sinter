#!/usr/bin/env bash
# Linux x86-64, run from the workspace root after building libsinter_meta_jit.
set -euo pipefail
p=$(lean --print-prefix)
plugin=$PWD/.lake/build/lib/libsinter_meta_jit.so
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cd tests/meta_jit/shared
"$p/bin/lean" -c "$out/main.c" Main.lean
cc -O2 -DNDEBUG -I"$p/include" -Wl,--export-dynamic -Wl,-rpath,"$p/lib/lean" \
  -o "$out/check" "$out/main.c" driver.c "$plugin" "$p/lib/lean/libleanshared.so"
"$out/check"
