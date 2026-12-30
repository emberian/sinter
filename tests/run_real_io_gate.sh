#!/usr/bin/env bash
# -- SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run from the package root after building sinterc.
set -euo pipefail
out=$(mktemp -d .lake/io-XXXXXXXX)
echo "Process artifacts in $out"
cli=.lake/build/bin/sinterc
compile() {
  src=$1
  bin="$out/${src##*/}"
  LEAN_NUM_THREADS=2 lean -o "$bin.olean" "$src.lean"
  "$cli" compile-olean "$bin.olean" --entry main --exe -o "$bin"
  test -x "$bin"
  readelf -lW "$bin" > "$bin.phdr"
  grep -q 'GNU_STACK.* RW ' "$bin.phdr"
  if grep -Eq 'INTERP|DYNAMIC|RWE' "$bin.phdr"; then exit 1; fi
}
compare() {
  local expected=$1 a=0 b=0
  shift
  LEAN_NUM_THREADS=2 lean --run "$src.lean" "$@" > "$bin.ref" 2> "$bin.ref.err" || a=$?
  if [[ $src == */Files && $expected == 17 ]]; then
    cmp "$1" "$2"
    printf 'stale content must be truncated\n' > "$2"
  fi
  timeout 30 "$bin" "$@" > "$bin.stdout" 2> "$bin.stderr" || b=$?
  echo "${src##*/} argc=$# Lean=$a ELF=$b stdout=$(wc -c < "$bin.stdout") stderr=$(wc -c < "$bin.stderr")"
  test "$a" = "$expected"
  test "$a" = "$b"
  cmp "$bin.ref" "$bin.stdout"
  cmp "$bin.ref.err" "$bin.stderr"
  if [[ $src == */Files && $expected == 17 ]]; then cmp "$1" "$2"; fi
}
compile tests/lean4_compile_bench/binarytrees.st
compare 0 14
cmp "$bin.stdout" "$src.lean.out.expected"
compare 0 7
compare 1
compare 1 invalid count
compile tests/standalone/Files
printf 'two lines\nλ🌲\n' > "$out/utf8 path"
compare 17 "$out/utf8 path" "$out/copied"
: > "$out/empty"
compare 17 "$out/empty" "$out/copied"
head -c 8201 /dev/zero | tr '\000' 'q' > "$out/large"
compare 17 "$out/large" "$out/copied"
compare 23 "$out/missing" "$out/copied"
compare 23 "$out/empty" "$out"
printf '\300\200' > "$out/malformed"
compare 23 "$out/malformed" "$out/copied"
compare 3
compile tests/standalone/Cells
compare 0
compare 0 '' 'a b' '❄' d e f
compile tests/standalone/Flow
compare 6
compare 6 hello world
compare 9 a b stop c
compile tests/standalone/Transfers
compare 25
echo 'PASS process ABI, refs, streams, clock, files and unmodified binarytrees.st'
