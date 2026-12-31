#!/usr/bin/env bash
# -- SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run from the package root after building sinterc.
set -euo pipefail
out=$(mktemp -d .lake/io-XXXXXXXX)
echo "Process artifacts in $out"
cli=.lake/build/bin/sinterc
input=/dev/null
compile() {
  src=$1
  shift
  bin="$out/${src##*/}"
  LEAN_NUM_THREADS=2 lean -o "$bin.olean" "$src.lean"
  "$cli" compile-olean "$@" "$bin.olean" --entry main --exe -o "$bin"
  test -x "$bin"
  readelf -lW "$bin" > "$bin.phdr"
  grep -q 'GNU_STACK.* RW ' "$bin.phdr"
  if grep -Eq 'INTERP|DYNAMIC|RWE' "$bin.phdr"; then exit 1; fi
  LC_ALL=C ldd "$bin" > "$bin.ldd" 2>&1 || true
  grep -Eq '^[[:space:]]*not a dynamic executable$' "$bin.ldd"
  readelf -dW "$bin" > "$bin.dynamic"
  if grep -q NEEDED "$bin.dynamic"; then exit 1; fi
}
compare() {
  local expected=$1 a=0 b=0 copy=false
  shift
  LEAN_NUM_THREADS=2 lean --run "$src.lean" "$@" < "$input" > "$bin.ref" 2> "$bin.ref.err" || a=$?
  if [[ $a != "$expected" ]]; then cat "$bin.ref.err"; return 1; fi
  if [[ $src == */Files && $expected == 17 ]]; then
    cmp "$1" "$2"
    printf 'stale content must be truncated\n' > "$2"
  fi
  if [[ ( $src == */Handles || $src == */Binary ) && $expected == 0 ]]; then
    copy=true
    cp "$2" "$bin.expected"
    head -c 32768 /dev/zero > "$2"
  elif [[ $src == */Paths ]]; then
    test -d "$2"
    test ! -e "$3"
    mv "$1" "$bin.tree"
  fi
  ( if [[ $src == */HandleLifetime ]]; then ulimit -n 32; fi
    exec timeout 30 "$bin" "$@"
  ) < "$input" > "$bin.stdout" 2> "$bin.stderr" || b=$?
  echo "${src##*/} argc=$# Lean=$a ELF=$b stdout=$(wc -c < "$bin.stdout") stderr=$(wc -c < "$bin.stderr")"
  test "$a" = "$b"
  cmp "$bin.ref" "$bin.stdout"
  cmp "$bin.ref.err" "$bin.stderr"
  if [[ $src == */Files && $expected == 17 ]]; then cmp "$1" "$2"; fi
  if $copy; then cmp "$bin.expected" "$2"; fi
  if [[ $src == */Paths ]]; then diff -r "$bin.tree" "$1"; fi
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
printf '\000λ🌲\n' >> "$out/large"
compare 17 "$out/large" "$out/copied"
# Exercise text growth without a size hint, including embedded NUL.
status=0
cat "$out/large" | timeout 30 "$bin" /dev/stdin "$out/text-pipe" > "$bin.pipe" 2> "$bin.pipe.err" || status=$?
test "$status" = 17
cmp "$bin.ref" "$bin.pipe"
cmp "$bin.ref.err" "$bin.pipe.err"
cmp "$out/large" "$out/text-pipe"
compare 23 "$out/missing" "$out/copied"
compare 23 "$out/empty" "$out"
printf '\300\200' > "$out/malformed"
compare 23 "$out/malformed" "$out/copied"
compare 3
lean --run tests/real_apps_bench/Imports.lean > "$out/init-paths"
mapfile -t init < "$out/init-paths"
compile tests/standalone/IntCases "${init[@]}" --allow-partial --verify
for x in 0 1 -1 1073741823 -1073741824 1073741824 -2305843009213693953 -2305843009213693952 2305843009213693951 2305843009213693952 -123456789012345678901234567890; do
  compare 0 "$x"
done
compile tests/standalone/RecursiveState "${init[@]}" --allow-partial --verify
compare 0
compare 0 123456789012345678901234567890
compile tests/standalone/Conversion "${init[@]}" --allow-partial --verify
compare 0
compare 0 ""
compile tests/standalone/Display "${init[@]}" --allow-partial --verify
compare 0
compare 0 '🌲'
compare 0 ''
compare 0 -1
compare 0 18446744073709551617
compare 0 -123456789012345678901234567890
compile tests/standalone/Environment "${init[@]}" --verify
unset MISSING
FOOBAR=longer FOO=bar compare 0 FOO MISSING FOO FOOB FOOBAR '' 'FOO='
FOO= compare 0 FOO MISSING
FOO='λ=🌲' compare 0 FOO
compile tests/standalone/RealPath "${init[@]}" --verify
mkdir -p "$out/dir/sub"
ln -s dir/sub "$out/relative"
ln -s "$PWD/$out/relative" "$out/absolute"
ln -s ../relative "$out/dir/nested"
ln -s loop "$out/loop"
ln -s missing "$out/dangling"
compare 0 . / /../.. "$out//dir/./sub/.." "$out/absolute/.." "$out/dir/nested/../.."
compare 0 '' "$out/missing" "$out/missing/.." "$out/loop" "$out/dangling" "$out/empty/."
for i in {40..1}; do ln -s "hop$((i+1))" "$out/hop$i"; done
mkdir "$out/hop41"
ln -s hop1 "$out/hop0"
compare 0 "$out/hop1" "$out/hop0"
compile tests/standalone/FloatFma "${init[@]}" --verify
# (1+2^-23)*1.5 is exactly halfway. A subnormal addend breaks the tie
# but disappears in a binary64 sum. Also exercise cancellation and zero.
compare 0 1065353217,1069547520,2147483649 1065353219,1069547520,1 \
  1065353217,1065353215,3212836864 2147483648,1065353216,2147483648 \
  1,1056964608,1 2139095039,1073741824,4286578687 2143289635,1065353216,1
# Verify the scalar FMA3 encodings in the executable itself. The ELF
# writer needs no section headers, so inspect the load image directly.
python3 - "$bin" <<'PYCODE'
import sys
from pathlib import Path
image = Path(sys.argv[1]).read_bytes()
for op, encoding in [("vfmadd213ss", "c4 42 11 a9 e6"), ("vfmadd213sd", "c4 42 91 a9 e6")]:
    if bytes.fromhex(encoding) not in image:
        raise SystemExit(f"missing {op}")
PYCODE
# Exercise the native computed-field override and the C inline literal
# hash against compiled Lean, including an interior zero limb.
hashBin="$out/ComputedHash"
lean -o "$hashBin.olean" -c "$hashBin.c" tests/standalone/ComputedHash.lean
leanc -O3 -DNDEBUG -o "$hashBin.ref" "$hashBin.c"
"$cli" compile-olean "${init[@]}" "$hashBin.olean" --allow-partial --no-csimp --verify --exe -o "$hashBin"
values=(0 123 9223372036854775808 18446744073709551615 18446744073709551616
        18446744073709551619 340282366920938463463374607431768211457)
"$hashBin.ref" "${values[@]}" > "$hashBin.expected"
timeout 30 "$hashBin" "${values[@]}" > "$hashBin.actual"
cmp "$hashBin.expected" "$hashBin.actual"
compile tests/standalone/PackedStrings "${init[@]}"
compare 0 '' '🌲λ🌲λ水🌲λ' 'aaabaaaab' 'a,β,,c,' ',,,' '🌲'
compare 0 '  λ🌲 ' $'\t水\n\r' '    ' 'λ🌲水' 'a🌲β' '🌲λ'
compare 0 0 -1 18446744073709551617 -123456789012345678901234567890
compile tests/standalone/IntExact "${init[@]}"
compare 0 0 1 -1 137 -137 1267650600228229401496703205376 -1267650600228229401496703205376
compile tests/standalone/Cells
compare 0
compare 0 '' 'a b' '❄' d e f
compile tests/standalone/Flow
compare 6
compare 6 hello world
compare 9 a b stop c
compile tests/standalone/Transfers
compare 25
compile tests/standalone/Binary
printf '\000\377\300\200binary\000\n' > "$out/octets"
head -c 12289 /dev/zero | tr '\000' '\376' >> "$out/octets"
compare 0 "$out/octets" "$out/copy.bin"
cmp "$out/octets" "$out/copy.bin"
# A pipe has no useful size hint. Exercise buffer growth and short reads.
cat "$out/octets" | timeout 30 "$bin" /dev/stdin "$out/pipe.bin" > "$bin.pipe" 2> "$bin.pipe.err"
cmp "$bin.ref" "$bin.pipe"
cmp "$bin.ref.err" "$bin.pipe.err"
cmp "$out/octets" "$out/pipe.bin"
compare 0 "$out/utf8 path" "$out/copy.bin"
compare 0 "$out/empty" "$out/copy.bin"
compare 7 "$out/missing" "$out/copy.bin"
compare 7 "$out/octets" "$out"
compile tests/standalone/Handles
{
  head -c 4095 /dev/zero | tr '\000' x
  printf '🌲\n\000\377abc'
  head -c 8193 /dev/zero | tr '\000' y
  printf 'second\nlast without newline'
} > "$out/mixed"
compare 0 "$out/mixed" "$out/handled"
compare 0 "$out/empty" "$out/handled"
compare 8 "$out/missing" "$out/handled"
compile tests/standalone/Streams
printf 'input λ\n\000\377Xmore text\n\377\000' > "$out/stdin"
input="$out/stdin"
compare 0
printf 'bad\377\200A\300\200\n123\355\240\200\000\342Z\nrest' > "$out/stdin"
compare 0
input=/dev/null
compare 0
compile tests/standalone/HandleLifetime
compare 0 "$out/octets"
compile tests/standalone/HandleEof
printf 'abrest\n' > "$out/lookahead"
timeout 30 "$bin" "$out/lookahead" > "$bin.stdout" 2> "$bin.stderr"
test ! -s "$bin.stderr"
printf 'false\nfalse\nabfalse\nrest\ntrue\n' | cmp - "$bin.stdout"
compile tests/standalone/Paths
truncate -s 4294967303 "$out/sparse"
ln -s sparse "$out/link"
mkfifo "$out/fifo"
tree="$out/new/a//b/δ"
compare 0 "$out/new" "$tree" "$tree/file" "$out/link" "$out/fifo"
compile tests/standalone/Entries
mkdir "$out/listing"
compare 0 "$out/listing"
for i in {1..520}; do : > "$out/listing/file $i"; done
mkdir "$out/listing/🌲"
ln -s missing "$out/listing/.hidden"
: > "$out/listing/"$'bad\377\200'
compare 0 "$out/listing"
test "$(head -n 1 "$bin.stdout")" = 523
compare 9 "$out/missing"
compare 9 "$out/octets"
echo 'PASS process ABI, refs, streams, clock, text, binary, handles, directories, metadata and unmodified binarytrees.st'
