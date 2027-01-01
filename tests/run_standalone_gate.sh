#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run in a Linux x86-64 build tree after building sinterc.
set -euo pipefail
TEST_BENCH=
cli=${SINTERC:-.lake/build/bin/sinterc}
root=tests/lean4_compile_bench
out=$(mktemp -d .lake/standalone-XXXXXXXX)
echo "Standalone artifacts in $out"

emit() {
  local unit=$1 entry=$2
  shift 2
  "$cli" compile-olean "$out/$unit.olean" --entry "$entry" --exe -o "$out/$entry" "$@"
  test -x "$out/$entry"
  file "$out/$entry" | grep -E 'ELF 64-bit.*executable.*x86-64.*statically linked'
  readelf -lW "$out/$entry" > "$out/$entry.headers"
  if grep -Eq 'INTERP|DYNAMIC|RWE' "$out/$entry.headers"; then exit 1; fi
}

# The existing benchmark suite explicitly opts into operational bodies.
# Keep the same source, TEST_ARGS and oracle, replacing IO only in Lean.
set_stack_size_to_maximum() { ulimit -s unlimited; }
for name in rbmap const_fold nat_lit deriv; do
  adapter=$name
  if [[ $name = deriv ]]; then adapter=deriv_exe; fi
  { cat "$root/$name.lean"; echo; cat "$root/entries/$adapter.lean"; } > "$out/$name.lean"
  LEAN_NUM_THREADS=2 lean -o "$out/$name.olean" "$out/$name.lean"
  emit "$name" bench --allow-partial
  mv "$out/bench" "$out/$name.bin"
  mv "$out/bench.headers" "$out/$name.headers"
  # shellcheck disable=SC1090
  source "$root/$name.lean.init.sh"
  "$out/$name.bin" "${TEST_ARGS[@]}" > "$out/$name.stdout"
  cmp "$root/$name.lean.out.expected" "$out/$name.stdout"
  echo "PASS $name"
done

LEAN_NUM_THREADS=2 lean -o "$out/Native.olean" tests/standalone/Native.lean
for entry in zero digits identity octets refs floatOps signBit saturated unsigned unordered floatPayload; do
  emit Native "$entry"
done

expect() {
  local answer=$1 program=$2
  shift 2
  "$out/$program" "$@" > "$out/actual"
  printf '%s\n' "$answer" | cmp - "$out/actual"
}
refuse() {
  local rc=0
  "$@" > "$out/refusal" 2>&1 || rc=$?
  test "$rc" -eq 2
}
# Two files with distinct local pointer spaces. One root requires
# the csimp target and proof, the other an opt-in operational override.
mkdir -p "$out/tests/standalone"
support="$out/tests/standalone/Support.olean"
LEAN_NUM_THREADS=2 lean -o "$support" tests/standalone/Support.lean
LEAN_PATH="$out" LEAN_NUM_THREADS=2 lean -o "$out/Roots.olean" tests/standalone/Roots.lean
cross=(compile-olean "$out/Roots.olean" "$support" --exe -o "$out/cross")
"$cli" "${cross[@]}" --entry throughProof | grep '1 csimps (4 demanded)'
expect 41 cross 40
"$cli" "${cross[@]}" --entry throughOverride | grep 'containsPartialDefs=false'
expect 41 cross 40
"$cli" "${cross[@]}" --entry throughOverride --allow-partial | grep 'containsPartialDefs=true'
expect 42 cross 40
echo 'PASS cross-file csimp proof and implemented_by isolation'

expect 42 zero
expect 12345 digits 1 2 3 4 5
expect 0 identity 000
expect 9223372036854775807 identity 9223372036854775807
expect 9223372036854775808 identity 9223372036854775808
expect 999999999999999999999 identity 999999999999999999999
for arg in '' -1 +1 1x; do
  refuse "$out/identity" "$arg"
done
refuse "$out/identity"
refuse "$out/identity" 2 3
for entry in wrongArg wrongResult; do
  refuse "$cli" compile-olean "$out/Native.olean" --entry "$entry" --exe -o "$out/rejected"
  test ! -e "$out/rejected"
done
refuse "$cli" compile-olean "$out/Native.olean" --entry zero --exe
refuse "$cli" compile-olean "$out/Native.olean" --entry zero --exe -o "$out/rejected" --no-runtime
for n in 0 1 4096 8201; do
  "$out/octets" "$n" > "$out/bytes"
  head -c "$n" /dev/zero | tr '\000' A | cmp - "$out/bytes"
done
expect 42 refs 17
expect 8 refs 0
expect 13 floatOps 20
expect 103 floatOps 1
"$cli" compile-olean "$out/Native.olean" --entry floatOps --target all --out-dir "$out/both"
[[ -s $out/both/libsinter_out.so && -s $out/both/libsinter_out.dylib ]]
for mode in --no-runtime --plugin; do
  if "$cli" compile-olean "$out/Native.olean" --entry floatOps "$mode" \
      --out-dir "$out/invalid" > "$out/narrow" 2>&1; then exit 1; fi
  if [[ $mode == --plugin ]]; then
    grep unsupportedABI "$out/narrow"
  else
    grep runtimeRequired "$out/narrow"
  fi
done
expect 1 signBit 3
expect 1 signBit 0
expect 4294967295 saturated "$((0x7ff0000000000000))"
expect 0 saturated "$((0x7ff8000000000001))"
expect "$((0x43e00000))" unsigned 0
expect 14 unordered "$((0x7ff8000000000001))"
expect 11 unordered 0
expect 0 floatPayload 37
init=$(lean --print-prefix)/lib/lean/Init
for entry in wideLists wideCapture; do
  "$cli" compile-olean "$init/Prelude.olean" "$init/Core.olean" "$init/Data/List/Basic.olean" \
    "$out/Native.olean" --entry "$entry" --allow-partial --exe -o "$out/$entry"
  expect 3 "$entry" 0
  # wideCapture adds k twice per step in its first fold. Only its
  # second accumulator loses the top bit after an odd number of steps.
  if [[ $entry == wideCapture ]]; then
    expect 2 "$entry" 3
  else
    expect 1 "$entry" 3
  fi
  expect 3 "$entry" 4
done
"$cli" compile-olean "$init/Prelude.olean" "$init/Core.olean" "$init/Data/List/Basic.olean" \
  "$out/Native.olean" --entry appendFold --allow-partial --exe -o "$out/appendFold"
expect 0 appendFold 0
expect 8390656 appendFold 4096
"$cli" compile-olean "$init/Prelude.olean" "$init/Core.olean" "$init/Data/List/Basic.olean" \
  "$out/Native.olean" --entry wideSigned --allow-partial --exe -o "$out/wideSigned"
expect 101 wideSigned 0
expect 107 wideSigned 4
echo 'PASS entry ABI, decimal parsing, buffer, local references and Float'

# Exercise all three application arities and the final short leaf.
{
  echo '/- SPDX-License-Identifier: AGPL-3.0-only -/'
  for i in {0..64}; do echo "def f$i (a b c : Nat) := a + b + c + $i"; done
  echo 'def pick (i : Nat) : Nat → Nat → Nat → Nat :='
  for i in {0..63}; do echo "  if i = $i then f$i else"; done
  echo '  f64'
  echo 'def dispatch (i : Nat) : Nat :='
  echo '  let f := pick i'
  echo '  let g := f 2'
  echo '  let h := f 2 3'
  echo '  f 2 3 4 + g 3 4 + h 4'
} > "$out/Dispatch.lean"
LEAN_NUM_THREADS=2 lean -o "$out/Dispatch.olean" "$out/Dispatch.lean"
emit Dispatch dispatch
for i in {0..64}; do expect "$((3*(9+i)))" dispatch "$i"; done
echo 'PASS chunked closure dispatch'

# Optionally compare a separate eager build, including both containers.
if [[ -n ${SINTER_EAGER:-} ]]; then
  { cat "$root/qsort.lean"; echo; cat "$root/entries/qsort.lean"; } > "$out/qsort.lean"
  LEAN_NUM_THREADS=2 lean -o "$out/qsort.olean" "$out/qsort.lean"
  prelude=$(LEAN_NUM_THREADS=2 lean --print-prefix)/lib/lean/Init/Prelude.olean
  args=(compile-olean "$prelude" "$out/qsort.olean" --entry bench=bench --allow-partial --profile --target all)
  "$SINTER_EAGER" "${args[@]}" --out-dir "$out/eager"
  "$cli" "${args[@]}" --out-dir "$out/lazy"
  for ext in so dylib metadata; do
    cmp "$out/eager/libsinter_out.$ext" "$out/lazy/libsinter_out.$ext"
  done
  echo 'PASS eager and lazy qsort byte identity'
fi
