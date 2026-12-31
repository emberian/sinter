#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
ulimit -s 262144
cli=.lake/build/bin/sinterc
out=$(mktemp -d .lake/parallel-codegen-XXXXXXXX)
echo "Artifacts in $out"
lean -o "$out/tree.olean" tests/real_lean_prog.lean
lean -o "$out/io.olean" tests/standalone/Publish.lean
lib=$(lean --print-prefix)/lib/lean
find "$lib/Init" "$lib/Std" -name '*.olean' | LC_ALL=C sort >"$out/libs"
# Strict Nat.rec expansion used to overflow the stack in BitSet.foldWord
# before the self-hosted compiler could emit even a one-function module.
cat >"$out/Scan.lean" <<'LEAN'
import Sinter.Refine.BitSet
def scanBits (n : Nat) : Nat := n.log2 * 1000 + n.trailingZeros
def checkWords (n : Nat) : Nat :=
  let b : Sinter.Refine.BitSet 1 := ⟨#[n.toUInt64],rfl⟩
  b.foldSetBits (fun s i => s + i.toNat + 1) 0
LEAN
lake env lean -o "$out/Scan.olean" "$out/Scan.lean"
"$cli" compile-olean --lib-list "$out/libs" "$out/Scan.olean" --entry scanBits \
  --exe --verify --jobs 16 -o "$out/scan"
mapfile -t bufs < <(python3 tests/compiler_cone.py Sinter.Refine.BitSet)
"$cli" compile-olean --lib-list "$out/libs" "${bufs[@]}" "$out/Scan.olean" --entry checkWords \
  --allow-partial --exe --verify --jobs 16 -o "$out/bits"
python3 - "$out/scan" "$out/bits" <<'PYSCAN'
import subprocess, sys
for n in [0, 1, 2, 3, 2**31, 2**62-1, 2**63, 2**64-1, 2**100, 3*2**161]:
    expected = 0 if n == 0 else (n.bit_length()-1)*1000 + (n & -n).bit_length()-1
    assert int(subprocess.check_output([sys.argv[1],str(n)],timeout=5)) == expected
    expected = sum(i+1 for i in range(64) if n >> i & 1)
    assert int(subprocess.check_output([sys.argv[2],str(n)],timeout=5)) == expected
PYSCAN
args=(compile-olean "$lib/Init/Prelude.olean" "$out/tree.olean" --entry real_tree_bench --allow-partial)
for jobs in 1 16; do
  # The explicit request takes precedence over a conflicting default.
  export LEAN_NUM_THREADS=2
  dir="$out/$jobs"
  mkdir -p "$dir"
  for mode in spliced fresh; do
    opts=()
    if [[ $mode == fresh ]]; then opts+=(--fresh-runtime); fi
    "$cli" "${args[@]}" --jobs "$jobs" --target all --out-dir "$dir" --name "$mode" "${opts[@]}"
  done
  "$cli" "${args[@]}" --jobs "$jobs" --exe --verify --target x86_64 -o "$dir/tree"
  [[ $("$dir/tree" 8) == 4608 ]]
  "$cli" compile-olean --lib-list "$out/libs" "$out/io.olean" --entry main --jobs "$jobs" \
    --allow-partial --fuel 4096 --exe --verify --target x86_64 -o "$dir/io"
  # Compare the uncached sequential walk with a newly indexed parallel walk.
  for isa in x86_64 arm64; do
    opts=(--no-catalog)
    if [[ $jobs == 16 ]]; then opts=(--catalog "$dir/$isa.bin"); fi
    "$cli" compile-olean --lib-list "$out/libs" "$out/io.olean" --entry main --jobs "$jobs" \
      --no-csimp --allow-partial --fuel 4096 --exe --verify --target "$isa" "${opts[@]}" -o "$dir/io-$isa"
    if [[ $jobs == 16 ]]; then test -s "$dir/$isa.bin"; fi
  done
done
for file in lib{spliced,fresh}.{so,dylib} tree io io-x86_64 io-arm64; do
  cmp "$out/1/$file" "$out/16/$file"
  sha256sum "$out/"{1,16}"/$file"
done
LEAN_NUM_THREADS=16 "$cli" "${args[@]}" --exe --verify -o "$out/auto" --profile 2>"$out/profile"
grep -Fx 'PROFILE backend.jobs 16' "$out/profile"
cmp "$out/auto" "$out/1/tree"
for bad in '0' '-1' abc ''; do
  if "$cli" "${args[@]}" --jobs "$bad" --out-dir "$out" 2>"$out/error"; then exit 1; fi
  grep -q -- '--jobs requires a positive integer' "$out/error"
done
echo 'Parallel codegen verified'
