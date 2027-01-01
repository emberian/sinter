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
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out"/{Sinter/Core,Sinter/Elab,tests/observations}
for unit in Sinter/Core/Observation{Finite,Recurrence,Branch,Array,Affine,Selector} Sinter/Elab/Observation{,Synthesis,Library,Discharge,Abduction,Affine,Recurrence,Selector,Factor,Abstract,Finite} \
    tests/Observation{Finite,Recurrence,Branch,Array,Affine,Selector,Choices,Factor,Abstract} tests/observations/{Producer,Client,Alternatives}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
LEAN_PATH="$PWD/.lake/build/lib/lean" lean -DwarningAsError=true tests/ProofBudget.lean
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
python3 - "$out" <<'PY'
from pathlib import Path
from subprocess import check_output
import sys
root = Path(sys.argv[1])
def run(entry, n):
    return int(check_output([root / entry, str(n)], timeout=20))
for n in (0, 1, 2, 13, 113, 278, 1024, 2039, 10000):
    expected = sum((256 + i % 17) * (i % 11 + i % 13 + 19 + 7) for i in range(n))
    assert run('benchmark', n) == run('control', n) == expected
    assert run('firstEntry', n) == n + 13
    assert run('countEntry', n) == n
assert (root/'finite').read_bytes() != (root/'original').read_bytes()
for n in (*range(70), 999999999, 1000000000, 1000000001):
    expected = int(n not in (2,3,4,6,10,1000000000)) + 2 * int(n == 1)
    assert run('finite', n) == run('original', n) == expected
for entry in ('recurrenceEntry', 'pairedEntry', 'guardedEntry', 'branchEntry', 'arrayEntry', 'affineEntry'):
    assert (root/entry).read_bytes() != (root/(entry+'.orig')).read_bytes()
for n in (0, 1, 2, 3, 5, 12, 100, 1000):
    expected = 11 + n*(n-1)*(n-2)//6
    assert run('recurrenceEntry', n) == run('recurrenceEntry.orig', n) == expected
    k = n//2
    m = max(0, n-k-1)
    assert run('branchEntry', n) == run('branchEntry.orig', n) == (k*(k-1)+m*(m-1))//2
    assert run('arrayEntry', n) == run('arrayEntry.orig', n) == 9+max(0,n-1)**2
    assert run('affineEntry', n) == run('affineEntry.orig', n) == (n%11)*(n+10)+19
assert run('guardedEntry', 500000) == run('guardedEntry.orig', 500000) == 12
x = 7
for _ in range(500001):
    x = (3*x+1)%17
assert run('guardedEntry', 500001) == x
for n in range(13):
    a, b = 0, 1
    for i in range(1, n+1):
        a, b = 10*a+i, 3*b+i
    assert run('pairedEntry', n) == run('pairedEntry.orig', n) == a+b
for n in (0, 1, 2, 3, 4, 1023, 2**40+2):
    assert run('chooseIndex', n) == run('chooseCases', n) == n%4*13+19
print('PASS observation laws, frame, footprint selection, recurrences and native clients')
PY
