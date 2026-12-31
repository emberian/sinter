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
mkdir -p "$out"/{Sinter/Elab,tests/observations}
for unit in Sinter/Elab/Observation tests/observations/{Producer,Client,Alternatives}; do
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
print('PASS observation laws, frame, footprint selection and native clients')
PY
