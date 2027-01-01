#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 after building sinterc, under lake env.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cli=${SINTERC:-.lake/build/bin/sinterc}
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/tests"
for m in ByteFold WideCallback; do
  lean -DwarningAsError=true -o "$out/tests/$m.olean" -c "$out/$m.c" "tests/$m.lean"
done
leanc -O3 -DNDEBUG "$out"/{ByteFold,WideCallback}.c -o "$out/stock"
lean --run tests/real_apps_bench/Imports.lean > "$out/core"
for jobs in 1 2; do
  "$cli" compile-olean --lib-list "$out/core" "$out"/tests/{ByteFold,WideCallback}.olean \
    --entry main --allow-partial --no-catalog --jobs "$jobs" --exe --verify -o "$out/program$jobs"
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
def expected(n):
    k = (1 << 63) + 1 + n
    v = t = k
    total = n
    for i in reversed(range(n)):
        byte = (i*257 + n + 2) % 256
        v = ((v ^ k)*31 + byte) % (1 << 64)
        t = ((t ^ k)*31 + byte + n%2) % (1 << 64)
        total += byte
    return [v%1000000007, t%1000000007, n, 2*n, total, total, n,
            (n+2)%256 if n else 0, n+(n+2)%256, total, total]
for n in (0,1,2,3,4,5,7,9,10,11,13,63,64,125,126,127,128,129,254,255,256,257,1023,1024,2047):
    want = expected(n)
    for p in ('stock', 'program1', 'program2'):
        got = list(map(int, subprocess.check_output([root/p,str(n)],timeout=10).split()))
        if got != want:
            raise SystemExit(f"{p} callback mismatch at {n}, expected {want}, got {got}")
print("PASS boxed and raw callback dispatch across 25 process inputs")
PY
