#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run via lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
lean -DwarningAsError=true -o "$out/Test.olean" tests/WrappedSwap.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for name in unique owner buffer high vector; do
  "$cli" compile-olean --lib-list "$out/init" "$out/Test.olean" \
    --entry "WrappedSwap.$name" --allow-partial --no-catalog --jobs 2 --target x86_64 \
    --exe --verify -o "$out/$name"
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
def digest(a):
    h = 17
    for x in a:
        h = (h * 131 + x) % 1000003
    return h
for n in (*range(75), 2**32 - 1, 2**40 + 4):
    a = [(n+i) % 2**32 for i in range(4)]
    b = a.copy()
    i, j = n % 6, n // 7 % 5
    if i < 4 and j < 4:
        b[i], b[j] = b[j], b[i]
    c = [a[3], a[1], a[2], a[0]]
    for name, expected in [('unique', digest(b)), ('high', digest(a)),
        ('owner', digest(b) + 13*digest(a) + n%3),
        ('buffer', digest(b) + 13*digest(a)),
        ('vector', digest(c) + 13*digest(a))]:
        got = subprocess.check_output([root/name, str(n)], timeout=10)
        if got != f'{expected}\n'.encode():
            raise SystemExit(f'{name} at {n} got {got!r}, expected {expected}')
print('PASS swapped wrapper, live parent, shared buffer, large index and Vector')
PY
