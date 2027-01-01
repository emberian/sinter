#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run via lake env with Sinter.Perceus.Structured built.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
lean -DwarningAsError=true tests/Backedge.lean
lean -DwarningAsError=true -o "$out/AddMod.olean" tests/AddMod.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for entry in small full; do
  "$cli" compile-olean --lib-list "$out/init" "$out/AddMod.olean" \
    --entry "AddModTest.$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done

python3 - "$out" <<'PY'
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
def limb(n):
    return [n, 2**62-1, 2**62+n, 2**100+n][n % 4]

for n in [*range(48), 73, 196, 10007, 2**40+5]:
    x, y = limb(n), limb(n // 4)
    small = ((x+y+x) % 23 + (x+y) % 32 + (x+x) % 1000003 + (x+y) % (2**62-1)) % 1000003
    full = x+y + (x+y) % (2**62+1) + ((x+y) % (n // 3) if n >= 3 else x+y)
    for name, expected in [('small', small), ('full', full)]:
        v = int(subprocess.check_output([root / name, str(n)], timeout=10))
        if v != expected:
            raise SystemExit(f'{name} at {n} produced {v}, expected {expected}')
print('PASS loop handoffs and small, boxed, zero, dynamic and aliased addMod inputs')
PY
