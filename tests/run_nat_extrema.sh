#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 via lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
lean -DwarningAsError=true -o "$out/NatExtrema.olean" tests/NatExtrema.lean
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
for entry in chain wide custom; do
  "$cli" compile-olean --lib-list "$out/init" "$out/NatExtrema.olean" \
    --entry "NatExtrema.$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess, sys
root = Path(sys.argv[1])
for n in (0,1,2,10,11,12,64,127,256):
    expected = {"chain": n-1 if n else 10000000,
                "wide": max(n,11)+100*min(n,11)+1010000*n,
                "custom": n+9+100*(3*n+5)}
    for name, want in expected.items():
        got = subprocess.check_output([root/name,str(n)],timeout=5)
        if got != f"{want}\n".encode():
            raise SystemExit(f"{name} at {n} returned {got!r}, expected {want}")
print("PASS recursive Nat extrema, boxed values, and local instances")
PY
