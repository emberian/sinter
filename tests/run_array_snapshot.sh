#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == "Linux x86_64" ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
lean -DwarningAsError=true -o "$out/Snap.olean" tests/ArraySnapshot.lean
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
"$cli" compile-olean --lib-list "$out/init" "$out/Snap.olean" --entry ArraySnapshot.run \
  --allow-partial --no-catalog --jobs 2 --exe --verify -o "$out/snap"
python3 - "$out/snap" <<'PY'
import subprocess as sp, sys
for n in [*range(123),2**31-1,2**40+5]:
    a = 3+n%17
    b = 1+n%9
    w = a*101 + (a+1)*17 + a*7 + (b if (n+1)%2==0 else a) + n
    c = n+a+11*(a+1)+n
    expected = w+c+73+3*a
    got = int(sp.check_output([sys.argv[1], str(n)], timeout=5))
    if got != expected:
        raise SystemExit(f"wrong snapshot for {n}: expected {expected}, got {got}")
print("PASS shared array length, live alias and independent result branches")
PY
