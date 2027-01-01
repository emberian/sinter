#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 via lake env after building sinterc and Sinter.Core.NatRange.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lean -DwarningAsError=true tests/NatRange.lean
lean -DwarningAsError=true -o "$out/driver.olean" tests/NatRangeDriver.lean
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for f in app huge seed; do
  "$cli" compile-olean --lib-list "$out/init" "$out/driver.olean" --entry "NatRangeDriver.$f" \
    --no-catalog --jobs 2 --exe --verify -o "$out/$f" | tee "$out/$f.log"
  grep -q 'containsPartialDefs=false' "$out/$f.log"
done
python3 - "$out" <<'PY'
import pathlib, subprocess, sys
out = pathlib.Path(sys.argv[1])
def scan(n, s):
    for i in range(n-1, -1, -1):
        s = (s + (13 if (s+i)%5 == 1 else 19) + 7) % 97
    return s
for f in ('app', 'huge', 'seed'):
    sizes = [0, 1, 2, 3, 4, 10, 11, 17, 95, 96, 97, 98, 1024, 50000]
    if f == 'seed':
        sizes += [2**30, 2**31, 2**40]
    for i in sizes:
        actual = int(subprocess.check_output([out/f, str(i)], timeout=15))
        want = scan(i, 17) if f == 'app' else scan(i, 2**80+13) if f == 'huge' else scan(9, i)
        if actual != want:
            raise SystemExit(f'{f} with {i} gave {actual}, expected {want}')
print('PASS countdown transitions, large counts, seed crossing and multi-limb fallback')
PY
