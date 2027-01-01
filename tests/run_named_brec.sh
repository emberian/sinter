#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. After building sinterc, run under lake env.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/Sinter/Elab" "$out/tests"
for unit in Sinter/Elab/ObservationRelink tests/NamedBrec; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for mode in strict ordinary; do
  opts=()
  if [[ $mode == ordinary ]]; then opts+=(--allow-partial); fi
  for name in fast history; do
    path="$out/$mode-$name"
    "$cli" compile-olean --lib-list "$out/init" "$out/tests/NamedBrec.olean" \
      --entry "NamedBrec.$name" --no-catalog --jobs 2 --exe --verify "${opts[@]}" \
      -o "$path" | tee "$path.log"
    grep -q 'containsPartialDefs=false' "$path.log"
  done
done
python3 - "$out" <<'PY'
from pathlib import Path
import resource, subprocess, sys
root = Path(sys.argv[1])
def run(name, n, expected):
    got = subprocess.check_output([root/name, str(n)], timeout=20)
    if got != f'{expected}\n'.encode():
        raise SystemExit(f'{name} at {n} returned {got!r}, expected {expected}')
for n in [0,1,2,3,4,13,113,1000]:
    a,b = 2,7
    for _ in range(n):
        a,b = b,(a+3*b)%1000003
    for mode in ('strict','ordinary'):
        run(mode+'-history',n,a)
for n in [0,1,2,31,1000,1000000]:
    h = 17
    for i in range(n-1,-1,-1):
        h = (37*h+i)%1000003
    for mode in ('strict','ordinary'):
        run(mode+'-fast',n,h)
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    if n == 1000:
        small = rss
    if n == 1000000 and rss > small+8192:
        raise SystemExit(f'immediate predecessor retained history ({small} → {rss} KiB)')
print(f'PASS relinked Nat recursion, older history and bounded resident memory ({small} → {rss} KiB)')
PY
