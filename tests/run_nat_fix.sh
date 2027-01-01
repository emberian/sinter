#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Run via lake env after building sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out/Sinter/Core" "$out/tests"
for unit in Sinter/Core/NatFix tests/NatFix tests/NatFixLaw; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
for name in digits callback cap rebuild direct; do
  mod=NatFix
  entry=NatFixTest.$name
  if [[ $name == direct ]]; then mod=NatFixLaw; entry=NatFixLaw.direct; fi
  "$cli" compile-olean --lib-list "$out/init" "$out/Sinter/Core/NatFix.olean" \
    "$out/tests/$mod.olean" --entry "$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$name" | tee "$out/$name.log"
  grep -q 'containsPartialDefs=false' "$out/$name.log"
done
python3 - "$out" <<'PY'
import pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1])
for n in (0, 1, 9, 10, 99, 100, 123, 900, 1000, 9000, 12345, 2**40+1):
    d = len(str(n))
    callback = d + len(str(n//10)) + (2*(n%7+1) if n%2 else 0)
    for name, expected in [('digits', d), ('direct', d), ('callback', callback),
                           ('cap', n+d-1), ('rebuild', n)]:
        got = subprocess.check_output([root/name, str(n)], timeout=10)
        if got != f'{expected}\n'.encode():
            raise SystemExit(f'{name} at {n} returned {got!r}, expected {expected}')
print('PASS strict Nat fix, direct Acc recursion, partial calls, wide captures and lists')
PY
