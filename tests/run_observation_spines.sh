#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, via lake env after building Sinter.Elab.ObservationAuto and sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == 'Linux x86_64' ]] || exit 2
cli=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
src=tests/observations/SpineClients
plans=tests/observations/SpineAuto
lean -DwarningAsError=true -o "$out/$src.olean" -c "$out/source.c" "$src.lean"
leanc -O3 -DNDEBUG "$out/source.c" -o "$out/stock"
lean -DwarningAsError=true -o "$out/ObservationSpine.olean" Sinter/Core/ObservationSpine.lean
lean -DwarningAsError=true -o "$out/$plans.olean" "$plans.lean"
lean --run tests/real_apps_bench/Imports.lean > "$out/init"
for entry in {tally,first,nested,codes}{,Fast}; do
  "$cli" compile-olean --lib-list "$out/init" "$out/ObservationSpine.olean" \
    "$out/$src.olean" "$out/$plans.olean" --entry "$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
python3 - "$out" <<'PY'
import pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1])
for n in (0, 1, 2, 3, 4, 9, 10, 12, 23, 32, 64, 113, 176, 177, 178, 179, 1001, 2749, 17455, 500000):
    cases = dict(codes=n, first=177 if n>177 else 5,
                 nested=(n//5)*10+(n%5)*(n%5-1)//2, tally=(n+2)//3)
    for name, want in cases.items():
        for cmd in ([root/'stock',name], [root/name], [root/(name+'Fast')]):
            got = subprocess.check_output([*cmd,str(n)],timeout=20)
            if got != f'{want}\n'.encode():
                raise SystemExit(f'{cmd} at {n} produced {got!r}, expected {want}')
print('PASS list spine discovery, strict images and stock Lean on four clients')
PY
