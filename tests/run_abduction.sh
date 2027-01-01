#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, after building sinterc. Stage each module in its own process.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 2
compiler=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_NUM_THREADS=2 LEAN_PATH="$out:${LEAN_PATH:-$PWD/.lake/build/lib/lean}"
mkdir -p "$out"/{Sinter/Core,Sinter/Elab,tests/observations}
for unit in Sinter/Elab/Observation{Synthesis,Library,Discharge,Abduction,Session} \
    Sinter/Core/ObservationDifference tests/observations/{Library,Difference,Derived,Consumer,Reuse} \
    tests/Observation{Discharge,Tabling,Abduction}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
args=(--lib-list "$out/init" "$out/Sinter/Core/ObservationDifference.olean"
      "$out"/tests/observations/{Difference,Derived,Consumer}.olean
      --entry resumeEntry --no-catalog --jobs 2 --exe --verify)
"$compiler" compile-olean "${args[@]}" -o "$out/fast" >"$out/fast.log"
"$compiler" compile-olean "${args[@]}" --no-csimp -o "$out/public" >"$out/public.log"
grep -q '1 csimps' "$out/fast.log"
grep -q '0 csimps' "$out/public.log"
for log in fast public; do grep -q 'containsPartialDefs=false' "$out/$log.log"; done
python3 - "$out" <<'PY'
import math, subprocess, sys
from pathlib import Path
root = Path(sys.argv[1])
assert (root/'public').read_bytes() != (root/'fast').read_bytes()
for n in (0,1,2,3,11,17,101,777,4096,10000):
    for version in ('fast','public'):
        v = int(subprocess.check_output([root/version,str(n)],timeout=12))
        assert v == 16 + math.comb(n+7,3), (version,n,v)
print('PASS conditional export, caller discharge and strict native differential')
PY
python3 tests/run_observation_session.py
