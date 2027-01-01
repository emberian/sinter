#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Build sinterc, Sinter.Core.ObservationDifference and Sinter.Elab.ObservationSession first.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ "$(uname -sm)" == "Linux x86_64" ]] || exit 2
compiler=${SINTERC:-.lake/build/bin/sinterc}
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_NUM_THREADS=2 LEAN_PATH="$out:$lib${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out"/tests/observations
for unit in tests/observations/{Library,Difference,Derived,Consumer,Reuse} \
    tests/Observation{Discharge,Tabling,Abduction}; do
  lean -DwarningAsError=true -o "$out/$unit.olean" "$unit.lean"
done
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
args=(--lib-list "$out/init" "$lib/Sinter/Core/ObservationDifference.olean"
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
