#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64, after lake build Sinter.Elab.ObservationAuto sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == "Linux x86_64" ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cli=${SINTERC:-.lake/build/bin/sinterc}
lib=${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}
export LEAN_PATH="$lib${LEAN_PATH:+:$LEAN_PATH}" LEAN_NUM_THREADS=2
lean --run tests/real_apps_bench/Imports.lean >"$out/init"
lean -DwarningAsError=true -o "$out/Block.olean" tests/ObservationBlock.lean
for entry in launch quick bySeven high wide; do
  "$cli" compile-olean --lib-list "$out/init" \
    "$lib"/Sinter/Core/Observation{Block,Selector}.olean "$out/Block.olean" \
    --entry "BlockTest.$entry" --no-catalog --jobs 2 --exe --verify \
    -o "$out/$entry" | tee "$out/$entry.log"
  grep -q 'containsPartialDefs=false' "$out/$entry.log"
done
python3 - "$out" <<'PY'
import subprocess, sys
from pathlib import Path
root = Path(sys.argv[1])
for n in (0,1,2,3,12,31,63,64,65,126,127,128,129,1999,2003,5000,31991,100000):
    a,b = (n*71+1999)%2003, 2**80+19
    for i in reversed(range(n)):
        a = (a + (4 if (a+i*2)%3 == 0 else 1) + 2) % 2003
        b = (b + (4 if b%3 == 0 else 1)) % 2003
    for cmd, expected in (("launch",a),("quick",a),("bySeven",a),("high",b),("wide",b)):
        result = int(subprocess.check_output([root/cmd,str(n)],timeout=15))
        if result != expected:
            raise SystemExit(f"{cmd} n={n} got {result}, expected {expected}")
print("PASS block decisions, strict images, wraparound and large seeds")
PY
