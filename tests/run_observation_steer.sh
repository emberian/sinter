#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64. Build sinterc and Sinter.Elab.ObservationDriver first.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
lean -DwarningAsError=true -o "$out/tests/observations/Dispatch.olean" -c "$out/Dispatch.c" tests/observations/Dispatch.lean
leanc -O3 -DNDEBUG "$out/Dispatch.c" -o "$out/stock"
driver=(lean --run tools/SinterOptimize.lean tests.observations.Dispatch --entry Dispatch.run)
"${driver[@]}" --brief --tune 180000 --report "$out/record.json" -o "$out/best" > "$out/brief.json"
"${driver[@]}" --prefer _recurrence --skip block --require-change --report "$out/forced.json" -o "$out/forced"
# A forced miss must not publish anything over an existing executable.
if "${driver[@]}" --attempts 0 --tune 17 --require-change -o "$out/best"; then exit 1; fi
python3 - "$out" <<'PY'
from pathlib import Path
import json, subprocess, sys
d = Path(sys.argv[1])
r = json.loads((d/"record.json").read_text())
assert r["plan"]["loop"] and r["plan"]["beforeLoop"]
assert r["search"]["explore"] and r["tuning"]["inputs"] == [180000]
options = r["alternatives"]
assert {a["strategy"] for a in options} == {"factor","_recurrence","_guard","_flat"}
assert all(a["link"] == a["entry"] + "_link" for a in options)
results = r["tuning"]["results"]
assert len(results) == 2 + len(options)
assert {row["entry"] for row in results} == {
    r["plan"]["entry"], r["plan"]["selected"], *(a["entry"] for a in options)}
assert all(len(row["cpuMs"]) == 6 and row["textBytes"] > 0 for row in results)
assert sum(row["sameTextAs"] is None for row in results) >= 4, results
distinct = [row for row in results if row["sameTextAs"] is None]
assert min(distinct, key=lambda row: row["medianMs"])["entry"] == r["compiledEntry"]
brief = json.loads((d/"brief.json").read_text())
assert brief["compiled"] == r["compiledEntry"] and len(brief["images"]) == len(results)
assert len((d/"brief.json").read_bytes()) < 1500
p = json.loads((d/"forced.json").read_text())["plan"]
assert p["loop"] is None and p["link"]
assert any(t["strategy"] == "_recurrence" and t["candidate"] == p["cuts"][0][1][0]
           for t in p["trials"])
for n in [0,1,2,3,5,17,31,64,101,4097,180000,180031]:
    vals = [subprocess.check_output([d/f,str(n)],timeout=15) for f in ("stock","best","forced")]
    assert vals[0] == vals[1] == vals[2], (n,vals)
print("PASS native choice, checked alternatives across a loop rewrite, preference, refusal and stock comparison")
PY
