#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 after lake build Sinter.Elab.ObservationAuto sinterc.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || exit 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
mod=tests.observations.SpineClients
lean -DwarningAsError=true -o "$out/tests/observations/SpineClients.olean" tests/observations/SpineClients.lean
driver=(python3 tools/sinter_optimize.py "$mod" --entry nested)
"${driver[@]}" -o "$out/auto" --require-change --report "$out/auto.json"
"${driver[@]}" -o "$out/control" --attempts 0 --report "$out/control.json"
"${driver[@]}" --plan-only --report "$out/query.json" --require-change --sinterc "$out/unused"
if "${driver[@]}" -o "$out/auto" --attempts 0 --require-change; then
  echo "expected an empty budget to refuse the mandatory rewrite" >&2
  exit 1
fi
python3 - "$out" <<'PY'
import json, pathlib, subprocess, sys
d = pathlib.Path(sys.argv[1])
report = json.loads((d/"auto.json").read_text())
plan = report["plan"]
query = json.loads((d/"query.json").read_text())
assert query["compiledEntry"] is None and query["plan"]["cuts"] == plan["cuts"]
assert plan["entry"] == "nested" and plan["link"] and plan["cuts"]
assert report["compiledEntry"] == plan["selected"] != plan["entry"]
assert any(t["candidate"] and t["score"] is not None for t in plan["trials"])
control = json.loads((d/"control.json").read_text())
assert control["compiledEntry"] == "nested" and control["plan"]["truncated"]
assert not control["plan"]["cuts"]
assert (d/"auto").read_bytes() != (d/"control").read_bytes()
for n in (0, 1, 17, 1204, 19561):
    want = n//5*10+(n%5)*(n%5-1)//2
    for k in ("control","auto"):
        assert int(subprocess.check_output([d/k,str(n)],timeout=15)) == want
print("PASS automatic discovery, relink, native selection, miss and preserved output on refusal")
PY
