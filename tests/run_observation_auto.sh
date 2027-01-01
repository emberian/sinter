#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Linux x86-64 after lake build Sinter.Elab.ObservationDriver sinterc.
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
driver=(lean --run tools/SinterOptimize.lean "$mod" --entry nested)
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

# Both plans import exactly the same rules. Only the ability to retry
# the previously visited caller changes.
for unit in Difference WakeClient; do
  lean -DwarningAsError=true -o "$out/tests/observations/$unit.olean" "tests/observations/$unit.lean"
done
wake=(lean --run tools/SinterOptimize.lean tests.observations.WakeClient --entry seeded
      --laws tests.observations.Difference)
"${wake[@]}" --wakeups 0 --report "$out/once.json" -o "$out/once"
"${wake[@]}" --require-change --report "$out/retry.json" -o "$out/retry"
python3 - "$out" <<'PY'
import json, math, pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1])
before, after = [json.loads((root/(k+'.json')).read_text()) for k in ('once','retry')]
assert before['compiledEntry'] == 'seeded' and not before['plan']['cuts']
assert after['compiledEntry'] == 'sinterOptimized'
assert any(t['needs'] and t['source']=='twoPushes' for t in before['plan']['trials'])
assert any(t['suppliedBy']=='twoPushes' and t['candidate'] for t in after['plan']['trials'])
for n in (0,1,2,19,113,10000,100000):
    for k in ('once','retry'):
        actual = subprocess.check_output([root/k,str(n)], timeout=12)
        assert actual == f'{16+math.comb(n+7,3)}\n'.encode(), (k,n,actual)
for k in ('once','retry'):
    subprocess.run(['objcopy','-O','binary','-j','.text',root/k,root/(k+'.text')],check=True)
assert (root/'once.text').read_bytes() != (root/'retry.text').read_bytes()
print('PASS discharged conditional law in caller and changed native code')
PY
