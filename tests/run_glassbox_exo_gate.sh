#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -sm) == 'Linux x86_64' ]] || { echo 'Requires x86-64 Linux' >&2; exit 1; }

out=build/glassbox-exo
mkdir -p "$out"
lake build sinterc Sinter.Elab.Contracts Sinter.Foundry.ExoNative
cli=.lake/build/bin/sinterc
nm "$cli" >"$out/symbols"
if grep -q initialize_Lean_ "$out/symbols" || grep -RF '@[csimp]' Sinter/Foundry; then
  echo "Unexpected compiler dependency or substitution" >&2
  exit 1
fi
lean_job() { lake env lean -j2 -DwarningAsError=true "$@"; }
prelude="$(lake env lean --print-libdir)/Init/Prelude.olean"
lean_job -o "$out/fixture.olean" tests/GlassBoxFixture.lean
inputs=("$prelude" "$out/fixture.olean")
cat >"$out/Auto.lean" <<'LEAN'
import Sinter.Elab.Contracts
@[zero_alloc] def «quoted"name» (x : Bool) := x
LEAN
lean_job -o "$out/auto.olean" "$out/Auto.lean"
"$cli" inspect "$prelude" "$out/auto.olean" --json >"$out/auto.json"
"$cli" inspect "${inputs[@]}" --entry Probe.sum --no-runtime --json >"$out/bare.json"
entries=(--entry Probe.cold --entry Probe.identity --entry Probe.mirror --entry Probe.make
         --entry Probe.apply --entry Probe.sum --entry Probe.pressure)
for jobs in 1 16; do
  "$cli" inspect "${inputs[@]}" "${entries[@]}" --json --jobs "$jobs" --enforce-zero-alloc Probe.identity \
    --enforce-fip Probe.mirror,Probe.identity --enforce-no-pap Probe.cold \
    --out-dir "$out/inspect" >"$out/inspect-$jobs.json"
done
cmp "$out/inspect-1.json" "$out/inspect-16.json"
test ! -e "$out/inspect/libsinter_out.so"
"$cli" compile-olean "${inputs[@]}" "${entries[@]}" --name checked --target all --profile \
  --out-dir "$out" --enforce-fip Probe.identity,Probe.mirror >"$out/compile.log" 2>&1

python3 - "$out" <<'PY'
import json, sys
from pathlib import Path
out = Path(sys.argv[1])
auto = json.loads((out / "auto.json").read_text())
assert any(f['name'] == 'quoted"name' and f["grade"] == "zero_alloc" for f in auto["functions"])
bare = json.loads((out / "bare.json").read_text())
assert bare["functions"][0]["loops"][0]["origin"] == "join"
doc = json.loads((out / "inspect-1.json").read_text())
assert doc["schema"] == "sinter.inspect.v1"
rows = {f["name"]: f for f in doc["functions"]}
for f in rows.values():
    assert len(f["creditVec"]["deficits"]) == len(f["creditVec"]["surpluses"]) == 9
    for arch in ("x86_64","arm64"):
        assert f[arch]["bytes"] > 0 and f[arch]["spillCount"] >= 0
assert rows["Probe.identity"]["grade"] == "zero_alloc"
assert rows["Probe.mirror"]["grade"] == "fip"
assert rows["Probe.mirror"]["allocations"][0]["kind"] == "reuseCtor"
f = rows["Probe.cold"]
assert f["grade"] == "allocating"
assert f["creditVec"]["deficits"] == [0,1,0,0,0,0,0,0,0]
assert len(f["allocations"]) == 1
s = f["allocations"][0]
assert s["arms"] == ["tag 1"] and s["class"] == 1 and s["bytes"] == 32
assert s["declaration"] == f["name"] and "unbox" in s["suggestion"]
for name, kind in [("make","mkPap"), ("apply","applyN")]:
    site = rows["Probe."+name]["closures"][0]
    assert site["kind"] == kind and "specialize" in site["suggestion"]
loop = rows["Probe.sum"]["loops"][0]
assert loop["backEdges"] == 1 and loop["registerPressurePeak"] > 0
assert loop["arm64"]["bytes"] > 0 and loop["x86_64"]["bytes"] > 0
assert isinstance(rows["Probe.apply"]["closures"][0]["operand"], int)
assert rows["Probe.pressure"]["registerPressurePeak"] >= 16
assert rows["Probe.pressure"]["x86_64"]["spillCount"] > 0
joins = {j["join"]: j for j in rows["Probe.sum"]["joinPoints"]}
assert loop["origin"] == "join" and loop["join"] in joins
assert loop["sites"] == joins[loop["join"]]["sites"]
assert len(loop["creditVec"]["deficits"]) == 9 and loop["sites"]
log = (out / "compile.log").read_text()
for label, key in [("x86-64","x86_64Bytes"), ("arm64","arm64Bytes")]:
    assert f"{label} code {doc[key]} B" in log, log
print("JSON, credits, source arms, closures, natural loops and native sizes passed")
PY

reject() {
  local needle=$1
  shift
  if "$cli" compile-olean "${inputs[@]}" --out-dir "$out/rejected" "$@" >"$out/reject.log" 2>&1; then
    echo "Unexpected success for $*" >&2
    exit 1
  fi
  grep -F "$needle" "$out/reject.log" || { cat "$out/reject.log" >&2; exit 1; }
}
reject 'zero_alloc contract failed: Function Probe.rejected' --entry Probe.rejected
grep -Fq '+1 class-1 32B on arm tag 1' "$out/reject.log"
reject 'fip contract failed: Function Probe.excessive' --entry Probe.excessive
reject 'no_pap contract failed: Function Probe.indirect' --entry Probe.indirect
reject 'class-1 32B on arm tag 1' --entry Probe.cold --enforce-fip Probe.cold
reject 'class-1 32B on arm tag 1' --entry Probe.cold --enforce-zero-alloc Probe.cold
reject 'mkPap' --entry Probe.make --enforce-no-pap Probe.make
reject 'no compiled declaration Missing' --entry Probe.identity --enforce-fip Missing
test ! -e "$out/rejected/libsinter_out.so"

lean_job --run tests/GlassBoxExo.lean "$out"
python3 tests/glassbox_exo_native.py "$out"
