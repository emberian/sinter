#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run via lake env after building Sinter.Elab.ObservationSession.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -r "$out"' EXIT
export LEAN_NUM_THREADS=2
export LEAN_PATH="$out:${SINTER_LIB_DIR:-$PWD/.lake/build/lib/lean}${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$out/tests/observations"
for unit in Difference WakeClient; do
  lean -DwarningAsError=true -o "$out/tests/observations/$unit.olean" "tests/observations/$unit.lean"
done
cat >"$out/PlanFixture.lean" <<'LEAN'
def priced (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def keep (x : Nat) := x
LEAN
lean -R "$out" -o "$out/PlanFixture.olean" "$out/PlanFixture.lean"

python3 - "$out" <<'PY'
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time

root = Path(sys.argv[1])
modules = ["PlanFixture", "tests.observations.WakeClient", "tests.observations.Difference"]
cmd = [sys.executable, "tools/observation_session.py", *modules]
start = time.monotonic_ns()
with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
    assert json.loads(p.stdout.readline()) == {"ready": True, "version": 1}
    launch = (time.monotonic_ns() - start) / 1e6

    def ask(op="plan", **fields):
        p.stdin.write(json.dumps(dict(id=77, op=op, **fields)).encode() + b"\n")
        p.stdin.flush()
        row = json.loads(p.stdout.readline())
        assert row["id"] == 77, row
        return row

    def plan(name="priced", **opts):
        r = ask(name=name, **opts)
        assert r["ok"] and r["cache"] == "bypass", r
        q = r["result"]
        assert q["entry"] == name and q["attempts"] <= opts.get("attempts", 12), q
        return q

    caps = ask(op="capabilities")["result"]
    assert "plan" in caps["operations"]
    assert caps["defaultPlanAttempts"] == 12 and caps["maxPlanAttempts"] == 96
    before = ask(op="inspect", name="priced")
    assert before["cache"] == "miss"
    assert plan("keep")["status"] == "no_match"
    zero = plan(attempts=0)
    assert zero["truncated"] and zero["status"] == "truncated" and zero["cuts"] == 0
    initial = plan(detail=True, explore=True)
    assert initial["status"] == "selected" and initial["selected"] == "sinterOptimized", initial
    assert initial["link"] == "sinterOptimized_link"
    winner = initial["winners"][0]
    alt = initial["alternatives"][0]
    assert initial["counts"]["failed"] and initial["failed"][0]["reason"]
    assert winner["score"] <= alt["score"] and winner["strategy"] != alt["strategy"]
    preferred = plan(explore=True, prefer=alt["strategy"])
    assert preferred["winners"][0] == alt
    excluded = plan(explore=True, prefer=alt["strategy"], skip=[alt["strategy"]])
    assert excluded["winners"][0] == winner
    assert all(t["strategy"] != alt["strategy"] for t in excluded["alternatives"])
    assert plan(explore=True, prefer="_absent")["winners"][0] == winner

    blocked = plan("seeded", skip=["_wake"])
    assert blocked["status"] == "refused" and blocked["selected"] == "seeded", blocked
    assert "_wake" not in [t["strategy"] for t in blocked["winners"]]
    assert any(m["source"] == "twoPushes" and "Fits" in m["premise"] for m in blocked["missing"])
    live = plan("seeded")
    assert any(t["strategy"] == "_wake" and t["suppliedBy"] == "twoPushes"
               for t in live["winners"]), live
    assert len(json.dumps(live)) < 2048
    # No fresh entry, theorem or trial declaration escapes any request.
    for name in ("sinterOptimized", "sinterOptimized_link", "sinterOptimized.cut0"):
        assert ask(op="inspect", name=name)["error"]["code"] == "unknown"
    again = ask(op="inspect", name="priced")
    assert again["cache"] == "hit" and again["result"] == before["result"]
    assert ask(op="inspect", name="priced", cache=False)["result"] == before["result"]

    for bad, code in [
        ({"attempts": 97}, "attempts"), ({"attempts": -1}, "attempts"),
        ({"skip": ["x"] * 9}, "skip"), ({"skip": "x"}, "skip"),
        ({"prefer": "x\n#eval 0"}, "prefer"), ({"prefer": ""}, "prefer"),
        ({"explore": 1}, "explore"), ({"detail": "all"}, "detail"),
        ({"source": "#eval 0"}, "request"), ({"budget": 128}, "request"),
    ]:
        assert ask(name="priced", **bad)["error"]["code"] == code
    assert ask(name="not.an.entry")["error"]["code"] == "unknown"
    assert ask(op="batch", items=[{"op": "plan", "name": "priced"}])[
        "result"]["items"][0]["error"]["code"] == "request"

    times = []
    for _ in range(10):
        t = time.monotonic_ns()
        check = plan(explore=True)
        times.append((time.monotonic_ns() - t) / 1e6)
        assert check["winners"] == initial["winners"]
        assert check["alternatives"] == initial["alternatives"][:2]
    p.stdin.close()
    assert p.wait(timeout=30) == 0

# Independently replay the non-default choice with a new Lean process.
report = root / "plan.json"
subprocess.run([sys.executable, "tools/sinter_optimize.py", modules[0],
                *[arg for mod in modules[1:] for arg in ("--laws", mod)],
                *preferred["replayFlags"], "--plan-only", "--report", str(report)],
               check=True, timeout=60)
fresh = json.loads(report.read_text())["plan"]
assert fresh["selected"] == preferred["selected"]
targets = {target for _, (target, _) in fresh["cuts"]}
selected = [t for t in fresh["trials"] if t["candidate"] in targets]
assert [(t["source"], t["strategy"], t["score"]) for t in selected] == [
    (t["source"], t["strategy"], t["score"]) for t in preferred["winners"]]
print(f"PASS snapshot optimizer, branch controls and fresh replay, startup {launch:.1f} ms, "
      f"median of 10 full explore requests {statistics.median(times):.2f} ms")
PY
