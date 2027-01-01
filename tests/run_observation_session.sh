#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run via lake env after building Sinter.Elab.ObservationDriver and Sinter.Elab.ObservationSession.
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
def payload (n : Nat) : Fin (priced n + 1) := ⟨0,Nat.zero_lt_succ _⟩
def readFin (n : Nat) (f : Fin n) := f.val
def locked (n : Nat) := readFin (priced n + 1) (payload n)
def byResidue (x : Nat) := (([3,2,7,1] : List Nat).drop (x%4)).head?.getD 21
def repeated : Nat → Nat → Nat
  | 0,s => s
  | i+1,s => repeated i ((s + byResidue (s+i) + 13) % 1000003)
def looped (n : Nat) := repeated n 17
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
cmd = ["lean", "--run", "tools/ObservationSession.lean", *modules]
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
    assert {"plan", "intervene"} <= set(caps["operations"])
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

    def intervene(name, variants, **opts):
        line = ask(op="intervene", name=name, variants=variants, **opts)
        assert line["ok"] and line["cache"] == "bypass", line
        row = line["result"]
        assert row["entry"] == name and row["omitted"] == 0
        attempts = opts.get("attempts", caps["defaultPlanAttempts"])
        records = row["plans"]
        assert len(records) == len(variants) + 1
        assert row["reserved"] == len(records) * attempts <= caps["maxTotalAttempts"]
        assert row["attempts"] == sum(r["attempts"] for r in records)
        assert all(r["attempts"] <= attempts for r in records)
        assert len(json.dumps(row)) < 4096
        return records, row["contributions"]

    # A block absorbs a callee whose strategy becomes visible only after
    # disabling the block. Removing the callee's winner alone leaves a
    # block. Removing both changes which local implementation survives.
    alone = plan("looped", explore=True, skip=["block"])
    tag = alone["winners"][0]["strategy"]
    controls = [{"skip": ["block"]}, {"skip": [tag]}, {"skip": ["block", tag]}]
    rows, terms = intervene("looped", controls, attempts=48, explore=True)

    def active(i):
        indices = set(rows[0]["active"])
        if i:
            indices.difference_update(rows[i]["lost"])
            indices.update(rows[i]["gained"])
        return {(terms[k]["source"], terms[k]["kind"], terms[k]["strategy"]) for k in indices}

    assert ("repeated", "retained", "block") in active(0) & active(2)
    assert ("byResidue", "subsumed", tag) in active(0)
    assert ("byResidue", "retained", tag) in active(1)
    assert rows[3]["controls"] == [1, 2]
    assert len(rows[3]["jointOnly"]) == 1
    joint = terms[rows[3]["jointOnly"][0]]
    assert joint["source"] == "byResidue" and joint["kind"] == "retained" and joint["strategy"] != tag
    assert not any(r["truncated"] for r in rows)
    mixed = ask(op="intervene", name="looped", attempts=48, explore=True, detail=True,
                variants=[{"explore": False}])["result"]
    assert mixed["partialHistory"] and all(c["kind"] != "subsumed" for c in mixed["contributions"])
    assert all("elapsedUs" in p and "visited" in p for p in mixed["plans"])
    joint_replay = rows[3]["replayFlags"]
    assert rows[1]["replayFlags"] == alone["replayFlags"][:3] + ["48", "--skip=block", "--explore"]

    # Do not attribute a joint effect to truncated or missing controls.
    limits, _ = intervene("looped", controls, attempts=0, explore=True)
    assert all(r["truncated"] for r in limits) and "jointOnly" not in limits[3]
    no_controls, _ = intervene("looped", [controls[2]], explore=True)
    assert "controls" not in no_controls[1] and "jointOnly" not in no_controls[1]
    identical, _ = intervene("priced", [{}, {"prefer": "_absent"}], explore=True)
    assert all(r["lost"] == r["gained"] == [] for r in identical[1:])
    alt_plans, alt_terms = intervene("priced", [{"prefer": alt["strategy"]}], explore=True)
    assert alt_terms[alt_plans[1]["gained"][0]]["strategy"] == alt["strategy"]

    # A missing premise can be retained, then disappear because the
    # originating offer was skipped. Its absence alone proves nothing.
    wake, evidence = intervene("seeded", [{"skip": ["_wake"]}, {"skip": ["_abduced"]}])
    assert wake[1]["status"] == "refused"
    need = next(i for i, c in enumerate(evidence) if c["kind"] == "missing")
    assert "Fits" in evidence[need]["hints"][0]
    assert need not in wake[1]["lost"] and need in wake[2]["lost"]
    unknown, blocked_terms = intervene("locked", [{}])
    assert unknown[0]["status"] == "refused"
    assert any(c["kind"] == "refused" and c["source"] == "priced" and
               "transport" in c["hints"][0] for c in blocked_terms)

    for bad, code in [
        ({"variants": []}, "variants"), ({"variants": [{}] * 7}, "variants"),
        ({"variants": [{"attempts": 4}]}, "variants"),
        ({"variants": [{}, {"name": "other"}]}, "variants"),
        ({"variants": controls, "attempts": 49}, "attempts"),
        ({"variants": [{}, {"skip": ["x\n#check 0"]}]}, "skip"),
    ]:
        assert ask(op="intervene", name="priced", **bad)["error"]["code"] == code
    # An intervened query must not affect the next baseline or publish
    # the temporary worker or a lift of the original step.
    assert plan("seeded")["winners"] == live["winners"]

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
subprocess.run(["lean", "--run", "tools/SinterOptimize.lean", modules[0],
                *[arg for mod in modules[1:] for arg in ("--laws", mod)],
                *preferred["replayFlags"], "--plan-only", "--report", str(report)],
               check=True, timeout=60)
fresh = json.loads(report.read_text())["plan"]
assert fresh["selected"] == preferred["selected"]
targets = {target for _, (target, _) in fresh["cuts"]}
selected = [t for t in fresh["trials"] if t["candidate"] in targets]
assert [(t["source"], t["strategy"], t["score"]) for t in selected] == [
    (t["source"], t["strategy"], t["score"]) for t in preferred["winners"]]
# The joint intervention also has independent CLI controls.
subprocess.run(["lean", "--run", "tools/SinterOptimize.lean", modules[0],
                *[arg for mod in modules[1:] for arg in ("--laws", mod)],
                *joint_replay, "--plan-only", "--report", str(report)], check=True, timeout=60)
q = json.loads(report.read_text())["plan"]
targets = {target for _, (target, _) in q["cuts"]}
linked = [t for t in q["trials"] if t["candidate"] in targets]
assert len(linked) == 1 and all(linked[0][k] == joint[k] for k in ("source","strategy","score"))
print(f"PASS snapshot optimizer, interventions, branch controls and fresh replay, startup {launch:.1f} ms, "
      f"median of 10 full explore requests {statistics.median(times):.2f} ms")
PY
