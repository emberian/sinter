#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Run with lake env after building the session and tests.ObservationAbduction."""
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
CMD = [sys.executable, str(ROOT / "tools/observation_session.py")]
FIXTURE = "tests.ObservationAbduction"


def ask(proc, line):
    proc.stdin.write(line + b"\n")
    proc.stdin.flush()
    reply = proc.stdout.readline()
    assert reply, "session exited without a reply"
    return json.loads(reply)


def query(proc, i, name, **extra):
    line = json.dumps(dict(id=i, name=name, **extra)).encode()
    reply = ask(proc, line)
    assert reply["id"] == i and reply["ok"], reply
    return reply["result"]


def send(proc, **obj):
    return ask(proc, json.dumps(obj).encode())


def compare(proc):
    caps = send(proc, op="capabilities")["result"]
    assert set(caps["operations"]) == {"inspect", "rules", "rule", "batch", "capabilities", "plan", "intervene"}
    assert caps["offers"] >= 3 and caps["supplies"] >= 4
    page = send(proc, op="rules", name="Reuse.Valid", limit=1)["result"]
    assert page["offers"] == 0 and page["supplies"] == 2 and page["next"] == 1
    rest = send(proc, op="rules", name="Reuse.Valid", offset=page["next"])["result"]
    assert rest["next"] is None
    assert [e["name"] for e in page["entries"] + rest["entries"]] == [
        "Reuse.validNext", "Reuse.validWrap"]
    offer = send(proc, op="rules", name="Trial.free")["result"]["entries"][0]
    assert (offer["kind"], offer["premises"], offer["inputs"]) == ("offer", 1, 4)
    info = send(proc, op="rule", name=offer["name"])["result"]
    assert "Fits" in info["type"] and "Trial.free" in info["type"]
    assert info["entries"] == [offer]
    assert send(proc, op="rule", name="Trial.free")["error"]["code"] == "unregistered"

    items = [
        dict(id="a", name="Trial.dense", budget=103),
        dict(id="b", name="Trial.dense", budget=0),
        dict(id="c", name="Trial.dense", budget=103),
        dict(id="d", name="Trial.missing"),
        dict(id="e", name="Trial.openLookup"),
        dict(id="f", op="batch", items=[]),
    ]
    batch = send(proc, op="batch", id=42, items=items)
    assert batch["id"] == 42 and batch["ok"]
    rows = batch["result"]["items"]
    assert [row["id"] for row in rows] == list("abcdef")
    assert [row["cache"] for row in rows[:3]] == ["miss", "bypass", "hit"]
    assert rows[0]["result"] == rows[2]["result"]
    assert rows[1]["result"]["status"] == "exhausted"
    assert rows[3]["error"]["code"] == "unknown"
    assert rows[4]["result"]["status"] == "conditional"
    assert rows[5]["error"]["code"] == "request"
    diffs = batch["result"]["changedFields"]
    assert diffs[0] == diffs[2] == [] and diffs[3] is diffs[5] is None
    assert {"status", "budget"} <= set(diffs[1]) and "missing" in diffs[4]
    items[1]["budget"] = 104
    changed = send(proc, op="batch", items=items[:3])["result"]
    assert [r["cache"] for r in changed["items"]] == ["hit", "miss", "hit"]
    assert changed["items"][1]["result"]["status"] == "solved"
    assert changed["changedFields"] == [[], ["budget"], []]
    errors = send(proc, op="batch", items=items[3:])["result"]
    assert errors["changedFields"] == [None, None, None]
    assert send(proc, op="batch", items=[])["error"]["code"] == "items"
    too_many = [dict(name="Trial.dense")] * (caps["maxBatch"] + 1)
    assert send(proc, op="batch", items=too_many)["error"]["code"] == "items"
    assert send(proc, op="rules", name="Reuse.Valid", limit=0)["error"]["code"] == "limit"
    assert send(proc, op="rules", name="Reuse.Valid", offset=-1)["error"]["code"] == "offset"
    assert send(proc, name="Trial.dense", cache=1)["error"]["code"] == "cache"

    # A small budget cannot masquerade as evidence against a route.
    refutation = send(proc, op="batch", items=[
        dict(name="Trial.impossible", budget=2),
        dict(name="Trial.impossible"),
        dict(name="Trial.impossible"),
        dict(name="Trial.impossible", budget=2),
    ])["result"]
    rejected = refutation["items"]
    assert [item["cache"] for item in rejected] == ["bypass", "miss", "hit", "bypass"]
    assert [item["result"]["status"] for item in rejected] == [
        "exhausted", "refuted", "refuted", "exhausted"]
    assert rejected[1]["result"]["refuted"] == 1
    assert "refuted" in refutation["changedFields"][1]

    # Distinct budgets occupy distinct slots even when all yield no match.
    for n in range(200, 200 + caps["cacheEntries"] + 1):
        assert send(proc, name="Trial.untouched", budget=n)["cache"] == "miss"
    assert send(proc, name="Trial.untouched", budget=201)["cache"] == "hit"
    assert send(proc, name="Trial.untouched", budget=200)["cache"] == "miss"
    assert send(proc, name="Trial.untouched", budget=201)["cache"] == "miss"


def timed(proc, cached):
    times = []
    for i in range(100):
        name = "Trial.openLookup" if i % 2 else "Trial.dense"
        before = time.monotonic_ns()
        reply = send(proc, id=i, name=name, **({} if cached else {"cache": False}))
        times.append((time.monotonic_ns() - before) / 1e6)
        assert reply["id"] == i and reply["cache"] == ("hit" if cached else "bypass")
        assert reply["result"]["status"] == ("conditional" if i % 2 else "solved")
    return f"median {statistics.median(times):.3f} ms, p95 {statistics.quantiles(times,n=20)[-1]:.3f} ms"


def timed_batch(proc):
    # Eight clients, seven unchanged. Vary the budget for one client
    # each round and compare the complete request/reply cost.
    items = [dict(name="Trial.dense", budget=400 + i) for i in range(8)]
    assert send(proc, op="batch", items=items)["ok"]
    times = []
    for i in range(40):
        items[0]["budget"] = 500 + i
        before = time.monotonic_ns()
        rows = send(proc, op="batch", items=items)["result"]["items"]
        times.append((time.monotonic_ns() - before) / 1e6)
        assert [r["cache"] for r in rows] == ["miss"] + ["hit"] * 7
    return statistics.median(times)


def main():
    # A launcher argument cannot smuggle commands into startup imports.
    malformed = subprocess.run(CMD + ["Test\n#check 0"], capture_output=True, timeout=10)
    assert malformed.returncode == 2 and not malformed.stdout
    start = time.monotonic_ns()
    with subprocess.Popen(CMD + [FIXTURE], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        try:
            assert json.loads(p.stdout.readline()) == {"ready": True, "version": 1}
            ready_ms = (time.monotonic_ns() - start) / 1e6
            initial = send(p, id="first", name="Trial.dense")
            assert initial["cache"] == "miss"
            first = initial["result"]
            assert send(p, id="second", name="Trial.dense")["cache"] == "hit"
            assert send(p, name="Trial.dense", budget=128)["cache"] == "miss"
            assert send(p, name="Trial.dense", cache=False)["result"] == first
            assert first["status"] == "solved" and first["budget"] == 128, first
            assert first["missing"] == [] and first["supplies"]
            assert query(p, 2, "Trial.openLookup")["status"] == "conditional"
            assert query(p, "none", "Trial.untouched")["status"] == "no_match"
            assert query(p, "seed", "Trial.reached")["status"] == "solved"
            free = query(p, "open", "Trial.free")
            assert free["status"] == "conditional" and len(free["missing"]) == 1, free
            assert free["missing"][0].endswith("Fits s"), free
            assert query(p, 3, "Trial.dense", budget=0)["status"] == "exhausted"
            assert query(p, 4, "Trial.dense", budget=4096)["status"] == "solved"
            for raw, code in [
                (b"{", "json"),
                (b"\xff", "utf8"),
                (b"x"*40_000, "size"),
                (b'{"name":"Trial.dense","budget":4097}', "budget"),
                (b'{"name":"Trial.dense","budget":-1}', "budget"),
                (b'{"name":"Trial.missing"}', "unknown"),
                (b'{"name":"Trial.dense","source":"#check 0"}', "request"),
                (b'{"name":"Trial.dense\\n#check 0"}', "unknown"),
            ]:
                reply = ask(p, raw)
                assert not reply["ok"] and reply["error"]["code"] == code, reply
            compare(p)
            assert query(p, "again", "Trial.dense") == first
            query(p, "warm", "Trial.openLookup")
            fresh = timed(p, False)
            replay = timed(p, True)
            batch = timed_batch(p)
            p.stdin.close()
            assert p.wait(timeout=30) == 0
        finally:
            if p.poll() is None:
                p.stdin.close()
                try:
                    p.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    p.terminate()
    # Even identical module names in a new process start with an empty cache.
    control = subprocess.run(CMD + [FIXTURE], input=b'{"name":"Trial.dense"}\n',
                             capture_output=True, timeout=30, check=True)
    assert json.loads(control.stdout.splitlines()[1])["cache"] == "miss"
    print(f"PASS 100 live queries per mode, launch {ready_ms:.2f} ms, "
          f"fresh {fresh}, cached {replay}, 7/8 hits batch median {batch:.3f} ms")


if __name__ == "__main__":
    main()
