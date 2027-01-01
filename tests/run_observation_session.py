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


def main():
    # A launcher argument cannot smuggle commands into startup imports.
    malformed = subprocess.run(CMD + ["Test\n#check 0"], capture_output=True, timeout=10)
    assert malformed.returncode == 2 and not malformed.stdout
    start = time.monotonic_ns()
    with subprocess.Popen(CMD + [FIXTURE], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        try:
            assert json.loads(p.stdout.readline()) == {"ready": True, "version": 1}
            ready_ms = (time.monotonic_ns() - start) / 1e6
            first = query(p, "first", "Trial.dense")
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
            # Alternate independent solved and unresolved searches. A bad
            # request or a smaller budget must never poison a later answer.
            times = []
            for i in range(100):
                before = time.monotonic_ns()
                got = query(p, i, "Trial.openLookup" if i % 2 else "Trial.dense")
                times.append((time.monotonic_ns() - before) / 1e6)
                assert got["status"] == ("conditional" if i % 2 else "solved"), got
            assert query(p, "again", "Trial.dense") == first
            p.stdin.close()
            assert p.wait(timeout=30) == 0
        finally:
            if p.poll() is None:
                p.stdin.close()
                try:
                    p.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    p.terminate()
    print(f"PASS {len(times)} live queries, launch {ready_ms:.2f} ms, "
          f"median {statistics.median(times):.3f} ms, "
          f"p95 {statistics.quantiles(times,n=20)[-1]:.3f} ms")


if __name__ == "__main__":
    main()
