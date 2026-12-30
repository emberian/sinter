# SPDX-License-Identifier: AGPL-3.0-only
"""One outstanding request at a time. The timed interval includes both pipes."""
import math
import pathlib
import subprocess
import sys
import time


def report(label, samples):
    ordered = sorted(samples)
    def percentile(p):
        return ordered[math.ceil(len(ordered) * p) - 1] / 1000
    print(f"{label} n={len(samples)} p50={percentile(.5):.3f} "
          f"p99={percentile(.99):.3f} max={percentile(1):.3f} us", flush=True)


def fields(reply):
    return dict(item.split("=", 1) for item in reply.split() if "=" in item)


class Client:
    def __init__(self, inputs):
        self.child = subprocess.Popen([".lake/build/bin/sinterc", "daemon", *inputs],
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        ready = self.child.stdout.readline().decode().strip()
        if not ready.startswith("READY "):
            raise RuntimeError(f"daemon startup failed: {ready}")
        self.info = fields(ready)
        print(ready, flush=True)

    def query(self, text, expect="OK ", samples=None, frame=b""):
        data = (text + "\n").encode() + frame
        start = time.perf_counter_ns()
        self.child.stdin.write(data)
        self.child.stdin.flush()
        reply = self.child.stdout.readline()
        elapsed = time.perf_counter_ns() - start
        if samples is not None:
            samples.append(elapsed)
        line = reply.decode().strip()
        if not (line.startswith(expect) if expect.endswith(" ") else line == expect):
            raise RuntimeError(f"{text} -> {line!r}, expected {expect!r}")
        return fields(line)

    def close(self):
        self.child.stdin.close()
        if self.child.wait(timeout=10):
            raise RuntimeError("abnormal daemon exit")


def gate(folder, prelude):
    flags = Client([prelude, folder / "Flag.olean", "--entry", "flag", "--entry", "viaFlag"])
    try:
        flags.query("RUN viaFlag 0", "OK result=7")
        flags.query(f"PATCH_DECL flag {folder}/Change.olean RUN viaFlag 0", "OK dirty=1 result=9")
        flags.query("RUN flag 1", "ERR ")
        flags.query("CHECK", "OK equivalent")
    finally:
        flags.close()
    client = Client([prelude, folder / "Base.olean"])
    assert int(client.info["exports"]) >= 513
    q = client.query
    try:
        assert q("RUN root 7")["result"] == "42"
        assert q(f"PATCH_DECL leaf0 {folder}/Edit.olean RUN root 7")["result"] == "70"
        q(f"PATCH_DECL leaf0 nat={2**123} RUN leaf0 7", f"OK dirty=1 result={2**123}")
        q("PATCH_DECL leaf0 nat=9 RUN root 7", "OK dirty=1 result=18")
        frame = (folder / "Edit.kv").read_bytes()
        q(f"PATCH_DECL leaf0 @{len(frame)} RUN root 7", "OK dirty=1 result=70", frame=frame)
        q("PATCH_DECL leaf0 @3", "ERR ", frame=b"bad")
        q(f"PATCH_DECL leaf0 {folder}/Bad.olean", "ERR ")
        q("PATCH_DECL leaf0 nat=13 RUN root -1", "ERR ")
        q("PATCH_DECL bogus nat=0", "ERR ")
        q("ADD_RULE 18446744073709551616", "ERR ")
        assert q("RUN root 7")["result"] == "70"
        q("ADD_RULE 18446744073709551615", "OK dirty=0 ")
        q("CHECK", "OK equivalent")
        ping, inspect, patch, rule, edits = [], [], [], [], []
        for _ in range(1000):
            q("PING", "OK PONG", ping)
            q("INSPECT root", samples=inspect)
        slots = [q(f"INSPECT leaf{i}") for i in range(1, 501)]
        root = q("INSPECT root")
        for i, slot in enumerate(slots, start=1):
            current = 2 * (i + 7)
            q(f"PATCH_DECL leaf0 add={i} RUN root 7", f"OK dirty=1 result={current}", patch)
            q(f"ADD_RULE {slot['mask']} RUN leaf{i} 7", f"OK dirty=1 result={21+i}", rule)
            edits.extend((patch[-1], rule[-1]))
        assert q("INSPECT root") == root
        assert q("RUN root 7")["result"] == "1014"
        q("CHECK", "OK equivalent")
        q("ADD_RULE 0 RUN root 7", "OK dirty=513 result=1014")
        q("CHECK", "OK equivalent")
        # The sibling in Caller.olean is a different function. The edit must
        # link against the currently published leaf, even with all rules on.
        q(f"PATCH_DECL root {folder}/Caller.olean RUN root 7", "OK dirty=1 result=510")
        q("PATCH_DECL leaf0 add=9 RUN root 7", "OK dirty=1 result=19")
        q("CHECK", "OK equivalent")
        for name, samples in zip(("PING", "INSPECT", "PATCH_DECL", "ADD_RULE", "combined"),
                                 (ping, inspect, patch, rule, edits)):
            report(name, samples)
        print("PASS live edits, mapped bytes, clean caller, ABI rejection and cold replay")
    finally:
        client.close()


if __name__ == "__main__":
    gate(pathlib.Path(sys.argv[1]), sys.argv[2])
