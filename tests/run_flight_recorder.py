#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Linux x86-64 integration checks for both standalone entry ABIs."""
import json
from pathlib import Path
import subprocess
import tempfile


def run(*argv, status=0, data=None):
    p = subprocess.run(argv, input=data, capture_output=True, timeout=90)
    assert p.returncode == status, (argv, p.returncode, p.stdout, p.stderr)
    return p


def check_frame(data, status):
    r = json.loads(data)
    assert r["schema"] == "sinter.profile.v1" and r["exitCode"] == status
    assert r["wallUs"] > 0 and r["cpuUs"] > 0
    heap = r["heap"]
    assert len(heap["classes"]) == 10
    for field in ("allocatedBytes", "allocatedCells", "freedCells", "freedBytes",
                  "residualBytes", "residualCells"):
        assert heap[field] == sum(c[field] for c in heap["classes"])
    for row in [heap, *heap["classes"]]:
        for unit in ("Bytes", "Cells"):
            assert row["allocated"+unit] == row["freed"+unit] + row["residual"+unit]
            assert row["residual"+unit] <= row["peakLive"+unit] <= row["allocated"+unit]
    return r


def main(out):
    cli = Path(".lake/build/bin/sinterc")
    native = out / "Native.olean"
    for unit in ["Native", "Flow", "Streams"]:
        run("lean", "-o", out / (unit+".olean"), "tests/standalone/"+unit+".lean")

    args = (native, "--entry", "octets")
    profile = run(cli, "profile-run", *args, "--json", "--", "1024")
    assert profile.stdout == b"A"*1024
    report = check_frame(profile.stderr, 0)
    assert report["heap"]["classes"][-1]["peakLiveBytes"] == 24 + 8*1024
    assert report["heap"]["residualBytes"] == 0
    for profiling in (False, True):
        exe = out / ("profiled" if profiling else "plain")
        run(cli, "compile-olean", *args, "--exe", "--verify", "-o", exe,
            *(["--profile-heap"] if profiling else []))
        proc = run(exe, "1024")
        assert proc.stdout == profile.stdout
        if profiling:
            assert proc.stderr.startswith(b"SINTFR1\0") and len(proc.stderr) == 896
        else:
            assert not proc.stderr and b"profile_alloc" not in exe.read_bytes()

    n = "999999999999999999999"
    wide = run(cli, "profile-run", native, "--entry", "identity", "--json", "--", n)
    assert wide.stdout == (n+"\n").encode()
    big = check_frame(wide.stderr, 0)["bigNat"]
    assert big["mul"] > 0 and big["add"] > 0

    human = run(cli, "profile-run", native, "--entry", "zero", "--")
    assert human.stdout == b"42\n" and b"residual 0 B" in human.stderr
    io = run(cli, "profile-run", out / "Flow.olean", "--json", "--", "λ", "--json", status=6)
    assert io.stdout == "λλ--json\n".encode()
    check_frame(io.stderr, 6)
    error = run(cli, "profile-run", out / "Flow.olean", "--json", "--", "x", "stop", status=9)
    assert error.stdout == b"" and error.stderr.startswith(b"xx\n")
    check_frame(error.stderr[3:], 9)
    streams = out / "Streams.olean"
    data = b"hello\n\x00\xffXmore text\n\xff\x00"
    run(cli, "compile-olean", streams, "--exe", "-o", out / "streams")
    reference = run(out / "streams", data=data)
    copied = run(cli, "profile-run", streams, "--json", "--", data=data)
    assert copied.stdout == reference.stdout and b"\x00\xff" in copied.stdout
    assert copied.stderr.startswith(reference.stderr)
    check_frame(copied.stderr[len(reference.stderr):], 0)

    run(cli, "compile-olean", *args, "--profile-heap", status=2)
    run(cli, "profile-run", *args, "--fast", "--", "1", status=2)
    print("PASS heap accounting, opt-in frame, native replay, stdout, stderr, argv and status")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        main(Path(directory))
