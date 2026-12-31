#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise specialization across real module edits, ABI changes and warm jobs."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/sinterc"


def run(*args, cwd=ROOT):
    result = subprocess.run(args, cwd=cwd, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{args}\n{result.stdout}\n{result.stderr}")
    return result


def check(work):
    work.mkdir(parents=True, exist_ok=True)
    prelude = Path(run("lean", "--print-libdir").stdout.strip()) / "Init/Prelude.olean"
    manifest = work / "inputs.list"
    manifest.write_text(f"{prelude}\n")

    def source(mod, code):
        (work / f"{mod}.lean").write_text(code)
        run("env", "LEAN_PATH=.", "lean", "-o", f"{mod}.olean", f"{mod}.lean", cwd=work)

    def library(n):
        source("CoreFns", f"def helper (n : Nat) := Nat.add (Nat.mul n 3) {n}\n")

    def root(n):
        source("App", f"""import CoreFns
def evaluateNat (n : Nat) := Nat.add (helper n) {n}
def invoke (f : Nat → Nat) (n : Nat) := f n
""")

    library(4)
    root(2)
    base = ["compile-olean", "--lib-list", str(manifest), str(work / "CoreFns.olean"),
            str(work / "App.olean"), "--target", "all", "--out-dir", str(work),
            "--catalog", str(work / "index"), "--name", "test", "--profile"]
    entries = ["--entry", "evaluateNat=evaluateNat", "--entry", "alias=evaluateNat", "--entry", "helper=helper"]

    def images():
        return [(work / f"libtest.{ext}").read_bytes() for ext in ("so", "dylib")]

    with (work / "diagnostics").open("w+") as log, subprocess.Popen(
            [CLI, "batch", "--stdin"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            stderr=log, text=True) as proc:
        def request(args):
            proc.stdin.write(json.dumps(args) + "\n")
            proc.stdin.flush()
            reply = proc.stdout.readline()
            assert reply.startswith("OK "), reply
            actual = images()
            # Compare both checked ISAs with all resident paths disabled.
            run(CLI, *[x for x in args if x != "--incremental"], "--fresh-runtime", "--no-catalog")
            assert actual == images()
            return actual

        first = request(base + entries)
        second = request(base + entries + ["--incremental"])
        assert first == second == request(base + entries + ["--incremental"])
        root(9)
        third = request(base + entries + ["--incremental"])
        assert third != first
        library(10)
        fourth = request(base + entries + ["--incremental"])
        assert fourth != third
        request(base + ["--entry", "invoke=invoke", "--incremental"])
        proc.stdin.close()
        assert proc.wait(timeout=30) == 0
        log.seek(0)
        text = log.read()
        assert "PANIC" not in text, text
        assert "MODULAR fallback=optimizeEntries" in text, text
        assert "PROFILE incremental.inputs" in text, text
        assert re.search(r"workerHits=[1-9]", text), text
        assert len(re.findall(r"nativeHits=[1-9]", text)) >= 2, text

    exe = work / "result"
    run(CLI, *base[:5], "--entry", "evaluateNat", "--exe", "--verify", "-o", exe)
    assert run(exe, "7").stdout.strip() == "40"
    print("PASS shared workers, both native stencils, edited roots and imports, dynamic fallback")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
