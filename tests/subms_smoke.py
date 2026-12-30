#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Targeted Linux checks for the batch protocol, project edits and cache integrity."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/sinterc"


def run(*args, **kwargs):
    return subprocess.run(args, text=True, capture_output=True, check=True, **kwargs)


def main(work):
    prelude = Path(run("lean", "--print-libdir").stdout.strip()) / "Init/Prelude.olean"
    cache = work / "test.bin"
    exe = work / "increment"
    target = work / "Main.olean"
    args = ["compile-olean", str(prelude), str(target), "--catalog", str(cache),
            "--entry", "inc", "--exe", "-o", str(exe)]

    def edit(value):
        (work / "Main.lean").write_text(f"def inc (n : Nat) := n + {value}\n")
        run("lean", "-o", target.name, "Main.lean", cwd=work)

    edit(1)
    run(CLI, *args, "--fresh-runtime")
    reference = exe.read_bytes()
    assert cache.read_bytes().startswith(b"SINTCAT1")
    # A torn write must not turn a hit into a missing declaration.
    cache.write_bytes(cache.read_bytes()[:-13])
    run(CLI, *args)
    assert exe.read_bytes() == reference
    assert run(exe, "41").stdout.strip() == "42"
    with subprocess.Popen([CLI, "batch", "--stdin"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.DEVNULL) as proc:
        def send(line):
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
            return proc.stdout.readline().split()
        assert send("compile-olean --bad-flag") == ["ERR", "2"]
        for bad in ['["compile-olean",]', '["x" "y"]', r'["\uD800"]', r'["\uDC00"]',
                    '["x"] []', '[123]', '["unclosed]', '["raw\ttab"]']:
            assert send(bad) == ["ERR", "2"]
        quoted = work / 'path with space " \\ λ 𐐷'
        assert send(json.dumps(args[:-1] + [str(quoted)]))[0] == "OK"
        assert quoted.read_bytes() == reference
        assert send(json.dumps(args))[0] == "OK"
        assert exe.read_bytes() == reference
        manifest = work / "inputs.list"
        manifest.write_text(str(prelude) + "\n")
        ordinary = ["compile-olean", "--lib-list", str(manifest), str(target), "--entry", "inc",
                    "--allow-partial", "--target", "all", "--name", "test", "--out-dir", str(work)]
        def incremental(flags):
            job = json.dumps(ordinary + flags + ["--incremental"])
            for _ in range(2):
                assert send(job)[0] == "OK"
            def images():
                return [(work / ("libtest." + ext)).read_bytes() for ext in ("so", "dylib")]
            cached = images()
            run(CLI, *ordinary, *flags, "--fresh-runtime", "--no-catalog")
            assert cached == images()
            return cached
        modes = ([], ["--fast"], ["--full-runtime"])
        before = [incremental(flags) for flags in modes]
        edit(2)
        for prior, flags in zip(before, modes):
            assert incremental(flags) != prior
        assert send(json.dumps(args))[0] == "OK"
        assert run(exe, "41").stdout.strip() == "43"
        proc.stdin.close()
        assert proc.wait(timeout=30) == 1
    jobs = work / "jobs.tsv"
    jobs.write_text("\t".join(args) + "\n")
    assert run(CLI, "batch", jobs).stdout.split()[0] == "OK"
    run(CLI, *args, "--no-catalog", "--fresh-runtime")
    assert run(exe, "41").stdout.strip() == "43"
    (work / "Mixed.lean").write_text("""
axiom unavailable : Nat → Nat
def shared (n : Nat) := n + 1
def first (n : Nat) := shared (shared n)
noncomputable def rejected (n : Nat) := shared (unavailable n)
def second (n : Nat) := shared n
""")
    run("lean", "-o", "Mixed.olean", "Mixed.lean", cwd=work)
    auto = ["compile-olean", prelude, work / "Mixed.olean", "--name", "auto", "--out-dir", work]
    response = run(CLI, *auto)
    assert "l_first" in response.stdout and "l_second" in response.stdout
    assert "l_rejected" not in response.stdout
    assert (work / "libauto.so").exists() and not (work / "libauto.dylib").exists()
    run(CLI, *auto, "--target", "arm64")
    assert (work / "libauto.dylib").exists()
    refused = subprocess.run([CLI, *auto, "--entry", "rejected"], capture_output=True)
    assert refused.returncode != 0
    assert run(CLI, "--help").stdout == run(CLI, "compile-olean", "--help").stdout
    print("PASS catalog recovery, strict batch JSON, live edits, auto exports and host selection")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        main(Path(directory))
