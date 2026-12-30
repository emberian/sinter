#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Validate both persistent stencil formats on a new project declaration."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from bench_subms_compiler import ROOT, batch, corpus, prepare


def check(out):
    os.environ.update(LEAN_PATH=".", LEAN_NUM_THREADS="4")
    tools = Path(corpus.command(["lean", "--print-prefix"], ROOT)[1]).resolve() / "bin"
    name = "std_hashmap_wordfreq"
    work = out / name
    job, _ = prepare(name, out, tools, False)
    cache = out / "test.bin"
    cli = ROOT / ".lake/build/bin/sinterc"

    def compile_job(*flags):
        _, log = corpus.command([cli, *job, "--target", "all", "--catalog", cache,
                                 "--profile", *flags], ROOT)
        return [(work / ("libnative." + ext)).read_bytes() for ext in ("so", "dylib")], log

    original = job.copy()
    compile_job()
    units = list((out / "test.bin.units").glob("*.cmx"))
    assert units
    old = units[0].read_bytes()
    assert old.startswith(b"SINTCMX3")
    units[0].write_bytes(old[:-5])
    first, log = compile_job()
    assert units[0].read_bytes() == old
    assert first == compile_job("--fresh-runtime", "--no-catalog")[0]

    edited = work / "Edited.lean"
    edited.write_text((work / "Workload.lean").read_text() + "\ndef updated (n : Nat) := bench n\n")
    corpus.command([tools / "lean", "-o", "Edited.olean", edited.name], work)
    job[job.index(str(work / "Workload.olean"))] = str(work / "Edited.olean")
    job[job.index("bench=bench")] = "bench=updated"
    current, log = compile_job()
    disk = [int(n) for n in re.findall(r"CMX hits=\d+ disk=(\d+)", log)]
    assert len(disk) == 2 and all(disk), log[-1200:]
    assert current == compile_job("--fresh-runtime", "--no-catalog")[0]
    fast, log = compile_job("--fast")
    assert "CMX hits=0 disk=0" in log
    assert fast == compile_job("--fast", "--fresh-runtime", "--no-catalog")[0]
    # This edit changes the body, local numbering and remaining erasure
    # budget. Require actual import and compare both targets with fresh code.
    source = (work / "Workload.lean").read_text()
    changed = source.replace("def bench (n : Nat) : UInt64 :=",
                             "def updated (n : Nat) : UInt64 := let n := n + 1;")
    assert changed != source
    edited.write_text(changed)
    corpus.command([tools / "lean", "-o", "Edited.olean", edited.name], work)
    opts = ["--target", "all", "--catalog", str(cache)]
    for flags in ([], ["--fast"]):
        ref, _ = compile_job(*flags, "--fresh-runtime", "--no-catalog")
        _, log, _ = batch(cli, out, [original + opts + flags, job + opts + flags + ["--profile"]])
        counters = re.search(r"UNITS closed=true erasedHits=(\d+) filled=\d+ "
                             r"borrowSteps=(\d+) rcHits=(\d+) ssaHits=(\d+)", log)
        assert counters and all(map(int, counters.groups())), log[-1600:]
        assert ref == [(work / ("libnative." + ext)).read_bytes() for ext in ("so", "dylib")]
    # A warmed process must reject insufficient fuel just like a cold one.
    tiny = job + opts + ["--fuel", "8"]
    run = subprocess.run([cli, "batch", "--stdin"], cwd=ROOT, text=True, capture_output=True,
                         input="".join(json.dumps(x) + "\n" for x in (tiny, job + opts, tiny)))
    assert [line.split()[0] for line in run.stdout.splitlines()] == ["ERR", "OK", "ERR"]
    assert run.stderr.count("fuelExhausted") == 2 and "PANIC" not in run.stderr
    print("PASS checked and fast edited-body imports, identical images and fuel rejection")
    print("PASS torn stencil, new root, disk hits on both ISAs and fast-mode isolation", disk)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as directory:
        check(Path(directory))
