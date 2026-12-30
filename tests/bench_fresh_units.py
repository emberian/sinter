#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compare checked builds of new project modules with and without native templates."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import tempfile

from bench_subms_compiler import ROOT, batch, corpus, prepare


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--sinterc", type=Path, default=ROOT / ".lake/build/bin/sinterc")
    cli.add_argument("--out", type=Path, default=ROOT / ".lake/fresh-units")
    cli.add_argument("--body-edit", action="store_true",
                     help="also change the input to bench by adding one")
    cli.add_argument("names", nargs="*")
    args = cli.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (limit, limit))
    tools = Path(corpus.command(["lean", "--print-prefix"], ROOT)[1]).resolve() / "bin"
    os.environ.update(LEAN_PATH=".", LEAN_NUM_THREADS="4")
    names = args.names or list(corpus.DEFAULT_CASES)
    before, after = [], []
    for name in names:
        work = out / name
        job, _ = prepare(name, out, tools, False)
        source = (work / "Workload.lean").read_text()
        changed = re.sub(r"\bbench\b", "freshBench", source)
        assert changed != source
        if args.body_edit:
            changed, edits = re.subn(r"(def freshBench \(n : Nat\) : UInt64 :=)",
                                     r"\1 let n := n + 1;", changed)
            assert edits == 1, name
        (work / "Edited.lean").write_text(changed)
        corpus.command([tools / "lean", "-o", "Edited.olean", "Edited.lean"], work)
        before.append(job)
        after.append([str(work / "Edited.olean") if x == str(work / "Workload.olean")
                      else "bench=freshBench" if x == "bench=bench" else x for x in job])

    # Give each importer its own empty catalog. Prime it on the original
    # module in both processes so the comparison isolates native reuse.
    def measure(flags):
        with tempfile.TemporaryDirectory(dir=out) as cache:
            def jobs(rows, profile):
                return [[*row, "--catalog", str(Path(cache) / Path(row[2]).stem), *flags,
                         *(["--profile"] if profile else [])] for row in rows]
            times, log, _ = batch(args.sinterc.resolve(), out, jobs(before, False) + jobs(after, True))
        return times[len(names):], log, [(out / n / "libnative.so").read_bytes() for n in names]

    cold, _, ref = measure(["--fresh-runtime"])
    warm, log, images = measure([])
    counts = re.findall(r"^CMX hits=(\d+) disk=(\d+) misses=(\d+) fresh=(\d+)", log, re.M)
    splices = re.findall(r"^PROFILE cmx.spliceX64 (\d+) ns", log, re.M)
    assert len(counts) == len(splices) == len(names), log[-1000:]
    units = re.findall(r"^UNITS closed=(\w+) erasedHits=(\d+) filled=(\d+) "
                       r"borrowSteps=(\d+) rcHits=(\d+) ssaHits=(\d+)", log, re.M)
    local = re.findall(r"^CMX .* local=(\d+)", log, re.M)
    if units:
        assert len(units) == len(local) == len(names)
    results = {}
    for i, name in enumerate(names):
        assert images[i] == ref[i], name
        hits, disk, misses, fresh = map(int, counts[i])
        row = dict(cold_us=cold[i], warm_us=warm[i], hits=hits, disk=disk, misses=misses,
                   fresh=fresh, splice_ns=int(splices[i]))
        if units:
            closed, *stats = units[i]
            row.update(dict(zip(("erased_hits", "filled", "borrow_steps", "rc_hits", "ssa_hits"),
                                map(int, stats))), closed=(closed == "true"), local=int(local[i]))
        results[name] = row
        print(name, row, flush=True)
    (out / "results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
