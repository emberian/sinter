# SPDX-License-Identifier: AGPL-3.0-only
"""Compare fresh and session Lake on an observable sequence of project edits."""

import argparse
import json
import os
from pathlib import Path
import selectors
import statistics
import subprocess
import tempfile
import time

import bench_lake as bench


def edit(root, step):
    if step.startswith("main"):
        delta = int(step[-1])
        (root / "Main.lean").write_text(
            'import Driver\n\ndef main (args : List String) : IO Unit := do\n'
            f'  IO.println (zooBench ((args.headD "0").toNat!) + {delta})\n')
    elif step == "dependency":
        driver = root / "Driver.lean"
        driver.write_text(driver.read_text().replace("zooBench", "originalBench")
                          + "\ndef zooBench (n : Nat) : Nat := originalBench n + 13\n")


def sequence(root, mode, tool, env, expected, executables):
    timings = {}
    previous = None
    process = None
    with tempfile.TemporaryFile(mode="w+t") as log, selectors.DefaultSelector() as selector:
        try:
            for step in ("clean", "current", "main1", "main2", "main3", "dependency", "main4", "current2"):
                edit(root, step)
                if mode == "batch":
                    start = time.monotonic_ns()
                    if process is None:
                        process = subprocess.Popen([tool, "build-batch", "-v"], cwd=root,
                                                   stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                                   stderr=log, env=env, text=True)
                        selector.register(process.stdout, selectors.EVENT_READ)
                    process.stdin.write("build\n")
                    process.stdin.flush()
                    if not selector.select(timeout=180) or process.stdout.readline().strip() != "OK":
                        log.seek(0)
                        raise RuntimeError(log.read()[-4000:])
                    ms = (time.monotonic_ns() - start) / 1e6
                else:
                    ms, route = bench.build(root, tool, env)
                    if step.startswith("current") != (route == "current"):
                        raise RuntimeError(f"unexpected {route} on {step}")
                    if mode == "fresh" and route == "leanc fallback":
                        raise RuntimeError("unexpected compiler fallback")
                timings[step] = round(ms, 3)
                result = bench.observe(root)
                if expected.setdefault(step, result) != result:
                    raise RuntimeError(f"{mode} changed modules or output at {step}")
                if previous is not None:
                    delta = 13 if step == "dependency" else int(step.startswith("main"))
                    if result[1] != [v + delta for v in previous]:
                        raise RuntimeError(f"stale output at {step}")
                previous = result[1]
                if mode != "stock":
                    digest = bench.zoo.digest(root / ".lake/build/bin/bench")
                    if executables.setdefault(step, digest) != digest:
                        raise RuntimeError(f"session executable changed at {step}")
        finally:
            if process is not None:
                process.stdin.close()
                if process.wait(timeout=30):
                    log.seek(0)
                    raise RuntimeError(log.read()[-4000:])
        if mode == "batch":
            log.seek(0)
            text = log.read()
            if "falling back to leanc" in text or "PANIC" in text:
                raise RuntimeError(text[-4000:])
    return timings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "sinter", "sources"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--pairs", type=int, default=3)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("projects", nargs="*", default=["lasm", "mojo-grimoire", "theseus"])
    args = parser.parse_args()
    if min(args.pairs, args.threads) < 1 or set(args.projects) - bench.zoo.CASES.keys():
        parser.error("use positive counts and known Zoo projects")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "SINTER_"))}
    env["LEAN_NUM_THREADS"] = str(args.threads)
    order = ["stock", "fresh", "batch"]
    for name in args.projects:
        files = bench.project(args.sources, name)
        samples = {mode: [] for mode in order}
        for pair in range(args.pairs):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                expected, executables = {}, {}
                for mode in order[::1 if pair % 2 == 0 else -1]:
                    for path, data in files.items():
                        (root / path).parent.mkdir(parents=True, exist_ok=True)
                        (root / path).write_bytes(data)
                    tool = (args.stock if mode == "stock" else args.sinter).resolve() / "bin/lake"
                    sample = sequence(root, mode, tool, env, expected, executables)
                    print(json.dumps(dict(project=name, mode=mode, pair=pair, ms=sample)), flush=True)
                    samples[mode].append(sample)
                    (root / ".lake").rename(root / (mode + "-artifacts"))
        for mode, rows in samples.items():
            edits = [ms for row in rows for key, ms in row.items() if key.startswith("main")]
            print(json.dumps(dict(project=name, mode=mode, median_main_ms=statistics.median(edits),
                                  median_dependency_ms=statistics.median(r["dependency"] for r in rows),
                                  median_total_ms=statistics.median(sum(r.values()) for r in rows))))


if __name__ == "__main__":
    main()
