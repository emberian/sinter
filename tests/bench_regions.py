#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Check Wasm output on built corpus and macrobench inputs, optionally timing a baseline."""
import argparse
import collections
import json
from pathlib import Path
import re
import resource
from statistics import median
import subprocess
import time

from bench_corpus import run_corpus

NODE = """
const fs = require('fs');
const [file, input, samples] = process.argv.slice(1);
const mod = new WebAssembly.Module(fs.readFileSync(file));
const times = [];
for (let i = -1; i < Number(samples); i++) {
  const e = new WebAssembly.Instance(mod, {}).exports;
  let xs;
  if (e.macro_input) {
    xs = e.macro_input(6001n);
    for (const s of fs.readFileSync('tests/macrobench/ex-50-50-1.leq','utf8').trim().split(/\\s+/)) {
      const v = BigInt(s);
      xs = e.macro_push(xs, 2n*((v<<1n)^(v>>63n))+1n);
    }
  }
  const n = BigInt(input)*2n+1n;
  const start = process.hrtime.bigint();
  const val = xs === undefined ? e.bench(n) : e.bench(n, xs);
  const elapsed = process.hrtime.bigint()-start;
  if (i>=0) times.push([BigInt.asUintN(64, val).toString(16), Number(elapsed)]);
}
console.log(JSON.stringify(times));
"""


def inputs(corpus, macro, full=False):
    lib = Path(subprocess.check_output(["lean", "--print-libdir"], text=True).strip())
    expected = json.loads((run_corpus.SRC / "expected.json").read_text())
    for name in run_corpus.DEFAULT_CASES:
        size = run_corpus.CASES[name][2 if full else 1]
        root = corpus / name
        info = json.loads((root / "build.json").read_text())
        files = [lib / x for x in info["sinter"]["library_modules"]]
        files.extend(root / (x + ".olean") for x in info["modules"])
        yield name, size, int(expected[name][str(size)], 16), files
    for path in sorted(macro.glob("*.build.json")):
        name = path.name.split(".")[0]
        info = json.loads(path.read_text())
        data = json.loads((macro / (name + ".run.json")).read_text())
        files = [lib / "Init" / x for x in info["imports"]]
        files.append(macro / (name + ".olean"))
        if name == "liasolver":
            files.extend(["--entry", "macro_input=newInput", "--entry", "macro_push=appendInput"])
        if full:
            yield name, data["input"], 2*data["sinter"][0]["value"] + 1, files
        else:
            yield name, data["preflight"], 2*data["small_value"] + 1, files


def measure(opts, name, size, expected, files):
    result = {"name": name, "input": size}
    compilers = [("new", opts.sinterc)]
    if opts.baseline:
        compilers.insert(0, ("base", opts.baseline))
    for i in range(opts.repeat + 1):
        for key, exe in compilers[::(-1 if i % 2 else 1)]:
            row = result.setdefault(key, {"compile_ms": []})
            if "error" in row or (i == opts.repeat and key == "base"):
                continue
            out = opts.out / (name + "." + key + ".wasm")
            cmd = [exe, "compile-olean", *files, "--entry", "bench=bench",
                   "--allow-partial", "--wasm", "-o", out]
            if key == "new" and name in opts.large_memory_for:
                cmd.append("--wasm-large-memory")
                row["large_memory"] = True
            if i == opts.repeat:
                cmd.append("--profile")
            start = time.monotonic_ns()
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=180)
            elapsed = (time.monotonic_ns() - start) / 1e6
            if p.returncode or "PANIC" in p.stderr:
                row["error"] = p.stderr[-800:] or str(p.returncode)
                continue
            row["bytes"] = out.stat().st_size
            if i < opts.repeat:
                row["compile_ms"].append(elapsed)
            else:
                counts = collections.Counter()
                for line in p.stderr.splitlines():
                    if line.startswith("REGIONS "):
                        counts.update({k: int(v) for k, v in re.findall(r"(\w+)=(\d+)", line)})
                row["stats"] = dict(counts)
    for key, _ in compilers:
        row = result[key]
        if "error" in row:
            continue
        out = opts.out / (name + "." + key + ".wasm")
        try:
            # Keep the recursive workload on the same V8 tier on both compilers.
            flags = ["--stack-size=131072"]
            if opts.full and name == "ackermann_cps_mutual":
                flags = ["--no-liftoff", "--stack-size=1800000"]
            p = subprocess.run(["node", *flags, "-e", NODE, out, str(size), str(opts.samples)],
                               capture_output=True, text=True, timeout=60)
            if p.returncode:
                row["run_error"] = p.stderr[:500] or str(p.returncode)
                continue
            runs = json.loads(p.stdout)
            if not all(int(v, 16) == expected for v, _ in runs):
                row["run_error"] = f"expected {expected:x}, got {runs[0][0]}"
            else:
                row["ns"] = [t for _, t in runs]
                row["median_ns"] = median(row["ns"])
        except subprocess.TimeoutExpired:
            row["run_error"] = "timeout"
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True)
    parser.add_argument("--macro", type=Path, required=True)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--sinterc", type=Path, default=Path(".lake/build/bin/sinterc"))
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--full", action="store_true", help="time the full input instead of the preflight")
    parser.add_argument("--large-memory-for", nargs="+", default=[], metavar="NAME",
                        help="pass --wasm-large-memory to the candidate for the named workloads")
    options = parser.parse_args()
    # Match the recursive macrobench host's stack allowance.
    limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (limit, limit))
    if min(options.repeat, options.samples) < 1:
        parser.error("repeat and samples must be positive")
    options.out.mkdir(parents=True, exist_ok=True)
    failures = []
    baseline_failures = []
    with (options.out / "regions.jsonl").open("w") as log:
        for job in inputs(options.corpus, options.macro, options.full):
            data = measure(options, *job)
            if "base" in data and "ns" not in data["base"]:
                baseline_failures.append(job[0])
            if "ns" not in data["new"]:
                failures.append(job[0])
            print(json.dumps(data), file=log, flush=True)
            print(job[0], *(data[k].get("bytes", "failed") for k in ("base","new") if k in data),
                  data["new"].get("stats", {}), data["new"].get("run_error", "")[:90], flush=True)
    if baseline_failures:
        print("No baseline result for", ", ".join(baseline_failures))
    if failures:
        raise SystemExit("Failed " + ", ".join(failures))
