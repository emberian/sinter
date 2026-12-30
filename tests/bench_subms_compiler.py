#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Time real native writes, compare fresh and spliced images, run both digest sizes."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
from statistics import median
import subprocess
import time

from bench_corpus import run_corpus as corpus

ROOT = corpus.ROOT
FOCUS = ("mandelbrot", "sieve_prime", "heapsort_f64", "dijkstra_heap",
         "slop_option_chain", "monad_reader_state_except")
PHASES = {"decode": ["decodeOlean", "conePrune+OleanLower"],
          "erase": ["index", "LeanExpr->ANF"], "opt": ["Specialize+Unbox"],
          "perceus": ["Perceus+Lower"], "middle": ["linkRuntime", "Regions"],
          "user-codegen": ["backend.prepare", "backend.emitX64"],
          "runtime-splice": ["backend.spliceX64"], "replay": ["backend.checkX64"],
          "elf": ["backend.elf"]}


def prepare(name, out, tools, reuse):
    work = out / name
    work.mkdir(exist_ok=True)
    modules = corpus.prepare(corpus.SRC / (name + ".lean"), work)
    roots = {"Init"}
    inputs = []
    for mod in modules:
        src, obj = work / (mod + ".lean"), work / (mod + ".olean")
        roots.update(re.findall(r"(?m)^import +(Std(?:\.\w+)*)\b", src.read_text()))
        if not reuse or not obj.exists():
            corpus.command([tools / "lean", "-o", obj.name, src.name], work)
        inputs.append(str(obj))
    lib, deps = corpus.closure(tools, out, tuple(sorted(roots)))
    paths = [str(lib / p) for p in deps]
    manifest = out / ("-".join(sorted(roots)) + ".list")
    manifest.write_text("\n".join(paths) + "\n")
    options = inputs + ["--entry", "bench=bench", "--allow-partial",
                        "--name", "native", "--out-dir", str(work)]
    return ["compile-olean", "--lib-list", str(manifest), *options], ["compile-olean", *paths, *options]


def batch(binary, out, jobs):
    # Avoid a full stderr pipe when a verbose or malformed job is encountered.
    with (out / "batch.log").open("w+") as log:
        data = "".join(json.dumps(job, ensure_ascii=False) + "\n" for job in jobs)
        start = time.perf_counter_ns()
        proc = subprocess.run([binary, "batch", "--stdin"], text=True, input=data,
                              stdout=subprocess.PIPE, stderr=log, cwd=ROOT, timeout=1800)
        wall = (time.perf_counter_ns() - start) / 1000
        lines = proc.stdout.splitlines()
        log.seek(0)
        diagnostic = log.read()
        if proc.returncode or len(lines) != len(jobs) or "PANIC" in diagnostic:
            errors = [(i, job[-8:]) for i, (job, line) in enumerate(zip(jobs, lines))
                      if not line.startswith("OK ")]
            raise RuntimeError(f"{errors[:5]}\n{diagnostic[-3000:]}")
        return [int(line.split()[1]) for line in lines], diagnostic, wall


def singles(binary, baseline, full, out, repeat):
    args = [*full, "--target", "x86_64"]
    result = {}
    def measure(key, exe, argv, runs):
        samples = [corpus.command([exe, *argv], ROOT)[0] for _ in range(runs)]
        result[key] = median(samples)
    image = Path(full[-1]) / "libnative.so"
    if baseline:
        measure("head_ms", baseline, args, repeat)
        original = image.read_bytes()
    cache = out / "single.bin"
    cache.unlink(missing_ok=True)
    measure("populate_ms", binary, [*args, "--catalog", cache], 1)
    measure("disk_ms", binary, [*args, "--catalog", cache], repeat)
    if baseline and image.read_bytes() != original:
        raise RuntimeError("one-shot certified library differs from the baseline")
    measure("disk_fast_ms", binary, [*args, "--catalog", cache, "--fast"], repeat)
    measure("boot_ms", binary, ["--help"], repeat)
    print(result, flush=True)
    return result


def verify(binary, out, jobs, names, flags, incremental):
    flags = [*flags, "--target", "all"]
    expected = json.loads((corpus.SRC / "expected.json").read_text())
    def images():
        return {(name, ext): (out / name / ("libnative." + ext)).read_bytes()
                for name in names for ext in ("so", "dylib")}
    batch(binary, out, [[*jobs[n], *flags, "--fresh-runtime", "--no-catalog"] for n in names])
    reference = images()
    if incremental:
        batch(binary, out, [[*jobs[n], *flags, "--incremental"] for n in names] * 2)
    else:
        batch(binary, out, [[*jobs[n], *flags] for n in names])
    for key, data in images().items():
        if reference[key] != data:
            raise RuntimeError(f"fresh image mismatch {key}")
    for name in names:
        for size in corpus.CASES[name][1:]:
            got = corpus.invoke(out / name, "sinter", size, 120)["digest"]
            if got != expected[name][str(size)]:
                raise RuntimeError(f"{name} {size}: {got} != {expected[name][str(size)]}")
    print(f"{flags or ['certified']} {len(names)} image pairs and digests passed", flush=True)
    return reference


def bench(binary, out, jobs, names, flags, repeat, target, incremental=False):
    base = {n: [*jobs[n], *flags, "--target", target] for n in names}
    # Report repeated, byte-identical inputs separately. Ordinary jobs
    # always decode the project and compile the full user suffix.
    order = list(names) * (repeat + 1)
    profile_jobs = [] if incremental else [[*base[n], "--profile"] for n in names]
    samples, log, wall = batch(binary, out, [base[n] for n in order] + profile_jobs)
    print(f"{len(samples)} jobs including warmup, startup and profiling: {wall:.0f} us", flush=True)
    samples = samples[:len(order)]
    if incremental:
        return {n: dict(us=median(samples[len(names)+i::len(names)]),
                        samples=samples[len(names)+i::len(names)]) for i, n in enumerate(names)}
    parts = re.split(r"(?=^CONE inputs=)", log, flags=re.M)[1:]
    if len(parts) != len(names):
        raise RuntimeError("missing profile output")
    result = {}
    for i, name in enumerate(names):
        data = samples[len(names)+i::len(names)]
        profile = parts[i]
        ns = {k: int(v) for k, v in re.findall(r"^PROFILE (\S+) (\d+) ns", profile, re.M)}
        phases = {k: round(sum(ns.get(p, 0) for p in ps) / 1000, 1) for k, ps in PHASES.items()}
        row = dict(us=median(data), samples=data, phases=phases, files=profile.splitlines()[0])
        result[name] = row
        print(f"{name} {row['us']} us {row['files']}", flush=True)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=ROOT / ".lake/subms")
    p.add_argument("--sinterc", type=Path, default=ROOT / ".lake/build/bin/sinterc")
    p.add_argument("--baseline", type=Path, help="unmodified sinterc for one-shot comparison")
    p.add_argument("--target", choices=("host", "x86_64"), default="x86_64")
    p.add_argument("--repeat", type=int, default=5)
    p.add_argument("--reuse", action="store_true", help="reuse previously prepared workload oleans")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--skip-verify", action="store_true")
    p.add_argument("--skip-single", action="store_true")
    p.add_argument("--incremental", action="store_true", help="also time jobs with unchanged IR")
    p.add_argument("--incremental-only", action="store_true")
    p.add_argument("names", nargs="*", default=[])
    args = p.parse_args()
    if args.repeat < 1:
        p.error("--repeat must be positive")
    names = args.names or list(FOCUS) + [n for n in corpus.DEFAULT_CASES if n not in FOCUS]
    out, binary = args.out.resolve(), args.sinterc.resolve()
    out.mkdir(parents=True, exist_ok=True)
    limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (limit, limit))
    prefix = Path(corpus.command(["lean", "--print-prefix"], ROOT)[1]).resolve()
    os.environ.update(LEAN_PATH=".", LEAN_NUM_THREADS="4",
                      LD_LIBRARY_PATH=str(prefix / "lib/lean") + ":" + os.getenv("LD_LIBRARY_PATH", ""))
    corpus.command(["cc", "-O2", "-DNDEBUG", "-isystem", prefix / "include",
                    corpus.SRC / "host.c", "-ldl", "-o", out / "host"], ROOT)
    jobs, full = {}, {}
    for name in names:
        jobs[name], full[name] = prepare(name, out, prefix / "bin", args.reuse)
    if args.prepare_only:
        return
    result = {}
    if not args.skip_single:
        result["single"] = singles(binary, args.baseline, full[names[0]], out, min(5, args.repeat))
    for mode, flags in [("fast", ["--fast"]), ("certified", [])]:
        if not args.skip_verify:
            reference = verify(binary, out, jobs, names, flags, args.incremental or args.incremental_only)
        if not args.incremental_only:
            result[mode] = bench(binary, out, jobs, names, flags, args.repeat, args.target)
        if args.incremental or args.incremental_only:
            rows = bench(binary, out, jobs, names, flags + ["--incremental"], args.repeat,
                         args.target, incremental=True)
            print("incremental", mode, {k: v["us"] for k, v in rows.items()}, flush=True)
            result[mode + "_incremental"] = rows
        if not args.skip_verify:
            for name in names:
                if (out / name / "libnative.so").read_bytes() != reference[name, "so"]:
                    raise RuntimeError(f"timed image differs from fresh emission for {name}")
        file = "incremental.json" if args.incremental_only else "measurements.json"
        (out / file).write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
