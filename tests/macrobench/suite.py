# SPDX-License-Identifier: AGPL-3.0-only
"""Measure a common .lean, archive all samples and fail closed on any disagreement."""
import hashlib
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys
import time

CASES = {
    "liasolver": (8, 48), "hashmap": (257, 100000), "phashmap": (257, 25000),
    "iterators": (101, 100000), "treemap": (257, 50000),
    "rbtree_del": (1000, 100000), "nqueens": (8, 13),
    "knuth_bendix": (2, 150), "bdd_sat": (3, 6),
    "selfhost_sinter_pass": (43, 10000)
}
# Unmeasured regression answers. Cross-compiler agreement on an error
# sentinel (e.g. zero for an invalid witness) must never count as success.
EXPECTED = {
    "hashmap": (17507904, 6528326420),
    "phashmap": (471183125, 950063892),
    "iterators": (12750, 12499949998),
    "treemap": (471183125, 999119463),
    "rbtree_del": (825466441, 942195124),
    "nqueens": (92, 73712),
    "knuth_bendix": (21, 79275),
    "bdd_sat": (531000528, 924000923),
    "selfhost_sinter_pass": (625967421, 997015037)
}
phase, dest, *names = sys.argv[1:]
# The focused PAP regression is opt-in so historical suite totals stay comparable.
if "saturated_pap" in names:
    CASES["saturated_pap"] = (99, 100000)
    EXPECTED["saturated_pap"] = (5247, 5000350000)
out = Path(dest).resolve()
src = Path("tests/macrobench")
runs = int(os.getenv("SAMPLES", "7"))
if runs < 1:
    sys.exit("SAMPLES must be positive")


def cmd(*args):
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode or "PANIC" in p.stderr:
        raise RuntimeError(f"{args}: exit {p.returncode}\n{p.stdout[-2000:]}{p.stderr[-3000:]}")
    return p.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def elapsed(*args):
    start = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
    log = cmd(*args)
    return time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW) - start, log


def library(name, which):
    return out / (f"lib{name}.so" if which == "sinter" else f"{name}.ref.so")


def build(name):
    prefix = Path(os.environ["LEAN_SYSROOT"]) / "bin"
    lean = prefix / "lean"
    unit = src / (name + ".lean")
    obj, c = [out / (name + suffix) for suffix in (".olean", ".c")]
    native, ref = [library(name, k) for k in ("sinter", "leanc")]
    record = dict(source=sha(unit), version=cmd(lean, "--version").strip())
    for label in ("olean", "sinter", "lean_c", "leanc", "reference", "native_total"):
        record[label] = []
    extra = ["--entry", "macro_input=newInput", "--entry", "macro_push=appendInput"] if name == "liasolver" else []
    for _ in range(runs):
        for path in (obj, c, native, ref):
            path.unlink(missing_ok=True)
        a, _ = elapsed(lean, "-o", obj, unit)
        b, log = elapsed(".lake/build/bin/sinterc", "compile-olean", obj, "--allow-partial",
                         "--entry", "bench=bench", *extra, "--out-dir", out, "--name", name)
        if log.count("CERTIFIED ") != 2 or "NEEDED" in cmd("readelf", "-d", native):
            raise ValueError(log)
        d, _ = elapsed(lean, "--c=" + str(c), "-Dcompiler.postponeCompile=false", unit)
        e, _ = elapsed(prefix / "leanc", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING",
                       "-fPIC", "-shared", c, "-o", ref, "-Wl,--no-as-needed", "-lleanshared")
        if sha(unit) != record["source"]:
            raise ValueError("source changed during build")
        for label, ns in zip(("olean", "sinter", "lean_c", "leanc", "reference", "native_total"),
                             (a, b, d, e, d+e, a+b)):
            record[label].append(ns)
    record["log"] = log
    record["files"] = {p.name: sha(p) for p in (native, ref, obj, c, out / f"lib{name}.dylib")}
    record["bytes"] = [native.stat().st_size, ref.stat().st_size]
    text = cmd("size", "-A", ref)
    record["text"] = [int(re.search(r"x86-64 code (\d+)", log)[1]),
                      int(re.search(r"\.text\s+(\d+)", text)[1])]
    record["median_ns"] = {k: median(v) for k, v in record.items() if k in
                           ("olean", "sinter", "lean_c", "leanc", "reference", "native_total")}
    return record


def invoke(name, which, n):
    init = "initialize_tests_macrobench_" + name.replace("_", "__")
    extra = [src / "ex-50-50-1.leq"] if name == "liasolver" else []
    raw = cmd(out / "host", library(name, which), "sinter" if which == "sinter" else init, str(n), *extra)
    value, wall, cpu, arena, allocations = map(int, raw.split())
    return dict(value=value, wall_ns=wall, cpu_ns=cpu, arena=arena, allocations=allocations)


def execute(name):
    manifest = json.loads((out / f"{name}.build.json").read_text())
    if sha(src / f"{name}.lean") != manifest["source"]:
        raise ValueError("stale build")
    for file, digest in manifest["files"].items():
        if sha(out / file) != digest:
            raise ValueError(f"artifact changed: {file}")
    small, n = CASES[name]
    data = dict(input=n, preflight=small, sinter=[], leanc=[], source=manifest["source"])
    if name == "liasolver":
        data["fixture"] = sha(src / "ex-50-50-1.leq")
    for i in range(-1, runs):
        size = small if i < 0 else n
        pair = {k: invoke(name, k, size) for k in (("sinter", "leanc") if i % 2 else ("leanc", "sinter"))}
        v = pair["leanc"]["value"]
        if v != pair["sinter"]["value"] or (i > 0 and v != data["value"]):
            raise ValueError(f"mismatch {size} {pair}")
        if name == "saturated_pap" and pair["sinter"]["allocations"] > 3:
            raise ValueError(f"unexpected intermediate PAP allocations {pair['sinter']}")
        if name == "liasolver":
            h = size
            for x in map(int, (src / "ex-50-50-1.expected").read_text().split()[1:]):
                h = (31*h + x + 1000003) % 1000000007
            if h != v:
                raise ValueError(f"wrong assignment digest {v}, expected {h}")
        elif v != EXPECTED[name][int(i >= 0)]:
            raise ValueError(f"unexpected digest {v} for {size}")
        if i < 0:
            data["small_value"] = v
        else:
            data["value"] = v
            for k in pair:
                data[k].append(pair[k])
    data["median_ns"] = {k: median(s["wall_ns"] for s in data[k]) for k in ("sinter", "leanc")}
    data["median_cpu_ns"] = {k: median(s["cpu_ns"] for s in data[k]) for k in ("sinter", "leanc")}
    return data


failed = []
for name in names or CASES:
    try:
        if name not in CASES:
            raise ValueError(name)
        report = out / f"{name}.{phase}.json"
        report.unlink(missing_ok=True)
        record = (build if phase == "build" else execute)(name)
        report.write_text(json.dumps(record, indent=2) + "\n")
        print("PASS", name, record.get("value"), record["median_ns"], flush=True)
    except Exception as exc:
        failed.append(name)
        print("FAIL", name, exc, flush=True)
if failed:
    sys.exit("Failed " + ", ".join(failed))
