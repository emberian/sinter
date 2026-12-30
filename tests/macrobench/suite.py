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
    "selfhost_sinter_pass": (43, 10000),
    "ackermann_cps_mutual": (4, 8),
    "rubik_ida_star": (12, 44),
    "hamt_persistent_set": (2049, 100000),
    "unification_hindley_milner": (5, 15),
    "regexp_derivatives_brzozowski": (103, 100000),
    "cellular_hashlife_quadtree": (2, 24),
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
    "selfhost_sinter_pass": (625967421, 997015037),
    "ackermann_cps_mutual": (125911213, 2045912525),
    "rubik_ida_star": (12, 42),
    "hamt_persistent_set": (565529709, 414731421),
    "unification_hindley_milner": (669, 688125),
    "regexp_derivatives_brzozowski": (43826273, 126010779),
    "cellular_hashlife_quadtree": (3769009392, 2415050283),
}
# Preserve the original single-module build inputs for historical cases.
# These new programs need executable Boolean or Option dictionary bodies.
IMPORTS = {
    "rubik_ida_star": ("Prelude",),
    "hamt_persistent_set": ("Prelude",),
    "unification_hindley_milner": ("Prelude", "GetElem", "Data/Option/Basic", "Control/Basic"),
    "regexp_derivatives_brzozowski": ("Prelude",),
    "cellular_hashlife_quadtree": ("Prelude",),
}
phase, dest, *names = sys.argv[1:]
# The focused PAP regression is opt-in so historical suite totals stay comparable.
if "saturated_pap" in names:
    CASES["saturated_pap"] = (99, 100000)
    EXPECTED["saturated_pap"] = (5247, 5000350000)
out = Path(dest).resolve()
src = Path("tests/macrobench")
sinterc = Path(os.getenv("SINTERC", ".lake/build/bin/sinterc"))
runs = int(os.getenv("SAMPLES", "7"))
if runs < 1:
    sys.exit("SAMPLES must be positive")


def cmd(*args):
    p = subprocess.run(args, capture_output=True, text=True, timeout=180)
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
    init = prefix.parent / "lib/lean/Init"
    imports = [init / (mod + ".olean") for mod in IMPORTS.get(name, ())]
    record = dict(source=sha(unit), version=cmd(lean, "--version").strip(),
                  sinterc=sha(sinterc), imports={str(p.relative_to(init)): sha(p) for p in imports})
    for label in ("olean", "sinter", "lean_c", "leanc", "reference", "native_total"):
        record[label] = []
    extra = ["--entry", "macro_input=newInput", "--entry", "macro_push=appendInput"] if name == "liasolver" else []
    for _ in range(runs):
        for path in (obj, c, native, ref):
            path.unlink(missing_ok=True)
        a, _ = elapsed(lean, "-o", obj, unit)
        b, log = elapsed(sinterc, "compile-olean", *imports, obj, "--target", "all", "--allow-partial",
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
    value, wall, cpu, arena, allocations, reuses, rss = map(int, raw.split())
    return dict(value=value, wall_ns=wall, cpu_ns=cpu, arena=arena,
                allocations=allocations, reuses=reuses, peak_kib=rss)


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
