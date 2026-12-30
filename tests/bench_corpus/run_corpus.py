#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Build two native libraries per workload and compare fresh-process results."""
import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import resource
import signal
from statistics import median, quantiles
import subprocess
import sys
import time

SRC = Path(__file__).resolve().parent
ROOT = SRC.parents[1]
BACKENDS = ("leanc", "sinter")
LIB = {"leanc": "reference.so", "sinter": "libnative.so"}
# Input sizes are part of the test. Always check both, then time the larger one.
CASES = {
    "nbody": ("scientific", 31, 20000),
    "mandelbrot": ("scientific", 31, 512),
    "spectral_norm": ("scientific", 16, 300),
    "fft_radix2": ("scientific", 6, 15),
    "heapsort_f64": ("arrays", 127, 50000),
    "dijkstra_heap": ("arrays", 101, 10000),
    "sieve_prime": ("arrays", 100, 1000000),
    "tarjan_scc": ("arrays", 127, 30000),
    "json_lexer_sum": ("bytes", 17, 20000),
    "sexpr_parser_eval": ("bytes", 13, 20000),
    "lz77_hash_compress": ("bytes", 521, 500000),
    "base64_crc32": ("bytes", 101, 131071),
    "stlc_bidirectional": ("compiler", 17, 20000),
    "cdcl_dpll_sat": ("compiler", 5, 100),
    "peephole_egraph": ("compiler", 37, 25000),
    "bytecode_vm": ("compiler", 23, 100000),
    "monad_reader_state_except": ("functional", 97, 100000),
    "cps_tree_fold": ("functional", 127, 50000),
    "church_stream_pipeline": ("functional", 113, 250000),
    "persistent_trie": ("functional", 127, 30000),
    "slop_list_concat": ("naive", 41, 1500),
    "slop_multi_pass_list": ("naive", 113, 200000),
    "slop_option_chain": ("naive", 127, 250000),
    "slop_non_tail_tree": ("naive", 7, 17),
}

REALWORLD = {
    "std_hashmap_wordfreq": ("collections", 48, 3500),
    "persistent_rope_undo": ("collections", 128, 6000),
    "bplus_tree_mvcc": ("collections", 32, 600),
    "utf8_json_dom_transform": ("language", 15, 1500),
    "parsec_minilean_ast": ("language", 24, 650),
    "regex_thompson_dfa": ("language", 8, 800),
    "aho_corasick_multipattern": ("language", 32, 8000),
    "bignat_millerrabin_crt": ("wide", 1, 8),
    "bitvec256_keccak_merkle": ("wide", 4, 64),
    "goldilocks_ntt_poly": ("wide", 1, 3),
    "cdcl_vsids_lrat": ("engines", 4, 7),
    "eqsat_egraph_rebuild": ("engines", 8, 150),
    "dep_whnf_nbe_typecheck": ("engines", 5, 500),
    "ssa_regalloc_liveness": ("engines", 3, 75),
    "bvh_raytrace_f64": ("algorithms", 16, 128),
    "myers_diff_patch": ("algorithms", 96, 3000),
    "earley_ambiguous_cfg": ("algorithms", 6, 32),
    "dag_bdd_memo_sharing": ("algorithms", 4, 40),
}
CASES.update(REALWORLD)
DEFAULT_CASES = tuple(CASES)
CASES["typed_frontend"] = ("frontend", 7, 131071)

# compile-olean reads a closed set of inputs. Supply the defining Init
# modules for called library functions in addition to the implicit prelude.
EXTRA_INIT = {
    "json_lexer_sum": ("Data/String/Defs", "Data/ByteArray/Basic", "Data/ByteArray/Bootstrap",
                       "Data/List/Basic", "Data/UInt/BasicAux"),
    "sexpr_parser_eval": ("Data/String/Defs", "Data/ByteArray/Basic", "Data/UInt/BasicAux"),
    "base64_crc32": ("Data/ByteArray/Basic", "Data/UInt/BasicAux"),
    "monad_reader_state_except": ("Control/Id", "Control/State", "Control/Except", "Control/Basic"),
    "slop_list_concat": ("Core", "Data/List/Basic"),
    "slop_multi_pass_list": ("Core", "Data/List/Basic"),
    "slop_option_chain": ("Data/Option/Basic",),
    "typed_frontend": ("Data/Ord/Basic",),
}


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as src:
        for block in iter(lambda: src.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def command(argv, cwd, timeout=120):
    start = time.perf_counter_ns()
    try:
        proc = subprocess.run(argv, cwd=cwd, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"{Path(argv[0]).name} timed out after {timeout}s") from exc
    elapsed = (time.perf_counter_ns() - start) / 1e6
    log = (proc.stdout + proc.stderr).decode(errors="replace").strip()
    if proc.returncode < 0:
        raise RuntimeError(f"{Path(argv[0]).name} {signal.Signals(-proc.returncode).name} {log[-2500:]}")
    if proc.returncode or "PANIC" in log:
        raise RuntimeError(f"{Path(argv[0]).name} exit {proc.returncode}: {log[-2500:]}")
    return elapsed, log


def prepare(unit, work):
    parts = unit.read_text().split("\n-- Split module\n")
    chains = {1: ["Workload"], 2: ["Kernel", "Workload"], 3: ["Core", "Engine", "Workload"]}
    if len(parts) not in chains:
        raise ValueError("expected one to three modules")
    modules = chains[len(parts)]
    for i, (mod, body) in enumerate(zip(modules, parts)):
        if i:
            body = parts[0].splitlines()[0] + "\nimport " + modules[i-1] + "\n" + body
        (work / (mod + ".lean")).write_text(body if body.endswith("\n") else body + "\n")
    return modules


# Ask the pinned Lean for its actual dependency order, including implicit Init.
# Resolve once per set of imports, outside both compilation timers.
@lru_cache(maxsize=None)
def closure(tools, out, roots):
    helper = out / "CorpusImports.lean"
    helper.write_text("""-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map fun s => { module := s.toName }) {}
  for name in env.allImportedModuleNames do
    IO.println (← findOLean name)
""")
    libdir = Path(command([tools / "lean", "--print-libdir"], out)[1]).resolve()
    paths = command([tools / "lean", "--run", helper, *roots], out)[1].splitlines()
    deps = [Path(p).resolve().relative_to(libdir) for p in paths]
    if not deps or any(Path(*r.split(".")).with_suffix(".olean") not in deps for r in roots):
        raise ValueError(f"incomplete import closure for {roots}")
    return libdir, deps


def dependencies(tools, work, modules):
    roots = {"Init"}
    for mod in modules:
        source = (work / (mod + ".lean")).read_text()
        roots.update(re.findall(r"(?m)^import +(Std(?:\.\w+)*)\b", source))
    if work.name not in REALWORLD and roots == {"Init"}:
        return tools.parent / "lib/lean", [
            Path("Init", m + ".olean") for m in ("Prelude", *EXTRA_INIT.get(work.name, ()))]
    return closure(tools, work.parent, tuple(sorted(roots)))


def compile_one(backend, work, modules, tools, sinterc, record):
    native = backend == "sinter"
    lib = work / LIB[backend]
    lib.unlink(missing_ok=True)
    inputs = []
    front = 0
    for mod in modules:
        obj = mod + ".olean"
        output = mod + ".c"
        args = [tools / "lean"]
        if native or mod != modules[-1]:
            (work / obj).unlink(missing_ok=True)
            args += ["-o", obj]
        if not native:
            (work / output).unlink(missing_ok=True)
            args += ["-c", output, "-Dcompiler.postponeCompile=false"]
        ms, _ = command([*args, mod + ".lean"], work)
        front += ms
        inputs.append(obj if native else output)
    if native:
        libdir, deps = dependencies(tools, work, modules)
        record["library_modules"] = [str(p) for p in deps]
        record["init_modules"] = [str(p.with_suffix("").relative_to("Init"))
                                  for p in deps if p.parts[0] == "Init"]
        args = [sinterc, "compile-olean", "--target", "all", *(libdir / p for p in deps),
                *inputs, "--entry", "bench=bench",
                "--allow-partial", "--name", "native", "--out-dir", "."]
    else:
        args = [tools / "leanc", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING", "-fPIC",
                "-shared", *inputs, "-o", lib.name, "-Wl,--no-as-needed", "-lleanshared"]
    record["front_ms"].append(front)
    start = time.perf_counter_ns()
    try:
        post, log = command(args, work)
    except (OSError, RuntimeError):
        record["failed_post_ms"] = (time.perf_counter_ns() - start) / 1e6
        raise
    record["post_ms"].append(post)
    record["total_ms"].append(front + post)
    record["log"] = log
    if native:
        if log.count("CERTIFIED ") != 2 or "NEEDED" in command(["readelf", "-d", lib], work)[1]:
            raise ValueError(f"invalid native artifact: {log}")
        size = re.search(r"x86-64 code (\d+) B", log)
    else:
        size = re.search(r"(?m)^\.text\s+(\d+)", command(["size", "-A", lib], work)[1])
    if not size:
        raise ValueError("missing native code size")
    record.update(code_bytes=int(size[1]), file_bytes=lib.stat().st_size, sha256=sha(lib))


def build(name, work, tools, sinterc, count):
    unit = SRC / (name + ".lean")
    modules = prepare(unit, work)
    data = dict(source=sha(unit), modules=modules, errors=[])
    for key in BACKENDS:
        data[key] = dict(front_ms=[], post_ms=[], total_ms=[])
    for i in range(count):
        for key in BACKENDS[::(-1 if i % 2 else 1)]:
            record = data[key]
            if "error" in record:
                continue
            try:
                compile_one(key, work, modules, tools, sinterc, record)
            except (OSError, RuntimeError, ValueError) as exc:
                record["error"] = str(exc)
                data["errors"].append(f"{key} build: {exc}")
    if data["source"] != sha(unit):
        raise ValueError("source changed during build")
    return data


def invoke(work, key, n, timeout):
    _, line = command([work.parent / "host", work / LIB[key], key, str(n)], work, timeout)
    digest, ns, rss, arena, allocs, reuses = line.split()
    if not re.fullmatch("[0-9a-f]{16}", digest) or int(ns) <= 0:
        raise ValueError(f"invalid host output {line}")
    sample = dict(digest=digest, ns=int(ns), peak_rss_kb=int(rss))
    if key == "sinter":
        sample.update(arena0_bytes=int(arena), allocations=int(allocs), reuses=int(reuses))
    return sample


def execute(name, work, row, samples, timeout):
    if sha(SRC / (name + ".lean")) != row["source"]:
        raise ValueError("source changed since build")
    keys = []
    for key in BACKENDS:
        record = row[key]
        if "error" in record:
            continue
        if sha(work / LIB[key]) != record["sha256"]:
            raise ValueError(f"{key} binary changed since build")
        keys.append(key)
        record.update(preflight=[], runs=[])
    _, small, full = CASES[name]
    expected = json.loads((SRC / "expected.json").read_text())[name]
    if any(expected[str(n)] == "0000000000000000" for n in (small, full)):
        raise ValueError("zero is reserved for failed workload checks")
    oracle = None
    for i, n in enumerate([small, full] + [full]*samples):
        preflight = i < 2
        order = keys[:] if preflight or i % 2 == 0 else keys[::-1]
        pair = {}
        for key in order:
            try:
                result = invoke(work, key, n, timeout)
                row[key]["preflight" if preflight else "runs"].append(result)
                pair[key] = result["digest"]
            except (OSError, RuntimeError, ValueError) as exc:
                row["errors"].append(f"{key} input {n} pair {i}: {exc}")
        if "leanc" not in pair:
            return
        if preflight:
            oracle = pair["leanc"]
            if oracle != expected[str(n)]:
                row["errors"].append(f"leanc input {n}: {oracle} != frozen {expected[str(n)]}")
                return
        if pair["leanc"] != oracle:
            row["errors"].append(f"mismatch input {n} pair {i}: {pair}, expected {oracle}")
            return
        if "sinter" in keys and pair.get("sinter") != oracle:
            if "sinter" in pair:
                row["errors"].append(f"mismatch input {n} pair {i}: {pair}, expected {oracle}")
            keys.remove("sinter")
        if i == 1:
            row["digest"] = oracle
    for key in keys:
        record = row[key]
        runs = record["runs"]
        times = [r["ns"]/1e6 for r in runs]
        q = quantiles(times, n=4, method="inclusive") if samples > 1 else None
        record.update(median_ms=median(times), iqr_ms=q[2]-q[0] if q else None,
                      peak_rss_kb=max(r["peak_rss_kb"] for r in runs))
        if key == "sinter":
            for field in ("arena0_bytes", "allocations", "reuses"):
                record[field] = median(r[field] for r in runs)
    if not row["errors"] and len(keys) == 2:
        row["ratio"] = row["sinter"]["median_ms"]/row["leanc"]["median_ms"]
        row["verified"] = True


def formatted(value):
    if isinstance(value, list):
        value = median(value) if value else None
    if value is None:
        return "—"
    return f"{value:.3f}" if isinstance(value, float) else str(value)


def markdown(report):
    lines = ["# Lean benchmark corpus", "",
             "Paired columns show leanc / Sinter. Times are in ms. Ratio is Sinter / leanc.",
             "Post starts at C / olean. Total includes source processing. RSS is peak KiB.", "",
             "| Workload | Status | Post | Total | Code B | Runtime | IQR | Ratio | RSS | Allocs | Reuses | Digest |",
             "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    issues = []
    for name, row in report["rows"].items():
        def pair(field):
            return " / ".join(formatted(row.get(k, {}).get(field)) for k in BACKENDS)
        s = row.get("sinter", {})
        cells = [name, row["status"], pair("post_ms"), pair("total_ms"), pair("code_bytes"),
                 pair("median_ms"), pair("iqr_ms"), formatted(row.get("ratio")), pair("peak_rss_kb"),
                 formatted(s.get("allocations")), formatted(s.get("reuses")), row.get("digest", "—")]
        lines.append("| " + " | ".join(cells) + " |")
        for error in row["errors"]:
            issues.append(f"* {name} — " + " ".join(error.split())[:500])
    if issues:
        lines += ["", "## Diagnostics", "", *issues]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="workload stems (default all 42)")
    parser.add_argument("--phase", choices=("all", "build", "run"), default="all")
    parser.add_argument("--out", type=Path, default=ROOT / "build/bench_corpus")
    parser.add_argument("--sinterc", type=Path, help="use an existing compiler instead of building it")
    parser.add_argument("--samples", type=int, default=7)
    parser.add_argument("--build-samples", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=120, help="seconds per execution")
    parser.add_argument("--quiet-pin", type=int, metavar="CPU", help="pin runner and children, suppress progress")
    args = parser.parse_args()
    names = args.names or list(DEFAULT_CASES)
    if set(names) - CASES.keys() or len(set(names)) != len(names):
        parser.error("unknown or duplicate workload")
    if min(args.samples, args.build_samples, args.timeout) < 1:
        parser.error("counts and timeout must be positive")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("requires Linux x86-64")
    if args.quiet_pin is not None:
        if args.quiet_pin not in os.sched_getaffinity(0):
            parser.error("CPU outside allowed affinity")
        os.sched_setaffinity(0, {args.quiet_pin})
    limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
    resource.setrlimit(resource.RLIMIT_STACK, (limit, limit))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    default = Path.home() / ".elan/toolchains" / toolchain.replace("/", "--").replace(":", "---")
    prefix = Path(os.getenv("LEAN_SYSROOT", default)).resolve()
    os.environ["LEAN_NUM_THREADS"] = "2"
    sinterc = args.sinterc.resolve() if args.sinterc else ROOT / ".lake/build/bin/sinterc"
    tools = prefix / "bin"
    if args.phase != "run":
        if not args.sinterc:
            command(["lake", "build", "sinterc"], ROOT, timeout=3600)
        version = command([tools / "lean", "--version"], ROOT)[1]
        if "version 4.37.1," not in version:
            parser.error(f"unexpected Lean version {version}")
        command(["cc", "-O2", "-DNDEBUG", "-Wall", "-Werror", "-isystem", prefix / "include",
                 SRC / "host.c", "-ldl", "-o", out / "host"], ROOT)
        meta = dict(version=version, sinterc=sha(sinterc), host=sha(out / "host"),
                    host_source=sha(SRC / "host.c"), build_samples=args.build_samples)
    os.environ["LEAN_PATH"] = "."
    os.environ["LD_LIBRARY_PATH"] = os.pathsep.join(filter(None, (
        str(prefix / "lib/lean"), os.getenv("LD_LIBRARY_PATH"))))
    model = next((s.split(":", 1)[1].strip() for s in Path("/proc/cpuinfo").read_text().splitlines()
                  if s.startswith("model name")), platform.machine())
    report = dict(phase=args.phase, samples=args.samples, cpu=args.quiet_pin, cpu_model=model,
                  timeout_s=args.timeout, lean_threads=2, runner=sha(Path(__file__)), rows={})
    failed = False
    for name in names:
        work = out / name
        work.mkdir(exist_ok=True)
        manifest = work / "build.json"
        row = {"errors": []}
        try:
            if args.phase != "run":
                manifest.unlink(missing_ok=True)
                row = build(name, work, tools, sinterc, args.build_samples)
                row["build"] = meta
                manifest.write_text(json.dumps(row, indent=2) + "\n")
            else:
                row = json.loads(manifest.read_text())
                if sha(out / "host") != row["build"]["host"] or sha(SRC / "host.c") != row["build"]["host_source"]:
                    raise ValueError("host changed since build")
            if args.phase != "build":
                execute(name, work, row, args.samples, args.timeout)
        except (OSError, ValueError, KeyError) as exc:
            row["errors"].append(str(exc))
        category, small, full = CASES[name]
        status = "BUILT" if args.phase == "build" else "PASS" if row.get("verified") else "FAIL"
        if row["errors"]:
            status = "FAIL"
        elif row.get("ratio", 0) > 3:
            status = "SLOW"
        failed |= status == "FAIL"
        row.update(status=status, category=category, small=small, input=full)
        report["rows"][name] = row
        if args.quiet_pin is None:
            print(name, status, formatted(row.get("ratio")), *row["errors"], flush=True)
        for ext, data in (("json", json.dumps(report, indent=2) + "\n"), ("md", markdown(report))):
            path = out / f"results.{ext}"
            tmp = path.with_suffix(".tmp")
            tmp.write_text(data)
            tmp.replace(path)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
