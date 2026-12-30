# SPDX-License-Identifier: AGPL-3.0-only
"""Build and compare standalone Linux programs, preserving partial results."""
import argparse
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import select
import shutil
from statistics import median, quantiles
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import time

from fixtures import make_inputs, require, validate

ROOT = Path(__file__).resolve().parent
APPS = {
    "jsonl_log_analytics": [],
    "huffman_lz_archiver": ["Huffman"],
    "dimacs_cdcl_lrat_cli": ["CnfIo", "Solver"],
    "csv_relational_join": [],
    "markdown_to_html_toc": [],
    "pidigits_bignat_spigot": [],
    "fannkuch_redux_perm": [],
    "fasta_knucleotide": [],
    "ir_pathology_linter": ["IrAst", "Analysis"],
    "merkle_cas_pack": ["Sha256"],
}
BACKENDS = ("lean", "sinter")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def hashes(paths):
    return {p.name: digest(p.read_bytes()) for p in paths}


def sources(name):
    return [ROOT / name / (unit+".lean") for unit in APPS[name]+["Main"]]


def command(argv, **kwargs):
    p = sp.run(argv, capture_output=True, text=True, timeout=240, **kwargs)
    log = p.stdout+p.stderr
    if p.returncode or "PANIC" in log:
        raise RuntimeError(f"{Path(argv[0]).name} exited {p.returncode}\n{log}")
    return log


@lru_cache(None)
def dependencies(imports):
    paths = command(["lean", "--run", ROOT / "Imports.lean", *imports]).splitlines()
    require(paths and paths[0].endswith("/Init/Prelude.olean"), "missing Prelude")
    require(all(Path(p).is_file() for p in paths), "invalid import closure")
    return paths


def library_roots(units):
    local = {p.stem for p in units}
    imports = {m for p in units for m in re.findall(r"^import (\S+)", p.read_text(), re.M)}
    return tuple(sorted(imports-local))


def check_static(exe):
    env = dict(os.environ, LC_ALL="C")
    ldd = sp.run(["ldd", exe], env=env, text=True, capture_output=True)
    output = (ldd.stdout+ldd.stderr).strip()
    require(output in ("not a dynamic executable", "statically linked"), output)
    require("NEEDED" not in command(["readelf", "-dW", exe], env=env), "dynamic dependency")
    ph = command(["readelf", "-lW", exe], env=env)
    require("INTERP" not in ph and "DYNAMIC" not in ph, "dynamic ELF segment")
    return output


def build_one(name, backend, directory, opts, record):
    units = sources(name)
    sinter = backend == "sinter"
    deps = dependencies(library_roots(units)) if sinter else []
    if sinter:
        record["library_oleans"] = len(deps)
        record["compiler_sha256"] = digest(opts.sinterc.read_bytes())
    exe = directory / ("app_"+backend)
    exe.unlink(missing_ok=True)
    with TemporaryDirectory(dir=directory) as temp:
        tmp = Path(temp)
        env = dict(os.environ, LEAN_PATH=temp)
        objects = [tmp / p.with_suffix(".olean").name for p in units]
        generated = [tmp / p.with_suffix(".c").name for p in units]
        commands = []
        for src, obj, c in zip(units, objects, generated):
            args = ["lean", "-R", src.parent]
            if sinter or src.stem != "Main":
                args.extend(["-o", obj])
            if not sinter:
                args.extend(["-c", c, "-Dcompiler.postponeCompile=false"])
            commands.append([*args, src])
        if sinter:
            link = [opts.sinterc, "compile-olean", *deps, *objects,
                    "--entry", "main", "--allow-partial", "--exe", "--verify", "-o", exe]
        else:
            link = ["leanc", "-O3", "-DNDEBUG", "-o", exe, *generated]
        sample = {}
        record["build"].append(sample)
        start = time.perf_counter_ns()
        for args in commands:
            command(args, env=env)
        middle = time.perf_counter_ns()
        sample["frontend_ms"] = (middle-start)/1e6
        try:
            record["log"] = command(link, env=env)
        finally:
            end = time.perf_counter_ns()
            sample["backend_ms"] = (end-middle)/1e6
            sample["total_ms"] = (end-start)/1e6
        require(os.access(exe, os.X_OK), "missing executable")
        if sinter:
            record["ldd"] = check_static(exe)
        record["bytes"] = exe.stat().st_size
        record["sha256"] = digest(exe.read_bytes())


def attempt(record, key, action, verbose):
    try:
        action()
    except Exception as exc:
        record[key] = str(exc)
        if verbose:
            print(key, str(exc)[:1500], flush=True)


def build(name, directory, opts):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "manifest.json").unlink(missing_ok=True)
    data = {"source": hashes(sources(name)), "version": command(["lean", "--version"]).strip(),
            "build_cpu": opts.quiet_pin}
    for k in BACKENDS:
        data[k] = {"build": []}
    for i in range(opts.build_samples):
        for k in BACKENDS[::(-1 if i%2 else 1)]:
            record = data[k]
            if "build_error" not in record:
                attempt(record, "build_error", lambda: build_one(name, k, directory, opts, record),
                        opts.quiet_pin is None)
    require(data["source"] == hashes(sources(name)), "source changed during measurement")
    (directory / "manifest.json").write_text(json.dumps(data, indent=2)+"\n")
    return data


def process(exe, args, cwd, timeout):
    # pidfd readiness wakes the waiter immediately on exit. Reading /proc
    # does not rely on the inherited high water mark of a forked Python VM.
    with (cwd / ".stdout").open("wb") as out, (cwd / ".stderr").open("wb") as err:
        peak = 0
        start = time.perf_counter_ns()
        with sp.Popen([exe, *args], cwd=cwd, stdout=out, stderr=err) as child:
            fd = os.pidfd_open(child.pid)
            status = Path(f"/proc/{child.pid}/status")
            try:
                while True:
                    try:
                        snapshot = status.read_bytes()
                        # With fork, the PID can still refer to a copy of the
                        # Python runner during the first read. Inspect name
                        # and memory in the same procfs snapshot.
                        match = re.search(rb"VmHWM:\s+(\d+)", snapshot)
                        if match and snapshot.splitlines()[0].split()[1] == exe.name.encode():
                            peak = max(peak, int(match[1]))
                    except (FileNotFoundError, ProcessLookupError):
                        pass
                    if select.select([fd], [], [], 0.001 if peak else 0.00005)[0]:
                        break
                    if time.perf_counter_ns()-start > timeout*1e9:
                        raise TimeoutError(f"process exceeded {timeout}s")
                _, status_code, usage = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(status_code)
                elapsed = time.perf_counter_ns()-start
            finally:
                os.close(fd)
                if child.returncode is None:
                    child.kill()
    stdout = (cwd / ".stdout").read_bytes()
    stderr = (cwd / ".stderr").read_bytes()
    return dict(ms=elapsed/1e6, vmhwm_kib=peak, wait4_kib=usage.ru_maxrss,
                exit=child.returncode, stdout_sha256=digest(stdout),
                stderr=stderr.decode(errors="replace")), stdout


def run(name, directory, opts):
    data = json.loads((directory / "manifest.json").read_text())
    require(data["source"] == hashes(sources(name)), "stale executable")
    with TemporaryDirectory() as scratch:
        root = Path(scratch)
        inputs = root / "inputs"
        inputs.mkdir()
        args, outputs = make_inputs(name, inputs)
        data["args"] = args
        data["inputs"] = {str(p.relative_to(inputs)): digest(p.read_bytes())
                          for p in sorted(inputs.rglob("*")) if p.is_file()}
        oracle = None
        for k in BACKENDS:
            data[k]["runs"] = []
            if "build_error" not in data[k]:
                exe = directory / ("app_"+k)
                require(data[k]["sha256"] == digest(exe.read_bytes()), f"changed {k} ELF")
        for i in range(opts.samples):
            for k in BACKENDS[::(-1 if i%2 else 1)]:
                rec = data[k]
                if "build_error" in rec or "run_error" in rec:
                    continue
                exe = directory / ("app_"+k)
                with TemporaryDirectory(dir=root) as folder:
                    cwd = Path(folder)
                    shutil.copytree(inputs, cwd, dirs_exist_ok=True)
                    try:
                        sample, stdout = process(exe, args, cwd, opts.timeout)
                        rec["runs"].append(sample)
                        require(sample["exit"] == 0 and "PANIC" not in sample["stderr"],
                                f"exit {sample['exit']} {sample['stderr']}")
                        files = {p: (cwd / p).read_bytes() for p in outputs}
                        sample["outputs"] = {p: digest(b) for p, b in files.items()}
                        actual = sample["exit"], stdout, files
                        if oracle is None:
                            validate(name, cwd, stdout)
                            oracle = actual
                        else:
                            require(actual == oracle, f"{k} stdout, exit or output file mismatch")
                        require(sample["vmhwm_kib"] > 0, "no VmHWM reading")
                    except Exception as exc:
                        rec["run_error"] = str(exc)
                        if opts.quiet_pin is None:
                            print(k, "run_error", str(exc)[:1500], flush=True)
    return data


def summarize(record):
    if "build_error" not in record:
        for key in ("total_ms", "backend_ms", "frontend_ms"):
            record[key] = median(s[key] for s in record["build"])
    samples = record.get("runs")
    if samples and "run_error" not in record:
        times = [s["ms"] for s in samples]
        if len(times) > 1:
            q = quantiles(times, method="inclusive")
            record["iqr_ms"] = q[2]-q[0]
        record.update(runtime_ms=median(times),
                      peak_kib=max(s["vmhwm_kib"] for s in samples))


def save(out, results):
    rows = ["# Standalone process measurements", "",
            "| Application | Backend | Status | Build ms | Backend ms | ELF bytes | "
            "Wall ms | IQR ms | Peak KiB | S/L | stdout SHA-256 |",
            "|---|---|---|---:|---:|---:|---:|---:|---:|---:|---|"]
    errors = []
    for name, data in results.items():
        for k in BACKENDS:
            rec = data.get(k, {})
            err = data.get("error") or rec.get("build_error") or rec.get("run_error")
            if err:
                errors.append(f"### {name} / {k}\n\n~~~text\n{err}\n~~~\n")
            cols = [name, k, "FAIL" if err else "OK"]
            for key in ("total_ms", "backend_ms", "bytes", "runtime_ms", "iqr_ms", "peak_kib"):
                v = rec.get(key, "—")
                cols.append(f"{v:.3f}" if isinstance(v, float) else str(v))
            ratio = data.get("runtime_ratio") if k == "sinter" else None
            cols.append(f"{ratio:.2f}" if ratio is not None else "—")
            cols.append(rec["runs"][0]["stdout_sha256"] if rec.get("runs") else "—")
            rows.append("| "+" | ".join(cols)+" |")
    (out / "results.json").write_text(json.dumps(results, indent=2)+"\n")
    (out / "results.md").write_text("\n".join(rows+[""]+errors)+"\n")
    return bool(errors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sinterc", type=Path, default=Path(".lake/build/bin/sinterc"))
    parser.add_argument("--out", type=Path, default=Path("build/real_apps"))
    parser.add_argument("--phase", choices=["build", "run"])
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--build-samples", type=int, default=3)
    parser.add_argument("--quiet-pin", type=int, metavar="CPU")
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("apps", nargs="*")
    opts = parser.parse_args()
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        parser.error("Linux x86-64 required")
    if min(opts.build_samples, opts.samples, opts.timeout) < 1:
        parser.error("positive counts and timeout required")
    if set(opts.apps)-APPS.keys():
        parser.error("unknown application")
    if opts.quiet_pin is not None:
        os.sched_setaffinity(0, {opts.quiet_pin})
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    opts.sinterc = opts.sinterc.resolve()
    out = opts.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    results = {}
    for name in opts.apps or APPS:
        if opts.quiet_pin is None:
            print(name, flush=True)
        directory = out / name
        try:
            if opts.phase != "run":
                data = build(name, directory, opts)
            if opts.phase != "build":
                data = run(name, directory, opts)
            data["cpu"] = opts.quiet_pin
            for k in BACKENDS:
                summarize(data[k])
            if all("runtime_ms" in data[k] for k in BACKENDS):
                data["runtime_ratio"] = data["sinter"]["runtime_ms"]/data["lean"]["runtime_ms"]
            results[name] = data
        except Exception as exc:
            results[name] = {"error": str(exc)}
            if opts.quiet_pin is None:
                print("FAIL", name, exc, flush=True)
        failed = save(out, results)
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
