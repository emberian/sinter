# SPDX-License-Identifier: AGPL-3.0-only
"""Compare installed Lake toolchains on pinned Community Zoo slices.

Use community_zoo.py --list or --pack for the input layout. Pass each toolchain
root, not an elan alias. Timings include elaboration and executable publication.
Run with the same thread count and external dependencies for each toolchain.
"""

import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import time

import community_zoo as zoo


def project(root, name):
    checkout = zoo.checkout(root, name)
    if zoo.revision(checkout) != zoo.REFERENCES[name][1]:
        raise ValueError(f"{name} does not match the pinned revision")
    files = {module + ".lean": (checkout / source).read_bytes()
             for module, source in zoo.sources(name).items()}
    files["Driver.lean"] = (zoo.DRIVER % zoo.CASES[name][2].strip("\n")).encode()
    libraries = dict.fromkeys(Path(f).parts[0].removesuffix(".lean") for f in files)
    config = ('name = "bench"\nmoreLeancArgs = ["-O3", "-DNDEBUG"]\n'
              'defaultTargets = ["bench"]\n')
    for lib in libraries:
        config += f'[[lean_lib]]\nname = "{lib}"\n'
    config += '[[lean_exe]]\nname = "bench"\nroot = "Main"\n'
    files["lakefile.toml"] = config.encode()
    files["Main.lean"] = zoo.MAIN.encode()
    return files


def build(root, lake, env):
    exe = root / ".lake/build/bin/bench"
    previous = exe.stat() if exe.exists() else None
    start = time.monotonic_ns()
    proc = subprocess.run([lake, "-v", "build"], cwd=root, env=env,
                          capture_output=True, text=True, timeout=180)
    ms = (time.monotonic_ns() - start) / 1e6
    log = proc.stdout + proc.stderr
    if proc.returncode or "PANIC" in log:
        raise RuntimeError(log[-4000:])
    # Lake replays verbose compiler output even on a trace hit.
    if previous and previous.st_mtime_ns == exe.stat().st_mtime_ns and "Built " not in log:
        route = "current"
    elif "falling back to leanc" in log:
        route = "leanc fallback"
    elif "link-mods (" in log:
        route = "link-mods"
    elif "compile-olean (" in log:
        route = "compile-olean"
    else:
        route = "other build"
    return round(ms, 3), route


def observe(root):
    lib = root / ".lake/build/lib/lean"
    modules = {str(p.relative_to(lib)): zoo.digest(p) for p in lib.rglob("*.olean*")
               if p.suffix in {".olean", ".server", ".private"}}
    if "Main.olean" not in modules:
        raise RuntimeError("missing Main.olean")
    exe = root / ".lake/build/bin/bench"
    outputs = [int(subprocess.check_output([exe, str(k)], cwd=root, timeout=15))
               for k in (0, 37, 1024)]
    return modules, outputs


def compare(args, name, tools, env):
    files = project(args.sources, name)
    timings = {step: {tool: [] for tool in tools} for step in ("clean", "current", "edit")}
    for pair in range(args.pairs):
        reference = {}
        for tool in list(tools)[::1 if pair % 2 == 0 else -1]:
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                for path, data in files.items():
                    (root / path).parent.mkdir(parents=True, exist_ok=True)
                    (root / path).write_bytes(data)
                for step in timings:
                    if step == "edit":
                        # A stale executable must fail even if both compilers reuse it.
                        (root / "Main.lean").write_text(
                            'import Driver\n\ndef main (args : List String) : IO Unit := do\n'
                            '  IO.println (zooBench ((args.headD "0").toNat!) + 1)\n')
                    for _ in range(3 if step == "current" else 1):
                        ms, route = build(root, tools[tool], env)
                        if step == "current" and route != "current":
                            raise RuntimeError(f"{name} unexpected rebuild via {route}")
                        timings[step][tool].append(ms)
                        print(json.dumps(dict(project=name, pair=pair, tool=tool, step=step,
                                              ms=ms, route=route)), flush=True)
                    result = observe(root)
                    if reference.setdefault(step, result) != result:
                        raise RuntimeError(f"{name} {step} module bytes or output differ")
                    if step == "current" and result != reference["clean"]:
                        raise RuntimeError(f"{name} current build changed its outputs")
                    if step == "edit" and result[1] != [x + 1 for x in reference["clean"][1]]:
                        raise RuntimeError(f"{name} edit did not change the result as expected")
    for step, measurements in timings.items():
        medians = {k: statistics.median(v) for k, v in measurements.items()}
        print(json.dumps(dict(project=name, step=step, median_ms=medians,
                              speedup=medians["stock"] / medians["sinter"])), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "sinter", "sources"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--pairs", type=int, default=3)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("projects", nargs="*", default=["lasm", "mojo-grimoire", "theseus"])
    args = parser.parse_args()
    if min(args.pairs, args.threads) < 1 or set(args.projects) - zoo.CASES.keys():
        parser.error("use positive counts and known Zoo projects")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_", "SINTER_"))}
    env["LEAN_NUM_THREADS"] = str(args.threads)
    tools = {name: getattr(args, name).resolve() / "bin/lake" for name in ("stock", "sinter")}
    for name in args.projects:
        compare(args, name, tools, env)


if __name__ == "__main__":
    main()
