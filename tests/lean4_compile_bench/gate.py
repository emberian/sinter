# SPDX-License-Identifier: AGPL-3.0-only
"""Time whole processes, check every output byte and retain individual samples."""
import json
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import sys
import time

root = Path("tests/lean4_compile_bench")
phase, destination, *programs = sys.argv[1:]
out = Path(destination).resolve()
mac = platform.system() == "Darwin"
ext = "dylib" if mac else "so"
runs = 7
fixtures = ("primitives", "lia_arithmetic", "structural")
programs = programs or [*fixtures, "rbmap", "rbmap_checkpoint", "rbmap_fbip",
                        "const_fold", "binarytrees.st", "nat_lit", "deriv", "qsort", "unionfind"]
prims = """sub64 sub32 subSize subNat shift32 tdiv tmod ediv emod intLt intLe intEq
emptyArray pushArray setArray swapArray repeatArray sharedSet sharedPush sharedSwap
partialSum implemented div32 mod32 le32 eq32 lt32 shr32 round32 divSize modSize shrSize
intCtor intCalc wideArray signedArray optionCase optionRec""".split()
exports = {"structural": ["bench", "listBench"], "primitives": prims, "lia_arithmetic": ["roundedDiv=Int.roundedDiv","roundedMod=Int.mod'"], "deriv": ["bench", "start"],
           "binarytrees.st": ["make", "check", "sumT"]}
large = bool(os.getenv("TEST_BENCH"))
limit = resource.getrlimit(resource.RLIMIT_STACK)[1]
if not mac:
    resource.setrlimit(resource.RLIMIT_STACK, (limit, limit))


def command(argv):
    p = subprocess.run(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(f"{argv} exited {p.returncode}\n" +
                           (p.stdout + p.stderr).decode(errors="replace")[-2500:])
    return p.stdout


def measure(name, label, action, repetitions=runs):
    samples = []
    for _ in range(repetitions):
        start = time.perf_counter_ns()
        action()
        samples.append(time.perf_counter_ns() - start)
    record = dict(program=name, phase=label, ns=samples,
                  median_ns=statistics.median(samples), test_bench=large,
                  machine=platform.machine(), os=platform.system())
    print(json.dumps(record), flush=True)
    (out / f"{name}.{label}.{platform.machine()}.json").write_text(json.dumps(record)+"\n")


def build(name):
    prefix = Path(os.environ["LEAN_SYSROOT"]) / "bin"
    lean = prefix / "lean"
    src = root / (("liasolver" if name == "lia_arithmetic" else name)+".lean")
    if phase in ("compile", "reference") and name not in fixtures:
        c = out / (name+".c")
        def reference():
            command([lean, f"--c={c}", "-Dcompiler.postponeCompile=false", src])
            command([prefix / "leanc", "-O3", "-DNDEBUG", "-o", out / (name+".ref"), c])
        measure(name, "leanc-build", reference)
    if phase == "reference":
        return
    wrapper = root / "entries" / src.name
    unit = out / (name+".lean")
    unit.write_bytes(src.read_bytes() + b"\n" + (wrapper.read_bytes() if wrapper.exists() else b""))
    obj = out / (name+".olean")
    cli = [Path(".lake/build/bin/sinterc"), "compile-olean", obj]
    prelude = prefix.parent / "lib/lean/Init/Prelude.olean"
    args = ["--out-dir", out, "--name", name]
    if name == "primitives":
        # The host invokes reset and release helpers through dlsym.
        args.append("--full-runtime")
    if name == "unionfind":
        # Resolve the monad operations pulled from Init by the adapter.
        imports = out / "init-imports"
        imports.write_bytes(command([lean, "--run", root.parent / "real_apps_bench" / "Imports.lean"]))
        cli[2:2] = ["--lib-list", imports]
    if name == "structural":
        cli.insert(2, prelude)
    else:
        args.append("--allow-partial")
    for fn in exports.get(name, ["bench"]):
        args.extend(["--entry", fn if "=" in fn else fn+"="+fn])

    def sinter():
        command([lean, "-o", obj, unit])
        command(cli + args)

    measure(name, "sinter-build", sinter, 1 if name in fixtures else runs)
    if name not in fixtures and os.getenv("SINTER_PROFILE"):
        def profile(base, label):
            samples = {}
            for _ in range(runs):
                result = subprocess.run(base + args + ["--profile"], check=True, capture_output=True)
                for line in result.stderr.decode().splitlines():
                    if line.startswith("PROFILE "):
                        _, key, ns, _ = line.split()
                        samples.setdefault(key, []).append(int(ns))
            if any(len(xs) != runs for xs in samples.values()) or "RegAlloc+Emit" not in samples:
                raise RuntimeError("incomplete compiler profile")
            (out / f"{name}.{label}.json").write_text(json.dumps(samples)+"\n")

        measure(name, "sinter-cli", lambda: command(cli + args))
        profile(cli, "profile")
        if name == "qsort":
            extended = cli[:2] + [prelude, obj]
            measure(name, "sinter-prelude", lambda: command(extended + args))
            profile(extended, "profile-prelude")
            command(cli + args)
    if name == "primitives":
        total = cli + ["--entry", "partialSum", "--out-dir", out, "--name", "refuse"]
        p = subprocess.run(total, capture_output=True)
        if p.returncode != 1 or b"bodylessOpaque" not in p.stderr:
            raise RuntimeError("total compilation must refuse the partial fixture")
        command(cli + ["--entry", "implemented", "--out-dir", out, "--name", "total"])
        for stem, value in [("total", "false"), ("primitives", "true")]:
            if (out / f"lib{stem}.metadata").read_text().strip() != "containsPartialDefs="+value:
                raise RuntimeError("incorrect operational classification")


def run(name):
    lib = out / f"lib{name}.{ext}"
    if mac:
        command(["codesign", "-s", "-", "-f", lib])
        command(["codesign", "--verify", "--strict", lib])
    if name in fixtures:
        command([out / "host", lib, name])
        print("PASS", name, flush=True)
        return
    init = root / (name+".lean.init.sh")
    args = command(["bash", "-ec", 'set_stack_size_to_maximum() { :; }; source "$1"; '
                    'printf "%s\\n" "${TEST_ARGS[@]}"', "bench", init]).decode().splitlines()
    if name == "const_fold":
        os.environ["LEAN_STACK_SIZE_KB"] = "4194304"
        # mkExpr 0 1 is Val 1. Both evaluations return one, even when
        # the entire pair can be interned without advancing the heap.
        if command([out / "host", lib, name, "0"]) != b"1 1\n":
            raise RuntimeError("incorrect zero-depth constant fold")
    expected = root / (name+".lean.out.expected")
    oracle = out / (name+(".large" if large else ".test")+".stdout")
    if not mac:
        reference = [out / (name+".ref"), *args]
        actual = command(reference)
        if not large and actual != (expected.read_bytes() if expected.exists() else b""):
            raise RuntimeError("leanc output disagrees with upstream")
        oracle.write_bytes(actual)
    answer = oracle.read_bytes()

    def verify(cmd):
        data = command(cmd)
        if data != answer:
            raise RuntimeError(f"{cmd} output {data[:500]!r}, expected {answer[:500]!r}")

    native = [out / "host", lib, name, *args]
    verify(native + (["check"] if name == "qsort" else []))
    if not mac:
        measure(name, "leanc-run", lambda: verify(reference))
    measure(name, "sinter-run", lambda: verify(native))


failures = []
for program in programs:
    try:
        if phase == "run":
            run(program)
        else:
            build(program)
    except (OSError, RuntimeError) as exc:
        failures.append(program)
        print(f"FAIL {program} {exc}", file=sys.stderr, flush=True)
if failures:
    sys.exit("Failed " + ", ".join(failures))
