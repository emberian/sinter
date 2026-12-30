# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise sinterc on Linux x86-64. Pass the compiler and both fixture files."""
import ctypes
from pathlib import Path
import random
import statistics
import subprocess
import sys
import tempfile
import time

compiler, inputs, bad_rule = sys.argv[1:]
cases = {
    "keep": lambda x: x,
    "double": lambda x: x * 2,
    "quadruple": lambda x: x * 4,
    "next": lambda x: x + 1,
    "add": lambda x, y: x + y,
    "diff": lambda x, y: x - y,
    "product": lambda x, y: (x * y) & ((1 << 63) - 1),
    "band": lambda x, y: x & y,
    "bor": lambda x, y: x | y,
    "bxor": lambda x, y: x ^ y,
    "choose": lambda c, x, y: x if c != 0 else y,
    "branch": lambda c, x, y: x if c != 0 else y,
    "counted": lambda seed, n: seed + n,
    "sum3": lambda x, y, z: x + y + z,
    "addTwice": lambda x, y: x + 2 * y,
    "countFrom": lambda seed, n: seed + n,
    "countInline": lambda seed, n: seed + n,
}
random_words = random.Random(68291)


def compile_one(output, entry, mode, source=inputs, *extra):
    args = [compiler, "compile-olean", source, mode, "--entry",
            "sinter_entry=" + entry, "--out-dir", str(output), *extra]
    start = time.perf_counter_ns()
    result = subprocess.run(args, capture_output=True, text=True)
    return result, time.perf_counter_ns() - start


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def exercise(out, name, fn):
    result, _ = compile_one(out, "UpfrontFixture." + name, "--verified")
    require(result.returncode == 0, result.stderr)
    require((out / "libsinter_out.dylib").read_bytes()[:4] == bytes.fromhex("cffaedfe"), name)
    metadata = (out / "libsinter_out.metadata").read_text()
    n = fn.__code__.co_argcount
    require(f"arity={n}\n" in metadata and "containsPartialDefs=false" in metadata, metadata)
    f = ctypes.CDLL(str(out / "libsinter_out.so")).sinter_entry
    f.argtypes = [ctypes.c_void_p] + n * [ctypes.c_uint64]
    f.restype = ctypes.c_uint64
    samples = [[0] * n, [1] * n, [(1 << 61) - 1] * n]
    samples.extend([[random_words.randrange(1 << 60) for _ in range(n)] for _ in range(1000)])
    # The recursor now executes one backedge per successor. Keep the
    # random seeds full width and the iteration budgets executable.
    if name in ("countFrom", "countInline", "counted"):
        for args in samples:
            args[1] %= 4096
    for args in samples:
        if name == "diff":
            args.sort(reverse=True)
        expected = 2 * fn(*args) + 1
        actual = f(None, *(2 * v + 1 for v in args))
        require(expected == actual, (name, args, expected, actual))
    print("PASS", name, len(samples), "x86-64 calls")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    for name, fn in cases.items():
        exercise(root / name, name, fn)

    for i, (entry, src, needle, flags) in enumerate([
        ("UpfrontFixture.forever", inputs, "opaqueDecl", []),
        ("UpfrontBad.slow", bad_rule, "stripped @[csimp]", []),
        ("UpfrontFixture.quotient", inputs, "unknown", []),
        ("UpfrontFixture.forever", inputs, "--allow-partial", ["--allow-partial"]),
    ]):
        out = root / f"bad{i}"
        r, _ = compile_one(out, entry, "--verified", src, *flags)
        require(r.returncode in (1, 2) and needle in r.stderr, (r.stderr, r.returncode))
        require(not out.exists(), "refusal produced artifacts")
        print("REFUSED", entry, needle)

    # Alternate order and take whole-process times, including file IO.
    for name in cases:
        times = {"--verified": [], "--no-runtime": []}
        entry = "UpfrontFixture." + name
        baseline, _ = compile_one(root / "bench", entry, "--no-runtime")
        if baseline.returncode:
            print("NO_BASELINE", name, baseline.stderr[:160])
            continue
        for i in range(24):
            for mode in (list(times) if i % 2 else list(reversed(times))):
                r, elapsed = compile_one(root / "bench", entry, mode)
                require(r.returncode == 0, r.stderr)
                if i >= 4:
                    times[mode].append(elapsed)
        print("CLI_MEDIAN_NS", name, *(int(statistics.median(v)) for v in times.values()))
