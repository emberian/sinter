# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise sinterc on Linux x86-64. Pass the compiler and both fixture files."""
import ctypes
from pathlib import Path
import random
import subprocess
import sys
import tempfile

compiler, inputs, bad_rule = sys.argv[1:]
cases = {
    "mix": lambda x, y, z, w: (x + y) ^ (z - w),
    "quotient": lambda x, y: x // y,
    "keep": lambda x: x,
    "double": lambda x: x * 2,
    "quadruple": lambda x: x * 4,
    "next": lambda x: x + 1,
    "add": lambda x, y: x + y,
    "diff": lambda x, y: x - y,
    "product": lambda x, y: (x * y) & ((1 << 64) - 1),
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


def compile_one(output, entry, source=inputs, *extra):
    symbol = "l_" + entry.replace(".", "_") if "--plugin" in extra else "sinter_entry"
    args = [compiler, "compile-olean", source, "--entry",
            symbol + "=" + entry, "--out-dir", str(output), *extra]
    return subprocess.run(args, capture_output=True, text=True)


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def exercise(out, name, fn):
    # Exercise ordinary emission directly as well as linked libraries.
    flags = ["--sandbox-heap", "--fresh-runtime", "--profile"] if name in ("mix", "quotient") else []
    result = compile_one(out, "UpfrontFixture." + name, inputs, *flags)
    require(result.returncode == 0, result.stderr)
    require((out / "libsinter_out.dylib").read_bytes()[:4] == bytes.fromhex("cffaedfe"), name)
    if flags:
        for target in ("X64", "Arm64"):
            require("backend.emit" + target in result.stderr, result.stderr)
            require("backend.check" + target not in result.stderr, result.stderr)
    metadata = (out / "libsinter_out.metadata").read_text()
    n = fn.__code__.co_argcount
    require("containsPartialDefs=false" in metadata, metadata)
    f = ctypes.CDLL(str(out / "libsinter_out.so")).sinter_entry
    f.argtypes = [ctypes.c_void_p] + n * [ctypes.c_uint64]
    f.restype = ctypes.c_uint64
    heap = ctypes.create_string_buffer((1 << 20) + 16)
    work = ctypes.create_string_buffer((1 << 16) + 16)
    word = ctypes.c_uint64
    views = (word * 8)(ctypes.addressof(heap), (1 << 20) - 1, 1 << 20, 0,
                       ctypes.addressof(work), (1 << 16) - 1, 1 << 16, 0)
    word.from_buffer(heap, 0).value = 128
    word.from_buffer(heap, 8).value = 1 << 20
    samples = [[0] * n, [1] * n, [(1 << 61) - 1] * n]
    limit = 1 << (64 if name in ("mix", "quotient", "product", "diff") else 60)
    samples.extend([[random_words.randrange(limit) for _ in range(n)] for _ in range(1000)])
    # The recursor now executes one backedge per successor. Keep the
    # random seeds full width and the iteration budgets executable.
    if name in ("countFrom", "countInline", "counted"):
        for args in samples:
            args[1] %= 4096
    for args in samples:
        if name == "diff":
            args.sort(reverse=True)
        if name == "quotient":
            args[1] = max(1, args[1])
        # Nat crosses this ABI as a tagged word. UInt64 is unboxed.
        nat = name in ("next", "countFrom", "countInline", "counted")
        raw = [(2 * v + 1 if nat or (i == 0 and name in ("choose", "branch")) else v)
               for i, v in enumerate(args)]
        expected = fn(*args) % (1 << 64)
        if nat:
            expected = expected * 2 + 1
        actual = f(views, *raw)
        require(expected == actual, (name, args, expected, actual))
    print("PASS", name, len(samples), "x86-64 calls")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    for name, fn in cases.items():
        exercise(root / name, name, fn)

    for i, (entry, src, needle, flags) in enumerate([
        ("UpfrontFixture.forever", inputs, "bodylessOpaque", []),
        ("UpfrontFixture.missing", inputs, "unknownConstant", []),
        ("UpfrontBad.slow", bad_rule, "unsupportedABI", ["--plugin"]),
    ]):
        out = root / f"bad{i}"
        r = compile_one(out, entry, src, *flags)
        require(r.returncode in (1, 2) and needle in r.stderr, (r.stderr, r.returncode))
        require(not out.exists(), "refusal produced artifacts")
        print("REFUSED", entry, needle)
