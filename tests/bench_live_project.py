#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compare backends on the same Lake-built import closure, excluding elaboration."""
import argparse
import gzip
import json
import zlib
from pathlib import Path
import struct
import subprocess as sp
import tempfile
import time

from live_daemon import Client, report


def fixture(name):
    if name == "raster":
        def bits(value):
            return struct.unpack("<Q", struct.pack("<d", value))[0]

        def frame(*calls):
            path = [[op, *map(bits, args)] for op, *args in calls]
            return json.dumps(dict(width=12, height=8, path=path), separators=(",", ":"))
        frames = [
            frame(),
            frame(("fillRect", 1, 2, 7, 3), ("getImageData",)),
            frame(("fillRect", 0, 0, 12, 8), ("clearRect", 2, 1, 6, 5), ("getImageData",)),
            frame(("M", 1, 1), ("L", 10, 2), ("L", 4, 7), ("Z",), ("fill",), ("getImageData",)),
        ]
        return ("\n".join(frames) + "\n").encode()
    if name == "numbers":
        return b"""add 0000000000000000 0000000000000000
add 3ff0000000000000 0000000000000000
add 3ff0000000000000 3ff0000000000000
add 3ff0000000000000 4000000000000000
lt 3ff0000000000000 4000000000000000
lt 0000000000000000 4000000000000000
lt 4000000000000000 3ff0000000000000
sub 4000000000000000 3ff0000000000000
mul 4000000000000000 4008000000000000
mul 3ff8000000000000 4008000000000000
div 4008000000000000 4000000000000000
div 3ff0000000000000 4000000000000000
pow 4000000000000000 4008000000000000
round 12345678901234567890 -5
digits 3fb999999999999a
"""
    requests = []
    for data in [b"hello", b"abracadabra" * 100, b"", bytes(range(256))]:
        compressed = zlib.compress(data)
        requests.extend([("gzip", gzip.compress(data, mtime=0)), ("zlib", compressed),
                         ("deflate", compressed[2:-4])])
    requests.extend([("zlib", b""), ("gzip", b""), ("deflate", bytes.fromhex("0300"))])
    return b"".join((json.dumps(dict(format=fmt, data=data.hex(), show=20, crc64=True),
                              separators=(",", ":")) + "\n").encode() for fmt, data in requests)


def measure(cmd, **kwargs):
    with tempfile.NamedTemporaryFile() as stats:
        start = time.perf_counter_ns()
        result = sp.run(["/usr/bin/time", "-q", "-f", "%M", "-o", stats.name, *cmd], **kwargs)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        rss = stats.read().decode().strip()
    print(f"{cmd[0]} exit={result.returncode} ms={elapsed:.3f} peak_KiB={rss}", flush=True)
    return result


def timed(cmd):
    measure(cmd).check_returncode()
    exe = cmd[cmd.index("-o") + 1]
    print(f"{exe.name} bytes={exe.stat().st_size}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("module")
    parser.add_argument("out", type=Path)
    parser.add_argument("--mode", choices=["imports", "leanc", "sinter", "warm", "both", "compare"], default="both")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--stdin", type=Path)
    source.add_argument("--fixture", choices=["numbers", "compression", "raster", "headers", "views"])
    parser.add_argument("--fuel", default="4096")
    parser.add_argument("--arg", action="append", default=[])
    parser.add_argument("--entry", action="append", default=[])
    parser.add_argument("--no-csimp", action="store_true")
    parser.add_argument("--probe", help="Nat export to patch")
    parser.add_argument("--nullary", action="store_true", help="patch a Nat value instead of a unary function")
    parser.add_argument("--repeat", type=int, default=1000)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(exist_ok=True, parents=True)
    root = args.project.resolve()
    build = root / ".lake/build"
    lib = build / "lib/lean"
    paths = sp.check_output(["lake", "env", "lean", "--run",
                             Path("tests/real_apps_bench/Imports.lean").resolve(), args.module],
                            cwd=root, text=True).splitlines()
    inputs = [(root / p).resolve() for p in paths]
    assert inputs[-1] == lib / (args.module.replace(".", "/") + ".olean")
    generated = [build / "ir" / p.relative_to(lib).with_suffix(".c")
                 for p in inputs if p.is_relative_to(lib)]
    print(f"{args.module} closure={len(paths)} project={len(generated)}", flush=True)
    (out / "imports").write_text("".join(f"{p}\n" for p in inputs))
    if args.mode == "imports":
        return
    options = ["--no-csimp"] if args.no_csimp else []
    if args.mode == "warm":
        if not args.probe:
            parser.error("--mode warm requires --probe")
        names = list(dict.fromkeys([args.probe, *args.entry]))
        client = Client(inputs + options + [word for name in names for word in ("--entry", name)])
        try:
            q = client.query
            run = f"RUN {args.probe}" + ("" if args.nullary else " 123")
            op, offset = ("nat", 0) if args.nullary else ("add", 123)
            print("initial", q(run), flush=True)
            samples = []
            for i in range(1, args.repeat + 1):
                reply = q(f"PATCH_DECL {args.probe} {op}={i} {run}", samples=samples)
                assert reply == {"dirty": "1", "result": str(offset + i)}
            q("CHECK", "OK equivalent")
            report(args.probe, samples)
        finally:
            client.close()
        return
    reference, static = out / "leanc", out / "sinter"
    if args.mode in ("both", "leanc"):
        assert all(p.exists() for p in generated)
        timed(["leanc", "-O3", "-DNDEBUG", "-o", reference, *generated])
    if args.mode in ("both", "sinter"):
        timed([".lake/build/bin/sinterc", "compile-olean", *inputs, *options, "--entry", "main",
               "--fuel", args.fuel, "--allow-partial", "--exe", "--verify", "-o", static])
    if args.mode in ("both", "sinter", "compare"):
        headers = sp.check_output(["readelf", "-lW", static])
        assert all(token not in headers for token in (b"INTERP", b"DYNAMIC", b"RWE"))
        assert b"NEEDED" not in sp.check_output(["readelf", "-dW", static])
    if args.stdin or args.arg or args.fixture:
        data = args.stdin.read_bytes() if args.stdin else b""
        if args.fixture == "headers":
            path = out / "headers.json"
            path.write_text(json.dumps(["import Lean\nimport Init.Data.Nat.Basic\n",
                                        "module\npublic import Std\n"]))
            args.arg = ["--headers", path]
        elif args.fixture == "views":
            prefix = sp.check_output(["lean", "--print-prefix"], text=True).strip()
            args.arg = ["--views", Path(prefix) / "lib/lean", "Init.Prelude"]
        elif args.fixture:
            data = fixture(args.fixture)
        def run(exe):
            r = measure([exe, *args.arg], input=data, capture_output=True, timeout=45)
            print(exe.name, r.returncode, repr(r.stdout[:250]), repr(r.stderr[:250]), flush=True)
            return r.returncode, r.stdout, r.stderr
        ref = run(reference)
        assert ref[0] == 0
        if args.fixture == "headers":
            assert [json.loads(row) for row in ref[1].splitlines()] == [["Lean", "Init.Data.Nat.Basic"], ["Std"]]
        elif args.fixture == "views":
            assert b"every view read" in ref[1]
        elif args.fixture:
            assert len(ref[1].splitlines()) == len(data.splitlines())
        if args.fixture == "raster":
            images = [bytes.fromhex(json.loads(line)["coverage"]) for line in ref[1].splitlines()]
            assert all(len(img) == 96 for img in images)
            assert not any(images[0]) and all(any(img) for img in images[1:])
            assert len(set(images)) == len(images)
        if args.mode != "leanc":
            assert run(static) == ref
            print("PASS exit, stdout and stderr", flush=True)


if __name__ == "__main__":
    main()
