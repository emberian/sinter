#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compare backends on the same Lake-built import closure, excluding elaboration."""
import argparse
import gzip
import json
import zlib
from pathlib import Path
import subprocess as sp
import time

from live_daemon import Client, report


def fixture(name):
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


def timed(cmd):
    start = time.perf_counter_ns()
    rc = sp.run(cmd).returncode
    elapsed = (time.perf_counter_ns() - start) / 1e6
    print(f"{cmd[0]} exit={rc} ms={elapsed:.3f}", flush=True)
    if rc:
        raise SystemExit(rc)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("module")
    parser.add_argument("out", type=Path)
    parser.add_argument("--mode", choices=["imports", "leanc", "sinter", "warm", "both"], default="both")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--stdin", type=Path)
    source.add_argument("--fixture", choices=["numbers", "compression"])
    parser.add_argument("--fuel", default="4096")
    parser.add_argument("--arg", action="append", default=[])
    parser.add_argument("--entry", action="append", default=[])
    parser.add_argument("--no-csimp", action="store_true")
    parser.add_argument("--probe", help="unary Nat export to patch")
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
            print("initial", q(f"RUN {args.probe} 123"), flush=True)
            samples = []
            for i in range(1, args.repeat + 1):
                reply = q(f"PATCH_DECL {args.probe} add={i} RUN {args.probe} 123", samples=samples)
                assert reply == {"dirty": "1", "result": str(123+i)}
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
        headers = sp.check_output(["readelf", "-lW", static])
        assert all(token not in headers for token in (b"INTERP", b"DYNAMIC", b"RWE"))
        assert b"NEEDED" not in sp.check_output(["readelf", "-dW", static])
    if args.stdin or args.arg or args.fixture:
        data = args.stdin.read_bytes() if args.stdin else b""
        if args.fixture:
            data = fixture(args.fixture)
        def run(exe):
            r = sp.run([exe, *args.arg], input=data, capture_output=True, timeout=45)
            print(exe.name, r.returncode, repr(r.stdout[:250]), repr(r.stderr[:250]), flush=True)
            return r.returncode, r.stdout, r.stderr
        ref = run(reference)
        assert ref[0] == 0
        if args.fixture:
            assert len(ref[1].splitlines()) == len(data.splitlines())
        if args.mode != "leanc":
            assert run(static) == ref
            print("PASS exit, stdout and stderr", flush=True)


if __name__ == "__main__":
    main()
