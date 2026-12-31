#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Measure a changing client or a change to its Sinter provider on Linux.

Use 'con' with a newline-delimited olean list ending in OleanCompare.olean
and --fixtures pointing at the directory containing oleans/, alias/ and
leche/leanc. Use 'zoo' with a built tests/community_zoo.py case directory.
The original units stay read-only. Two versions of the same Lean module
are elaborated before timing. Each invocation writes its output to disk.
Pass --edit-root OleanCompare.lean or --edit-root Driver.lean to include
the cost of rebuilding a closed provider in every sample.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import statistics
import subprocess as sp
import tempfile
import time

from community_zoo import sources


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def check(cmd):
    p = sp.run(cmd, capture_output=True, timeout=30)
    return p.returncode, p.stdout


def con(manifest, fixtures, root):
    paths = Path(manifest).read_text().splitlines()
    assert len(paths) == len(set(paths)) == 2670
    assert Path(paths[-1]).name == "OleanCompare.olean"
    directory = Path(paths[-1]).parent
    mods = sorted(p.stem for p in (fixtures / "oleans").glob("*.olean"))
    assert len(mods) == 19
    cases = [["--views", fixtures / sub, *mods] for sub in ("oleans", "alias")]
    cases += [["--views", fixtures / sub, m] for sub in ("oleans", "alias") for m in mods]
    cases += [["--home", fixtures / "alias", "Tiny"],
              ["--reads", "--levels", fixtures / "alias", "Tiny"],
              ["--views", fixtures / "alias", "Nonexistent"]]
    tests = [(args, check([fixtures / "leche/leanc", *args])) for args in cases]
    assert all(status >= 0 for _, (status, _) in tests)

    def client(i):
        source = f"""import OleanCompare
def edited (args : List String) : IO UInt32 :=
  match args with
  | [] => pure {3 + i}
  | _ => main args
"""
        if root:
            original, sep, tail = root.read_text().rpartition("return 3")
            assert sep and not tail.strip()
            source = original + f"return {3 + i}" + tail
        return source, [([], (3 + i, b"")), *tests]

    return paths, "main", directory, client


def zoo(directory, root):
    files = [*sources(directory.name), "Driver"]
    paths = (directory / "imports.txt").read_text().splitlines()
    paths += [str(directory / (m + ".olean")) for m in files]

    def client(i):
        source = f"""import Driver
def edited (n : Nat) := zooBench (Nat.add n {i})
"""
        if root:
            original = root.read_text()
            assert original.count("zooLoop n 17") == 1
            source = original.replace("zooLoop n 17", f"zooLoop (Nat.add n {i}) 17")
        tests = []
        for n in (0, 1, 31, 256, 6000, 12000):
            rc, data = check([directory / "lean", str(n + i)])
            assert rc == 0 and data.strip().isdigit()
            tests.append(([str(n)], (rc, data)))
        return source, tests

    return paths, "zooBench", directory, client


def bench(args, paths, entry, directory, client):
    print("compiler", sha(args.compiler), "imports", len(paths), "provider", sha(paths[-1]))
    Path("imports").write_text("".join(p + "\n" for p in paths[:-1]))
    provider = "Base.sinter.o"
    bundle = ["--bundle", "imports", "--entry", entry, "--allow-partial"]
    if args.edit_root:
        paths = paths[:-1]
        target, options, objects = entry, bundle, ["Edited.sinter.o"]
        filename = args.edit_root.name
    else:
        start = time.perf_counter_ns()
        sp.run([args.compiler, "compile-mod", paths[-1], *bundle, "-o", provider], check=True)
        print("prepare_ms", (time.perf_counter_ns() - start) / 1e6, "bytes", os.stat(provider).st_size,
              "rss_kib", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        target, options, objects = "edited", ["--deps", provider], [provider, "Edited.sinter.o"]
        filename = "Edited.lean"
    expected = []
    for i in range(2):
        source, checks = client(i)
        expected.append(checks)
        Path(filename).write_text(source)
        sp.run([args.lean, "-o", f"v{i}.olean", filename],
               check=True, env=dict(os.environ, LEAN_PATH=str(directory)))
    assert sha("v0.olean") != sha("v1.olean") and expected[0] != expected[1]
    worker = None
    if args.resident:
        worker = sp.Popen([args.compiler, "batch", "--stdin"], stdin=sp.PIPE,
                          stdout=sp.PIPE, text=True)

    def run(*argv):
        start = time.perf_counter_ns()
        if worker:
            worker.stdin.write(json.dumps(argv) + "\n")
            worker.stdin.flush()
            response = worker.stdout.readline()
            if not response.startswith("OK "):
                raise RuntimeError((argv[0], response))
        else:
            sp.run([args.compiler, *argv], check=True, stdout=sp.DEVNULL)
        return (time.perf_counter_ns() - start) / 1e6

    seen, rows = {}, []
    for j in range(args.warmups + args.samples):
        i = j % 2
        src = f"v{i}.olean"
        whole = ["compile-olean", *paths, src, "--entry", target, "--allow-partial",
                 "--no-catalog", "--jobs", str(args.jobs), "--fuel", "2048",
                 "--exe", "--verify", "-o", "whole"]
        first = j % 4 in (0, 3)
        if first:
            w = run(*whole)
        c = run("compile-mod", src, *options, "-o", "Edited.sinter.o")
        l = run("link-mods", *objects, "--entry", target, "-o", "linked")
        if not first:
            w = run(*whole)
        if j >= args.warmups:
            rows.append((c, l, c + l, w))
        print("sample", j, i, c, l, c + l, w, flush=True)
        pair = sha("linked"), sha("whole")
        if i not in seen:
            if len(objects) > 1:
                run("link-mods", *reversed(objects), "--entry", target, "-o", "reversed")
                assert sha("reversed") == pair[0]
            print("sha256", i, *pair, "same", pair[0] == pair[1], "cases", len(expected[i]))
            seen[i] = pair
        assert seen[i] == pair
        for argv, want in expected[i]:
            for exe in ("./whole", "./linked"):
                got = check([exe, *argv])
                assert got == want, (i, exe, argv, got, want)
    if worker:
        worker.stdin.close()
        assert worker.wait() == 0
    assert all(a != b for a, b in zip(seen[0], seen[1]))
    print("n", len(rows), "edited_bytes", os.stat("Edited.sinter.o").st_size,
          "peak_child_kib", resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    for name, xs in zip(("compile", "link", "rebuild", "whole"), zip(*rows)):
        print(name, "ms median", statistics.median(xs), "p95", sorted(xs)[math.ceil(.95 * len(xs)) - 1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("case", choices=["con", "zoo"])
    parser.add_argument("input", type=Path)
    parser.add_argument("--fixtures", type=Path)
    parser.add_argument("--edit-root", type=Path)
    parser.add_argument("--samples", type=int, default=20)
    parser.add_argument("--warmups", type=int, default=4)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--resident", action="store_true")
    args = parser.parse_args()
    if args.samples < 2 or args.warmups < 0 or args.jobs < 1:
        parser.error("use at least two samples, nonnegative warmups and positive jobs")
    args.compiler = args.compiler.resolve()
    if args.edit_root:
        args.edit_root = args.edit_root.resolve(strict=True)
    args.lean = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin/lean"
    if args.case == "con":
        if not args.fixtures:
            parser.error("con needs --fixtures")
        case = con(args.input.resolve(), args.fixtures.resolve(), args.edit_root)
    else:
        case = zoo(args.input.resolve(), args.edit_root)
    with tempfile.TemporaryDirectory() as work:
        os.chdir(work)
        bench(args, *case)


if __name__ == "__main__":
    main()
