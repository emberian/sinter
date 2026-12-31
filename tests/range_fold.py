#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Compare range fold fusion and its order/alias controls to leanc -O3."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_corpus.run_corpus import SRC, ROOT, command, compile_one, invoke

ENTRY = """@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let xs := (List.range n).map fun x => x * x + 31
  let ys := xs.filter fun x => x % 3 != 0
  EXPR
"""
FOLD = ".foldl (fun h x => h * 31 + UInt64.ofNat x) 17"
CASES = {
    "corpus": ((SRC / "slop_multi_pass_list.lean").read_text(), True),
    "ordered": (ENTRY.replace("EXPR", "ys" + FOLD), True),
    "reversed": (ENTRY.replace("EXPR", "ys.reverse" + FOLD), False),
    "shared": (ENTRY.replace("EXPR", "ys" + FOLD + " + xs" + FOLD), False),
}


def main():
    compiler = Path(os.getenv("SINTERC", ROOT / ".lake/build/bin/sinterc")).resolve()
    prefix = Path(command(["lean", "--print-prefix"], ROOT)[1])
    tools = prefix / "bin"
    os.environ["LEAN_PATH"] = "."
    os.environ["LEAN_NUM_THREADS"] = "2"
    os.environ["LD_LIBRARY_PATH"] = str(prefix / "lib/lean")
    for name, (source, fused) in CASES.items():
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            work = out / "slop_multi_pass_list"
            work.mkdir()
            (work / "Workload.lean").write_text(source)
            command(["cc", "-O2", "-DNDEBUG", "-isystem", prefix / "include",
                     SRC / "host.c", "-ldl", "-o", out / "host"], ROOT)
            for backend in ("leanc", "sinter"):
                record = dict(front_ms=[], post_ms=[], total_ms=[])
                compile_one(backend, work, ["Workload"], tools, compiler, record)
            for n in (0, 1, 2, 17, 113, 200000):
                ref = invoke(work, "leanc", n, 30)
                native = invoke(work, "sinter", n, 30)
                assert ref["digest"] == native["digest"], (name, n, ref, native)
            if fused:
                assert native["allocations"] == 0 and native["reuses"] == 0, (name, native)
            print(name, native["digest"], native["allocations"], native["reuses"])


if __name__ == "__main__":
    main()
