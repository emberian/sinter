#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Run with lake env python3 tests/run_recursive_reuse.py on Linux x86-64."""
import ctypes as C
from pathlib import Path
import platform
import subprocess
import tempfile

U = C.c_uint64
ROOT = Path(__file__).resolve().parents[1]


def exercise(lib, capacity, mode):
    arrays = [(U * (n // 8))() for n in [capacity, capacity, 1024, 65536, 65536]]
    views = (U * 20)(*(v for a in arrays for v in
                      (C.addressof(a), C.sizeof(a) - 1, C.sizeof(a), 0)))
    heap = arrays[0]
    heap[0], heap[1] = 128, capacity

    def call(name, *args):
        fn = getattr(lib, name)
        fn.restype = U
        fn.argtypes = [C.c_void_p] + [U] * len(args)
        return fn(views, *args)

    def alloc(tag, field):
        p = call("mach_alloc_obj", tag, 1)
        heap[p // 8 + 1] = field
        return p

    def header(rc, tag):
        return rc + (tag << 32) + (1 << 48)

    x = alloc(4, 23)
    p = alloc(5, x)
    if mode == "immutable":
        heap[p // 8] = header(0, 5)
    # Keep every result live. The largest run crosses lease words and
    # segment boundaries while the child reaches the sticky RC threshold.
    count = 1 if mode == "unique" else {4096: 32, 32768: 256, 1048576: 4100}[capacity]
    seen = set()
    for _ in range(count):
        if mode == "shared":
            call("mach_dup_val", p)
        r = call("rewriteOne", p)
        assert (r == p) == (mode == "unique")
        assert r not in seen
        seen.add(r)
        assert heap[r // 8:r // 8 + 2] == [header(1, 6), x]
    if mode != "unique":
        assert heap[p // 8:p // 8 + 2] == [header(int(mode == "shared"), 5), x]
    rc = 1 if mode == "unique" else 1 + count
    assert heap[x // 8] == header(0 if rc >= 64 else rc, 4)
    assert heap[3] == 2 + (0 if mode == "unique" else count)
    print("PASS", capacity, mode, count)


def main():
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise SystemExit("requires Linux x86-64")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp).resolve() / "reuse.so"
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        ROOT / "tests/RecursiveReuse.lean", path], check=True, cwd=ROOT)
        lib = C.CDLL(str(path))
        for capacity in [4096, 32768, 1048576]:
            for mode in ["unique", "shared", "immutable"]:
                exercise(lib, capacity, mode)


if __name__ == "__main__":
    main()
