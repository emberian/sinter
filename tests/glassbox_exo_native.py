# SPDX-License-Identifier: AGPL-3.0-only
"""Run the exported zero-C ELF routines on the same aligned arena."""
import ctypes as c
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

out = Path(sys.argv[1]).resolve()
so = out / "words.so"
lib = c.CDLL(str(so))
rows = json.loads((out / "native.json").read_text())["support"]
assert len(rows) == 13 and rows[-1]["name"] == "unrolled"
assert "NEEDED" not in subprocess.check_output(["readelf", "-d", so], text=True)
word = c.c_uint64
functions = []
for i, row in enumerate(rows):
    fn = getattr(lib, row["name"])
    fn.argtypes = [c.POINTER(word), word, word]
    fn.restype = word
    functions.append(fn)
    assert row["backEdges"] == 2 and len(row["loops"]) == 2
    assert row["registerPressurePeak"] > 0
    assert row["x86_64"]["bytes"] > 0 and row["arm64"]["bytes"] > 0
    assert (row["simdV128Ops"] > 0) == (i % 4 != 0)
    assert sum(loop["simdV128Ops"] > 0 for loop in row["loops"]) == int(i % 4 != 0)

dis = subprocess.check_output(["objdump", "-d", so], text=True)
(out / "words.asm").write_text(dis)
for i in range(4):
    section = dis.split(f"<words{i}>:", 1)[1].split("\n\n", 1)[0]
    assert ("pxor" in section) == (i != 0), section

if hasattr(os, "sched_getaffinity"):
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
size = 32768
data = (word * (size + 2))()
view = (word * 4)(c.addressof(data), size * 8 - 1, size * 8, 0)
rng = random.Random(12010)
base = [rng.getrandbits(64) for _ in data]
key = 0xFEDCBA9876543210
ops = [int.__xor__, int.__and__, int.__or__, int.__xor__]
for i, fn in enumerate(functions):
    for n in [*range(20), 31, 63, 127, 255, 511, 1025, size-1, size]:
        data[:] = base
        assert fn(view, n, key) == n
        assert data[:n] == [ops[i // 4](v, key) for v in base[:n]], (i, n)
        assert data[n:] == base[n:], ("overwrite", i, n)
print("Native output matches for all widths and operators, including odd tails and guard words")

# Each even batch restores the original input. Alternate execution order
# across samples. Also compare with scalar unrolling at the same stride.
iterations = 128
data[:] = base
samples = [[] for _ in range(3)]
unroll = functions[-1]
for r in range(13):
    for idx in ([0, 1, 2] if r % 2 else [2, 1, 0]):
        fn = (functions[0], unroll, functions[1])[idx]
        t = perf_counter_ns()
        for _ in range(iterations):
            fn(view, size, key)
        dt = perf_counter_ns() - t
        assert list(data) == base
        if r >= 2:
            samples[idx].append(dt / (iterations * size))
s, u, v = map(median, samples)
print(f"XOR n={size} median of 11 x {iterations}, ns/word scalar={s:.4f} unroll2={u:.4f} SIMD={v:.4f} "
      f"speedup={s/v:.3f}x vs scalar, {u/v:.3f}x vs unroll2")
