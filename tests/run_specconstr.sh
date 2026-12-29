#!/usr/bin/env bash
# -- SPDX-License-Identifier: AGPL-3.0-only
# Run from the repository root after building sinterc.
set -euo pipefail
out=${1:-build/specconstr}
mkdir -p "$out"
sysroot=$(LEAN_NUM_THREADS=2 lake env env LEAN_NUM_THREADS=2 lean --print-prefix)
LEAN_NUM_THREADS=2 "$sysroot/bin/lean" -DwarningAsError=true -o "$out/loops.olean" tests/specconstr.lean
.lake/build/bin/sinterc compile-olean "$sysroot/lib/lean/Init/Prelude.olean" "$out/loops.olean" \
    --entry state=scState --entry opt=scOption --entry exc=scExcept --name loops --out-dir "$out"

python3 - "$out/libloops.so" <<'PY'
import ctypes
import platform
import statistics
import sys
import time

print(platform.system(), platform.machine())
lib = ctypes.CDLL(sys.argv[1])
word = ctypes.c_uint64
size = 1 << 22
heap = (word * (size // 8))()
work = (word * (size // 8))()
arenas = (word * 8)(ctypes.addressof(heap), size-1, size, 0,
                    ctypes.addressof(work), size-1, size, 0)

for name, expected in [
    ("state", lambda n: (n+1)*(n+2)//2),
    ("opt", lambda n: 5+n*(n-1)//2),
    ("exc", lambda n: 7+3*n),
]:
    fn = getattr(lib, name)
    fn.argtypes = (ctypes.c_void_p, word)
    fn.restype = word
    for n in [0, 1, 23, 10000, 1000000]:
        samples = []
        for _ in range(7):
            heap[0], heap[1] = 128, size
            start = time.perf_counter_ns()
            result = fn(arenas, 2*n + 1)
            samples.append(time.perf_counter_ns() - start)
            if result != 2*expected(n)+1 or heap[0] != 128 or any(heap[2:5]):
                raise SystemExit(f"{name}({n}) got word {result}, want {2*expected(n)+1}, heap {heap[:5]}")
        print(f"{name}({n}) = {result//2}, allocs {heap[3]}, reuses {heap[4]}, "
              f"bump {heap[0]-128}, median {statistics.median(samples)} ns")
PY

LEAN_NUM_THREADS=2 lake env env LEAN_NUM_THREADS=2 lean --run tests/specconstr_counts.lean \
    "$sysroot/lib/lean/Init/Prelude.olean" "$out/loops.olean"
