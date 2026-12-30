#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
set -euo pipefail

out=${1:-build/counted_nat_rec}
mkdir -p "$out"
lake build sinterc
sysroot=$(lake env lean --print-prefix)
"$sysroot/bin/lean" -DwarningAsError=true -o "$out/counted.olean" tests/counted_nat_rec.lean
.lake/build/bin/sinterc compile-olean "$sysroot/lib/lean/Init/Prelude.olean" "$out/counted.olean" \
    --no-runtime --entry sum=countedSum --entry digits=countedDigits --entry capture=countedCapture \
    --name counted --out-dir "$out"

# A growing recursion exhausts this stack well before the largest input.
python3 - "$out/libcounted.so" <<'PY'
import ctypes
import resource
import sys

lib = ctypes.CDLL(sys.argv[1])
soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
resource.setrlimit(resource.RLIMIT_STACK, (256 * 1024, hard))

def check(name, n, expected):
    f = getattr(lib, name)
    f.argtypes = (ctypes.c_void_p, ctypes.c_uint64)
    f.restype = ctypes.c_uint64
    got = f(None, 2*n + 1)
    if got != 2*expected + 1:
        raise SystemExit(f"{name}({n}) returned {got:#x}, expected {2*expected+1:#x}")
    print(f"PASS {name}({n}) = {expected}")

for n in [0, 1, 4, 10_000_000]:
    check("sum", n, n*(n-1)//2)
    check("capture", n, n*(n+1))
check("digits", 4, 10123)
PY

.lake/build/bin/sinterc compile-olean "$sysroot/lib/lean/Init/Prelude.olean" "$out/counted.olean" \
    --entry spine=spineSum --name spine --out-dir "$out"

python3 - "$out/libspine.so" <<'PY'
import ctypes
import resource
import sys

lib = ctypes.CDLL(sys.argv[1])
f = lib.spine
word = ctypes.c_uint64
f.argtypes = (ctypes.c_void_p, word)
f.restype = word
size = 1 << 22
heap = (word * (size // 8))()
work = (word * (size // 8))()
arenas = (word * 8)(ctypes.addressof(heap), size-1, size, 0,
                    ctypes.addressof(work), size-1, size, 0)
resource.setrlimit(resource.RLIMIT_STACK, (256 * 1024, resource.getrlimit(resource.RLIMIT_STACK)[1]))

# Immutable shared list. Both the tagged Nat and the tail are scanned, in source order.
for n in [0, 1, 5, 100_000]:
    tail = 1
    for i in range(n):
        off = 128 + 24*i
        heap[off//8:off//8+3] = [(2 << 48) | (1 << 32), 2*(i+1)+1, tail]
        tail = off
    start = 128 + 24*n
    heap[0], heap[1] = start, size
    got = f(arenas, tail)
    if got != n*(n+1) + 1 or heap[0] != start or heap[3] != 0:
        raise SystemExit(f"spineSum({n}) returned {got:#x}, bump {heap[0]}, allocs {heap[3]}")
    print(f"PASS spineSum({n}) = {got//2}, no new heap cells")
PY
