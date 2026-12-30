#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-only
# Run after building sinterc. Measure allocator calls, including freed cells.
set -euo pipefail
test "$(uname -sm)" = "Linux x86_64"
out=build/demand-unpack
mkdir -p "$out"
LEAN_NUM_THREADS=2 lake env lean -DwarningAsError=true -o "$out/physics.olean" tests/demand_unpack.lean
.lake/build/bin/sinterc compile-olean "$out/physics.olean" \
  --entry physicsBoxed --entry physicsFlat --entry makeParticle \
  --entry escapeParticle --entry makeSample --entry sampleValue \
  --name physics --out-dir "$out"
python3 - "$out/libphysics.so" <<'PY'
import ctypes as c
import sys

lib = c.CDLL(sys.argv[1])
word = c.c_uint64
mask = 2**64 - 1
size = 2**20
heap, work = [(word * (size // 8))() for _ in range(2)]
arenas = (word * 8)(c.addressof(heap), size - 1, size, 0,
                    c.addressof(work), size - 1, size, 0)

def call(name, *args):
    c.memset(heap, 0, 128)
    heap[0], heap[1] = 128, size
    fn = getattr(lib, 'l_' + name)
    fn.argtypes = [c.POINTER(word)] + [word] * len(args)
    fn.restype = word
    value = fn(arenas, *args)
    return value, heap[3]

inputs = [0, 1, 2, 37, 1000003, 2**32 - 1, 2**63, 2**63 + 13, mask]
for n in inputs:
    ptr, count = call('makeParticle', n)
    assert count == 1 and 128 <= ptr <= size - 40 and ptr % 8 == 0, (ptr, count)
    cell = heap[ptr // 8:ptr // 8 + 5]
    assert cell[0] >> 48 == 4 << 8, cell
    assert cell[1:] == [x & mask for x in [n, 2*n, n*n, n+n*n]], cell
    ptr, count = call('escapeParticle', n)
    assert count == 2 and 128 <= ptr <= size - 24 and ptr % 8 == 0, (ptr, count)
    cell = heap[ptr // 8:ptr // 8 + 3]
    assert cell[0] >> 48 == 2 << 8 and cell[1:] == [n*n & mask, (n+n*n) & mask], cell
    ptr, count = call('makeSample', n)
    assert count == 2 and 128 <= ptr <= size - 40 and ptr % 8 == 0, (ptr, count)
    cell = heap[ptr // 8:ptr // 8 + 5]
    assert cell[0] >> 48 == (3 << 8) + 1, cell
    assert cell[2:] == [n, 2*n & mask, n*n & mask], cell
    child = cell[1]
    assert 128 <= child <= size - 24 and child % 8 == 0, child
    assert heap[child // 8 + 1:child // 8 + 3] == [15, 1], child
    assert call('sampleValue', n) == ((2*n + n*n) & mask, 2)
    for t in inputs:
        ref = (n + t*n*n + t*(2*n + t*(n+n*n))) & mask
        a = call('physicsBoxed', n, t)
        b = call('physicsFlat', n, t)
        assert a == (ref, 3) and b == (ref, 1), (n, t, ref, a, b)
print(f'PASS {len(inputs)**2} UInt64 trajectories, exact parity, 3 boxed vs 1 flat allocation')
print('PASS escaping Vec2 and mixed layout with 1 scanned field and 3 raw words')
print('PASS Particle header with 0 scanned fields and 4 raw words, all payloads exact')
PY
