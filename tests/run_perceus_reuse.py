#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Exercise the linked lowerer on Linux x86-64 after building sinterc."""
import ctypes as C
from itertools import product
from pathlib import Path
import subprocess

out = Path("build/reuse.so")
out.parent.mkdir(exist_ok=True)
subprocess.run(["lake", "env", "lean", "--run", "tests/PerceusReuse.lean", out], check=True)
lib = C.CDLL(str(out))
U = C.c_uint64


def arena(size=1 << 20):
    global arrays, views, heap, work
    arrays = [(U * (n // 8))() for n in [size, size, 1024, 65536, 65536]]
    views = (U * 20)(*(v for a in arrays for v in (C.addressof(a), C.sizeof(a)-1, C.sizeof(a), 0)))
    heap, work = arrays[:2]
    heap[0], heap[1] = 128, size


def call(name, *args):
    fn = getattr(lib, name)
    fn.restype = U
    fn.argtypes = [C.c_void_p] + [U] * len(args)
    return fn(views, *args)


def alloc(tag, layout, *fields):
    p = call("mach_alloc_obj", tag, layout)
    for i, x in enumerate(fields, 1):
        heap[p//8+i] = x
    return p


def hdr(rc, tag, scan, raw=0):
    return rc + (tag << 32) + (scan << 48) + (raw << 56)


arena()
work[1:7] = range(11, 17)
for n in range(6, 17):
    assert call(f"stack{n}") == (1 << 63) + n - 1
    assert heap[3] == 0 and work[1:7] == list(range(11, 17))
print("PASS native stack arguments 6..16, raw words and disjoint return/drop slots")

for shared in [False, True]:
    for name in ["swapAndSize", "saveOld", "popOwned"]:
        arena()
        a = call("mach_array_alloc", 3)
        assert call("popOwned", a) == a
        child = alloc(7, 1, 17)
        heap[a//8+1:a//8+5] = [2, 3, child, 11]
        if shared:
            call("mach_dup_val", a)
        b = call(name, a)
        assert (b != a) == shared
        if shared:
            assert heap[a//8:a//8+5] == [hdr(1, 0xfffd, 0), 2, 3, child, 11]
        words = {"swapAndSize": [11, child, 5], "saveOld": [15, 17, child], "popOwned": [child]}[name]
        assert heap[b//8+1] == len(words) and heap[b//8+3:b//8+3+len(words)] == words
        assert heap[child//8] == hdr(1+shared, 7, 1)
        if name == "popOwned":
            assert call("popOwned", b) == b and heap[b//8+1] == 0
            assert heap[child//8] & 0xffffffff == int(shared)
print("PASS reads across updates, retained elements, empty, unique and shared pop")

for shared in [False, True]:
    arena()
    first, second = alloc(5, 1, 15), alloc(8, 1, 21)
    parent = alloc(2, 2, first, second)
    if shared:
        call("mach_dup_val", parent)
    out = call("updateChild", parent)
    updated, sibling = heap[out//8+1:out//8+3]
    assert (updated != first) == shared and sibling == second
    assert heap[updated//8:updated//8+2] == [hdr(1, 6, 1), 15]
    assert heap[second//8] == hdr(1+shared, 8, 1)
    if shared:
        assert heap[parent//8:parent//8+3] == [hdr(1, 2, 2), first, second]
        assert heap[first//8] == hdr(1, 5, 1)
print("PASS early sibling projection frees the child for reset and preserves aliases")


for name in ["readTwice", "shadowPayload"]:
    for shared in [False, True]:
        arena()
        child = alloc(5, 1, 17)
        parent = alloc(2, 2, child, 1)
        if shared:
            call("mach_dup_val", parent)
        updated = call(name, parent)
        assert heap[updated//8:updated//8+2] == [hdr(1, 6, 1), 17]
        if shared:
            assert updated != child and heap[child//8] == hdr(1, 5, 1)
        elif name == "readTwice":
            assert updated == child
for flag in [1, 3]:
    arena()
    child = alloc(5, 1, flag)
    parent = alloc(2, 2, child, 1)
    out = call("conditionalChild", parent)
    assert out == (child if flag == 3 else parent)
    assert heap[child//8] == hdr(1, 6 if flag == 3 else 5, 1)
    assert heap[child//8+1] == flag
arena()
payload = alloc(4, 1, 9)
before = heap[3]
assert call("passSum", 3, payload) == payload and heap[3] == before
assert call("passSum", 1, 33) == 19
print("PASS repeated match, shadowed payload and allocation-free sum join")


def buffer(capacity, *values):
    p = call("mach_array_alloc", capacity)
    heap[p//8+1] = len(values)
    heap[p//8+3:p//8+3+len(values)] = values
    return p


for name, mode in product(["pushRow", "pushRowDefault"],
                          ["unique", "outer", "inner", "duplicate", "growth", "immutable"]):
    arena()
    row = buffer(1 if mode == "growth" else 4, 9)
    other = row if mode == "duplicate" else 1
    table = buffer(2, other, row)
    if mode == "outer":
        call("mach_dup_val", table)
    if mode in ("inner", "duplicate"):
        call("mach_dup_val", row)
    if mode == "immutable":
        # Promotion requires every scanned child to be immutable first.
        for p in (row, table):
            call("mach_promote_shared_rc0", p)
            assert heap[p//8] == hdr(0, 0xfffd, 0)
    before = heap[3]
    result = call(name, table, 3)
    updated = heap[result//8+4]
    assert (result != table) == (mode in ("outer", "immutable")), mode
    assert (updated == row) == (mode == "unique"), mode
    assert heap[result//8+3] == other and heap[updated//8+1] == 2
    assert heap[updated//8+3:updated//8+5] == [9, 13]
    if mode == "unique":
        assert heap[3] == before
    if mode in ("outer", "immutable"):
        assert heap[table//8+4] == row
    if mode not in ("unique", "growth"):
        assert heap[row//8+1] == 1 and heap[row//8+3] == 9
print("PASS nested push, unique, snapshots, duplicated row, growth and immutable parent")

for size, index in [(0, 0), (1, 1), (1, 1 << 61)]:
    arena()
    table = buffer(1, *([17] * size))
    call("mach_dup_val", table)
    old = heap[table//8:table//8+4]
    pair = call("readDefault", table, 2*index+1)
    assert heap[pair//8+1:pair//8+3] == [47, table]
    assert heap[table//8:table//8+4] == old
print("PASS default result, unchanged out-of-bounds shared array")

arena()
p = call("blankBytes")
start = p
for c in "aZ_7x":
    p = call("pushCodepoint", p, 2*ord(c)+1)
assert p == start
call("mach_dup_val", p)
q = call("pushCodepoint", p, 2*ord("b")+1)
assert q != p and heap[p//8+1] == 5
for c in "é水🎵":
    q = call("pushCodepoint", q, 2*ord(c)+1)
bs = "aZ_7xbé水🎵".encode()
assert heap[q//8+1] == len(bs) and C.string_at(C.addressof(heap)+q+24, len(bs)) == bs
print("PASS ASCII capacity, shared string and UTF-8 growth")

arena()
for x, y in [(0, 0), (2**62-1, 2**62-1), (2**49+23, 2**45+71)]:
    assert call("lowProduct", 2*x+1, 2*y+1) == 2*((x*y) % 2**62)+1
assert call("largeProduct") == 103
print("PASS low product bits across overflow and boxed fallback")

for size in (4096, 1 << 20):
    arena(size)
    for x in [1, 17, 2**63-1, call("boxedNat")]:
        call("mach_dup_val", x)
        before = heap[3]
        assert call("zeroOffsets", x) == x and heap[3] == before
        assert call("fromZero", x) == 1
        if not x & 1:
            assert heap[x//8] & 0xffffffff == (1 if size == 4096 else 0)
print("PASS zero offsets transfer tagged and boxed naturals, asymmetric subtraction")

for mode in ["distinct", "equal", "alias"]:
    arena()
    row = buffer(4, 9)
    sibling = row if mode == "alias" else buffer(4, 7, 5)
    if mode == "alias":
        call("mach_dup_val", row)
    table = buffer(2, row, sibling)
    out = call("readSibling", table, 1 if mode == "equal" else 3)
    expected = 5 if mode == "distinct" else 3
    assert heap[out//8+1:out//8+3] == [expected, table]
    result = heap[table//8+3]
    assert (result == row) == (mode == "distinct"), mode
    assert heap[result//8+3:result//8+5] == [9, expected]
    assert heap[table//8+4] == sibling
print("PASS sibling read across update, equal indices and aliased rows")

arena()
row = buffer(4, 9)
table = buffer(2, row, 1)
assert call("writeElsewhere", table) == table and heap[table//8+3] == row
assert heap[row//8+1] == 1 and heap[heap[table//8+4]//8+1] == 2
arena()
row = buffer(4, 9)
table = buffer(1, row)
pair = call("keepLength", table)
assert heap[pair//8+1:pair//8+3] == [3, table]  # old length, tagged
assert heap[heap[table//8+3]//8+1] == 2
print("PASS distinct destination index and earlier live read")

# The removed edge must reach the SATB log during concurrent marking.
arena()
a = call("mach_array_alloc", 1)
child = call("mach_promote_shared_rc0", alloc(7, 1, 17))
heap[a//8+1], heap[a//8+3] = 1, child
heap[144//8] = 1  # one participant
heap[128//8] = 1  # logging active
assert call("popOwned", a) == a and heap[a//8+1] == 0
assert arrays[3][:3] == [8, 0, child]
print("PASS pop logs the discarded edge during concurrent marking")

for size in [4096, 1 << 20]:
    arena(size)
    a = call("constantArray")
    child = heap[a//8+3]
    assert heap[a//8+1:a//8+5] == [2, 2, child, 9] and heap[child//8+1] == 19
    if size == 4096:
        assert heap[a//8] == hdr(1, 0xfffd, 0)
    else:
        assert heap[a//8] == hdr(0, 0xfffd, 0) and heap[3] == 0
        b = call("popOwned", a)
        assert b != a and heap[b//8+1] == 1 and call("constantArray") == a
        assert heap[a//8+1:a//8+5] == [2, 2, child, 9]
        # Simulate a different image using the same row in this arena.
        heap[a//8+4] = 23
        c = call("constantArray")
        assert c != a and heap[c//8+4] == 9 and heap[a//8+4] == 23
print("PASS closed array, compact heap fallback, snapshot and occupied row")

for size in [4096, 1 << 20]:
    arena(size)
    p = alloc(2, 2, 11, 13)
    i = p//8
    for _ in range(100):
        assert call("grow", p) == p
        assert heap[i:i+4] == [hdr(1, 3, 2, 1), 11, 13, 19]
        assert call("shrink", p) == p
        assert heap[i:i+3] == [hdr(1, 2, 2), 11, 13]
    assert heap[3:5] == [1, 200]
    call("mach_dup_val", p)
    q = call("grow", p)
    assert q != p and heap[i:i+3] == [hdr(1, 2, 2), 11, 13]
    assert heap[q//8:q//8+4] == [hdr(1, 3, 2, 1), 11, 13, 19] and heap[3] == 2
print("PASS split header, grow/shrink, compact heap and shared snapshot")

for count in [0, 1, 64]:
    for shared in [False, True]:
        arena()
        a = call("mach_array_alloc", 64)
        sibling = alloc(3, 1, 17)
        p = alloc(2, 2, a, sibling)
        if shared:
            call("mach_dup_val", p)
        before = heap[3]
        q = call("pushRecord", p, 2*count+1)
        b, other = heap[q//8+1:q//8+3]
        assert other == sibling and heap[sibling//8] == hdr(1+shared, 3, 1)
        assert (q != p) == shared and (b != a) == (shared and count > 0)
        assert heap[b//8+1] == count
        assert heap[b//8+3:b//8+3+count] == [2*i+1 for i in range(count, 0, -1)]
        if shared:
            assert heap[p//8:p//8+3] == [hdr(1, 2, 2), a, sibling] and heap[a//8+1] == 0
        else:
            assert heap[3] == before
print("PASS record exit through a loop, unique array and shell, shared snapshot")

# All nine classes including layouts needing both count bytes.
def layout(n):
    return min(n, 255) + 256 * max(n-255, 0)


for low in [1, 2, 4, 8, 16, 32, 64, 128, 256]:
    arena()
    high = min(510, 2*low-1)
    p = alloc(2, layout(low), *([1]*low))
    tok = call("mach_reset_obj", p)
    assert call("mach_reuse_or_alloc", tok, 3, layout(high)) == p
    assert heap[p//8] == hdr(1, 3, min(255, high), max(0, high-255))
    assert heap[3] == 1
    if low > 1:
        heap[p//8+1:p//8+high+1] = [1]*high
        tok = call("mach_reset_obj", p)
        assert call("mach_reuse_or_alloc", tok, 4, layout(low-1)) != p and heap[3] == 2
print("PASS nine regular slab classes and cross-class refusal")

arena()
a = alloc(1, 1, 1)
b = alloc(1, 1, 3)
p = alloc(3, 258, a, b, a)
call("mach_dup_val", p)
assert call("consume", p) == a
assert [heap[x//8] & 0xffffffff for x in (p, a, b)] == [1, 2, 1]
assert call("consume", p) == a
assert [heap[x//8] & 0xffffffff for x in (a, b)] == [2, 0]
assert heap[2] == 1 and work[6] == b
assert alloc(2, 2) == p
assert call("mach_drain_drops", 10) == 1
print("PASS retained, dead and pointer-shaped raw fields, lease return and pop")

# Fill a complete 32-byte class segment, then retire and re-open it
# both with an empty list and behind an active head.
for active in [False, True]:
    arena()
    p = alloc(3, 258, 11, 13, 17)
    seg = p & ~32767
    for _ in range(heap[(seg+800)//8]-1):
        alloc(3, 258, 1, 1, 1)
    assert heap[7] == 0
    if active:
        q = alloc(3, 258, 1, 1, 1)
        head = q & ~32767
        lease = heap[(head+816)//8]
    assert call("consume", p) == 11
    if active:
        assert heap[7] == head and heap[(head+824)//8] == seg
        assert heap[(head+816)//8] == lease
    else:
        assert heap[7] == seg and alloc(2, 2) == p

# A different domain has the last reference. It must publish a remote
# free, leaving the owner's live lease unchanged until the drain.
arena()
p = alloc(3, 258, 11, 13, 17)
seg = p & ~32767
lease = heap[(seg+816)//8]
work[0] = 1
assert call("consume", p) == 11 and heap[(seg+816)//8] == lease
assert heap[208//8] == seg and heap[(seg+848)//8] == p
work[0] = 0
call("mach_incin_drain_remote", 0)
assert heap[208//8] == heap[(seg+848)//8] == 0 and alloc(2, 2) == p
print("PASS retired segment relink and cross-domain release")

for domain in [0, 63]:
    arena()
    work[0] = domain
    start = (24576 + domain*128)//8
    for busy in [0, 1, 3]:
        heap[start] = busy
        i = start + 1 + 5 * busy.bit_count()
        assert call("localCtor", 85) == 85 and heap[start] == busy
        assert heap[i:i+3] == [hdr(0, 6, 2), 15, 85]
        assert call("localPap", 87) == 87 and heap[start] == busy
        assert heap[i] == hdr(0, 0xfffe, 2) and heap[i+2] == 87
    assert heap[domain*32+3] == 0
    heap[start] = 7
    assert call("localCtor", 89) == 89 and heap[start] == 7 and heap[domain*32+3] == 1
    heap[start] = 0
    child = alloc(5, 1, 1)
    assert call("localPap", child) == child and heap[child//8] == hdr(1, 5, 1)
    assert heap[start] == 0
arena(4096)
assert call("localCtor", 89) == 89 and heap[3] == 1
print("PASS bounded scratch slots, borrowed calls, PAP capture, domain isolation and heap fallbacks")

# A parked row has a scanned pointer, a pointer-shaped raw word and an
# unoccupied slot. Only the first pointer should reach the gray stack.
arena()
xs = [alloc(7, 1, 1) for _ in range(3)]
for x in xs:
    assert call("mach_promote_shared_rc0", x) == x
heap[144//8] = 1
base = 24576//8
heap[base:base+4] = [1, hdr(0, 5, 1, 1), xs[0], xs[1]]
heap[base+6:base+8] = [hdr(0, 5, 1), xs[2]]
assert call("mach_incin_scan_roots") == 8 and arrays[4][0] == xs[0]
print("PASS scratch root scan ignores raw and inactive slots")

# Shrinking a 32-byte slot leaves the obsolete raw tail physically
# intact. Only the two new scanned words may be traced.
arena()
keep = alloc(7, 1, 1)
stale = alloc(7, 1, 1)
for x in [keep, stale]:
    assert call("mach_promote_shared_rc0", x) == x
p = alloc(3, 258, keep, 1, stale)
assert call("shrink", p) == p and heap[p//8+3] == stale
assert heap[p//8] == hdr(1, 2, 2)
assert alloc(3, 3, 1, 1, 1) == p+32
heap[144//8] = 1
assert call("mach_incin_scan_roots") == 8 and arrays[4][0] == keep
print("PASS shrink scan ignores stale tail and preserves segment stride")

arena(1 << 25)
n = 100000
p = call("spine", 2*n+1)
assert heap[3] == 2*n
for k in range(n, 0, -1):
    h, inner, x = heap[p//8:p//8+3]
    assert h == hdr(1, 9, 2) and x == 2*k+1
    h, y, p = heap[inner//8:inner//8+3]
    assert h == hdr(1, 8, 2) and y == x
assert p == 1
print("PASS two constructor contexts and helper exit, 100000 recursive steps")
