#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Run after lake build sinterc on Linux x86-64."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from bench_corpus.run_corpus import closure, command

src = Path(__file__).with_suffix(".lean").resolve()
root = src.parents[1]
os.environ["LEAN_NUM_THREADS"] = "2"
tools = Path(command(["lean", "--print-prefix"], root)[1]) / "bin"
with TemporaryDirectory(dir=os.getenv("TMPDIR") or root / ".lake") as tmp:
    work = Path(tmp)
    (work / "Probe.lean").write_bytes(src.read_bytes())
    command([tools / "lean", "-o", "Probe.olean", "Probe.lean"], work)
    libdir, deps = closure(tools, work, ("Init",))
    entries = [s.split()[1] for s in src.read_text().splitlines() if s.startswith("def raw")]
    compiler = Path(os.getenv("SINTERC", root / ".lake/build/bin/sinterc")).resolve()
    _, log = command([compiler, "compile-olean", "--target", "all",
                      *(libdir / p for p in deps), "Probe.olean", "--allow-partial",
                      *(arg for e in entries for arg in ("--entry", e + "=" + e)),
                      "--out-dir", ".", "--name", "probe", "--profile"], work)
    assert log.count("CERTIFIED ") == 2, log
    for name, n, answer, flat in (("literalRows", 9, 11, True),
                                  ("dynamicRows", 2**80+23, 2**80+23, False),
                                  ("closedPairs", 65536, 98304, True)):
        args = [*(libdir / p for p in deps), "Probe.olean", "--entry", name]
        if name == "closedPairs":
            args.append("--allow-partial")
        _, data = command([compiler, "inspect", *args, "--json"], work)
        sites = [site for f in json.loads(data)["functions"] for site in f["sites"]]
        assert any("RuntimeOp.flat" in site["detail"] for site in sites) == flat, name
        command([compiler, "compile-olean", *args, "--exe", "--verify", "-o", name], work)
        assert int(command([work / name, str(n)], work)[1]) == answer
        if name == "closedPairs":
            assert not any("ctorBox" in site["detail"] for site in sites)
            profile = subprocess.run([compiler, "profile-run", *args, "--json", "--", str(n)],
                                     cwd=work, capture_output=True, check=True, timeout=120)
            assert int(profile.stdout) == answer
            alloc = json.loads(profile.stderr)["heap"]
            assert alloc["allocatedCells"] == 1 and alloc["allocatedBytes"] == 24+16*n, alloc
            assert alloc["residualBytes"] == 0, alloc
    lib = c.CDLL(str(work / "libprobe.so"))

word = c.c_uint64
heap = c.create_string_buffer((1 << 24) + 64)
worklist = c.create_string_buffer((1 << 18) + 64)
views = (word * 8)(c.addressof(heap), (1 << 24)-1, 1 << 24, 0,
                   c.addressof(worklist), (1 << 18)-1, 1 << 18, 0)
word.from_buffer(heap, 0).value = 128
word.from_buffer(heap, 8).value = 1 << 24


def call(name, *args):
    fn = getattr(lib, name)
    fn.argtypes = [c.POINTER(word)] + [word] * len(args)
    fn.restype = word
    return fn(views, *args)


def at(addr):
    return word.from_buffer(heap, addr).value


def check(a, stride, size, data):
    assert at(a) == (stride << 56) + (0xfff8 << 32) + 1, hex(at(a))
    assert at(a+8) == size and at(a+16) >= size
    assert [at(a+24+8*i) for i in range(len(data))] == data


def release(*args):
    for a in args:
        call("mach_drop_lazy", a)
    return call("mach_drain_drops", 1000000)


# Even a valid pointer bit pattern is data. Neither copying nor draining
# the array may touch the referenced shell.
leaf = call("mach_alloc_obj", 13, 0)
x, y = 0x3ff0000000000000, 0xfff8123456789abc
a = call("rawWords", leaf)
check(a, 1, 1, [leaf])
assert call("rawMore", a, y) == a
call("mach_dup_val", a)
b = call("rawSet", a, 3, x)
assert a != b
check(a, 1, 2, [leaf, y])
check(b, 1, 2, [leaf, x])
assert call("rawSet", b, 5, 0) == b
assert call("rawDefault", b, 5, y) == y
assert call("rawDefault", b, 3, y) == x
assert call("rawFirst", b) == leaf
assert call("rawFirstSet", b, y) == b
assert call("rawFirst", b) == y
assert call("rawFirst", a) == leaf
assert release(a, b) == 2 and at(leaf) == (13 << 32) + 1

for n in (0, 2, 254, 255, 4096):
    a = call("rawPairs", 2*n+1, x, y)
    check(a, 2, n, [x, y]*n)
    if n:
        allocs = at(24)
        assert call("rawPairSet", a, 1, leaf, x) == a
        assert call("rawPairRead", a, 1) == leaf ^ x
        assert call("rawPairSelect", a, 1) == leaf
        assert at(24) == allocs
        call("mach_dup_val", a)
        b = call("rawSwap", a)
        check(a, 2, n, [leaf, x, x, y])
        check(b, 2, n, [x, y, leaf, x])
        assert release(a, b) == 2
    else:
        assert release(a) == 1
    assert at(leaf) == (13 << 32) + 1

a = call("rawOctets", x)
check(a, 8, 1, [x, *range(2, 9)])
allocs = at(24)
assert call("rawOctetUpdate", a) == a
check(a, 8, 1, [8, *range(2, 8), x])
assert call("rawOctetUpdate", a) == a and at(24) == allocs
b = call("rawGrow", a, y)
check(b, 8, 2, [x, *range(2, 9), y, *range(10, 17)])
release(b)
a = call("rawNested", x, y)
check(a, 3, 1, [x, y, x])
# Opening the record for reuse must still let both products disappear.
allocs = at(24)
assert call("rawNestedUpdate", a) == a
check(a, 3, 1, [y, x, x])
assert call("rawNestedUpdate", a) == a and at(24) == allocs
check(a, 3, 1, [x, y, x])
p = call("rawEscape", a)
pair = at(p+8)
assert at(p+16) == x and at(at(pair+8)+8) == x and at(at(pair+16)+8) == y
release(a, p)
for fn, value in (("rawNarrow", 0xffffffff), ("raw16", 65535), ("raw8", 255),
                  ("rawBool", 1), ("rawChar", 0x1f98a)):
    # UInt8/16/32 use raw machine words. Bool and Char are tagged.
    a = call(fn, 2*value+1 if fn in ("rawBool", "rawChar") else value)
    check(a, 1, 1, [value])
    release(a)
a = call("rawWords", y)
assert call("rawModify", a, 3) == a
a = call("rawModify", a, 1)
check(a, 1, 1, [y+1])
b = call("rawList", a)
check(b, 1, 1, [y+1])
release(a, b)
a = call("rawByte", 171)
call("mach_dup_val", a)
b = call("rawByteChange", a, 245)
assert a != b and heap[a+24] == bytes([171]) and heap[b+24] == bytes([245])
assert call("rawByteChange", b, 0) == b and heap[b+24] == bytes([0])
assert call("rawByteRead", a) == 171
call("mach_dup_val", a)
grown = call("rawByteGrow", a, 253)
assert at(a+8) == 1 and at(grown+8) == 2
assert heap[grown+24:grown+26] == bytes([171, 253])
release(a, b, grown, leaf)
# One raw array allocation, no per-element pairs or step constructors.
for n, stop in [(0, 0), (1, 1), (127, 0), (128, 17), (1024, 1025)]:
    assert call("rawExcept", 2*n+1) == 2*(3*n+3 if n <= 9 else 130)+1
    assert call("rawOption", 2*n+1) == 2*(3*n+3 if n <= 9 else 0)+1
    call("mach_drain_drops", 1000000)
    allocs = at(24)
    a = call("rawLoop", 2*n+1, 2*stop+1)
    m = min(n, stop)
    check(a, 2, 1, [m*(m+1)//2, 1+m*(m+1)])
    assert at(24) == allocs+1, (n, stop, at(24)-allocs)
    assert release(a) == 1
    u, v, w = 1, 2, 3
    for i in range(n):
        u, v, w = u+v, v+w, w+i
    for fn in ("rawFold", "rawRecord"):
        allocs = at(24)
        assert call(fn, 2*n+1) == u+v+w
        assert at(24) == allocs, (fn, n, at(24)-allocs)
print("PASS raw words, float pairs, nested products, eight-word growth, aliases, bounds and drops")
