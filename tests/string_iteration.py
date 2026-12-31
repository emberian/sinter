# SPDX-License-Identifier: AGPL-3.0-only
"""Check the packed library ABI, including allocation cost versus character count."""
import ctypes as c
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_corpus.run_corpus import closure, command

entries = ["charSum", "charPair", "charChecked", "charPush", "charLookup", "checkedGuard", "charLength"]
root = Path(__file__).resolve().parents[1]
tools = Path(command(["lean", "--print-prefix"], root)[1]) / "bin"
with TemporaryDirectory(dir=root / ".lake") as tmp:
    work = Path(tmp)
    (work / "Probe.lean").write_bytes(Path(__file__).with_suffix(".lean").read_bytes())
    command([tools / "lean", "-o", "Probe.olean", "Probe.lean"], work)
    libdir, deps = closure(tools, work, ("Init",))
    _, log = command([root / ".lake/build/bin/sinterc", "compile-olean",
                      *(libdir / p for p in deps), "Probe.olean",
                      "--full-runtime", "--allow-partial", "--target", "all",
                      *(arg for n in entries for arg in ("--entry", n + "=" + n)),
                      "--name", "probe", "--out-dir", "."], work)
    assert log.count("CERTIFIED ") == 2, log
    lib = c.CDLL(str(work / "libprobe.so"))

word = c.c_uint64
heap = c.create_string_buffer(1 << 25)
worklist = c.create_string_buffer(1 << 21)
views = (word * 8)(c.addressof(heap), len(heap)-1, len(heap), 0,
                   c.addressof(worklist), len(worklist)-1, len(worklist), 0)
word.from_buffer(heap, 0).value = 128
word.from_buffer(heap, 8).value = len(heap)


def call(name, arg):
    func = getattr(lib, name)
    func.argtypes = [c.POINTER(word), word]
    func.restype = word
    return func(views, arg)


def packed(text):
    data = text.encode()
    a = call("mach_bytes_alloc", len(data)+4)
    word.from_buffer(heap, a+8).value = len(data)
    c.memmove(c.addressof(heap)+a+24, data, len(data))
    return a


samples = ["", "a", "\0\x7f\x80\u07ff\u0800\ud7ff\ue000\uffff\U00010000\U0010ffff",
           "café λ 東京 🚀", "a!🚀#", "#!", "Aλ東🚀"*4096]
allocs = word.from_buffer(heap, 24)
for name in entries:
    costs = []
    for text in samples:
        a = packed(text)
        start = allocs.value
        result = call(name, a)
        costs.append(allocs.value-start)
        if name == "charPush":
            size = word.from_buffer(heap, result+8).value
            assert result == a and heap[a+24:a+24+size] == (text+"🚀").encode()
        elif name == "charLength":
            assert result == 2*len(text)+1, (name, text[:16], result)
        elif name == "charLookup":
            expected = [0, 1, 2, 6, 4][len(text.encode()) % 5]
            assert result == 2*expected+1, (name, text[:16], result, expected)
        else:
            prefix = text if name == "checkedGuard" else text.split("!")[0]
            expected = sum(ord(ch)+7 for ch in prefix)
            if name in ("charSum", "charPair"):
                expected += 11*sum(ch.isascii() for ch in prefix)
            elif "#" in prefix:
                expected = 77
            assert result == 2*expected+1, (name, text[:16], result, expected)
    print(name, "allocations", costs, flush=True)
    assert max(costs) <= {"charLookup": 1}.get(name, 0), (name, costs)

# Exercise every starting byte and tail size. Stale continuation bytes
# in the last physical word must have no influence on the result.
for left in range(8):
    for right in range(8):
        for middle in ("", "λ", "水", "🌲", "λ🌲水"):
            text = "a"*left + middle + "b"*right
            size = len(text.encode())
            a = packed(text)
            c.memset(c.addressof(heap)+a+24+size, 0x80, (-size) % 8)
            start = allocs.value
            assert call("charLength", a) == 2*len(text)+1, (text, size)
            assert allocs.value == start
print("PASS packed length at all word boundaries")
