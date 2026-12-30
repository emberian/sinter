# SPDX-License-Identifier: AGPL-3.0-only
"""Check native allocation, COW and scanner behavior at the arena ABI."""
import ctypes as c
import sys

word = c.c_uint64
lib = c.CDLL(sys.argv[1])
heap = c.create_string_buffer((1 << 20) + 16)
work = c.create_string_buffer((1 << 16) + 16)
views = (word * 8)(c.addressof(heap), (1 << 20) - 1, 1 << 20, 0,
                   c.addressof(work), (1 << 16) - 1, 1 << 16, 0)
word.from_buffer(heap, 0).value = 128
word.from_buffer(heap, 8).value = 1 << 20


def call(name, *args):
    fn = getattr(lib, "mach_" + name)
    fn.argtypes = [c.POINTER(word)] + [word] * len(args)
    fn.restype = word
    return fn(views, *args)


def read(addr):
    return word.from_buffer(heap, addr).value


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


leaf = call("alloc_obj", 13, 0)
a = call("bytes_alloc", 8)
for b in leaf.to_bytes(8, "little"):
    check(call("bytes_push", a, b) == a, "unique push copied")
check(read(a) == (0xfffc << 32) + 1 and read(a+8) == read(a+16) == 8, "packed header")
check(read(a+24) == leaf, "incorrect byte stride")
call("dup_val", a)
b = call("bytes_set", a, 7, 255)
check(a != b and read(a+24) == leaf and read(a) == read(b), "set lost an alias")
check(call("bytes_set", b, 7, 0) == b and read(b+24) == leaf, "unique set copied")
call("dup_val", a)
d = call("bytes_push", a, 42)
check(d != a and read(a+8) == 8 and read(d+8) == 9 and read(d+16) >= 9, "grow lost an alias")
check(read(d+24) == leaf and call("bytes_get", d, 8) == 42, "grow changed data")
for p in (a, b, d):
    call("drop_lazy", p)
check(call("drain_drops", 100) == 3 and read(16) == 0, "unexpected recursive drops")
check(read(leaf) == (13 << 32) + 1, "scanned a raw offset as a pointer")
print("native COW and unscanned byte payload passed")

if len(sys.argv) > 2 and sys.argv[2] == "codebuf":
    src = call("bytes_alloc", 16)
    src = call("bytes_push", src, 65)
    suffix = call("bytes_push", call("bytes_alloc", 1), 66)
    result = call("codebuf", src, suffix)
    check(result == src and read(src + 8) == 6, "unique CodeBuf lost its storage")
    original = b"A\xef\xbe\xad\xdeB"
    check(heap[src+24:src+30] == original, "incorrect little-endian patch")
    call("dup_val", src)
    other = call("codebuf", src, suffix)
    check(other != src and read(src+8) == 6 and heap[src+24:src+30] == original,
          "shared CodeBuf lost an alias")
    check(heap[other+24:other+35] == original + original[1:], "incorrect appended bytes")
    print("CodeBuf unique and shared edits passed")
