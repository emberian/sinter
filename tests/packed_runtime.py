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

if sys.argv[2:] == ["guards"]:
    from concurrent.futures import ThreadPoolExecutor

    def detached():
        ptr = call("alloc_obj", 13, 0)
        check(call("reset_obj", ptr) == ptr, "expected a detached shell")
        return ptr

    def slot(ptr, offset):
        seg = ptr & ~32767
        index = (ptr - seg - read(seg + 808)) >> read(seg + 784)
        return seg + offset + (index // 64) * 8, 1 << (index % 64)

    def contains(ptr, offset):
        address, bit = slot(ptr, offset)
        return bool(read(address) & bit)

    # A stale mark on a detached shell must clear without changing a
    # sibling's mark, including on the first release of a leased word.
    left, right = detached(), detached()
    for ptr in (left, right):
        addr, mask = slot(ptr, 512)
        word.from_buffer(heap, addr).value |= mask
    call("free_shell", left)
    check(not contains(left, 512) and contains(right, 512), "sibling mark lost")
    call("free_shell", right)
    check(not contains(right, 512), "stale mark retained")

    # Two producers share only the heap. Exercise empty drains, racing
    # publication and a final drain after both producers have joined.
    def remote_free(domain, ptrs):
        private = c.create_string_buffer((1 << 16) + 16)
        word.from_buffer(private).value = domain
        remote = (word * 8)(*views)
        remote[4] = c.addressof(private)
        for ptr in ptrs:
            lib.mach_free_shell(remote, ptr)

    with ThreadPoolExecutor(2) as pool:
        for _ in range(8):
            call("incin_drain_remote", 0)
            batch = [detached() for _ in range(512)]
            jobs = [pool.submit(remote_free, j + 1, batch[j::2]) for j in range(2)]
            while not all(job.done() for job in jobs):
                call("incin_drain_remote", 0)
            for job in jobs:
                job.result()
            call("incin_drain_remote", 0)
            check(read(208) == 0 and not any(contains(p, 256) for p in batch), "lost remote release")

    # Cloning a mixed array retains only the scanned pointer. Each drop
    # must release one copy of it and ignore the odd immediate.
    child = call("alloc_obj", 5, 0)
    original = call("array_push", call("array_push", call("array_alloc", 3), 129), child)
    call("dup_val", original)
    clone = call("array_push", original, 131)
    check(original != clone and read(child) & 0xffffffff == 2, "shared element not retained")
    for ptr in (original, clone):
        call("drop_lazy", ptr)
    check(call("drain_drops", 20) == 3 and read(16) == 0, "mixed array scan failed")
    print("PASS mark clearing, 4096 remote releases and mixed array cloning")
