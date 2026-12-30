# SPDX-License-Identifier: AGPL-3.0-only
"""Private Linux x86-64 publisher, embedded in sinterc. Trusted input only."""
import ctypes as c
import mmap
import struct
import sys

source = sys.stdin.buffer
word = c.c_uint64
size = int(sys.argv[1])
code = mmap.mmap(-1, size, flags=mmap.MAP_PRIVATE)
address = c.addressof(c.c_char.from_buffer(code))
protect = c.CDLL(None, use_errno=True).mprotect
protect.argtypes = [c.c_void_p, c.c_size_t, c.c_int]


def permissions(mode, pc=0, length=size):
    if protect(address + pc, length, mode):
        raise OSError(c.get_errno(), "mprotect")


# SinterArenaHdr, followed by a separate header for the worklist.
capacity = 1 << 28
views = [mmap.mmap(-1, capacity, flags=mmap.MAP_PRIVATE) for _ in range(2)]
heap, work = (c.addressof(c.c_char.from_buffer(v)) for v in views)
arenas = (word * 8)(heap, capacity - 1, capacity, 0, work, capacity - 1, capacity, 0)
invoke = c.CFUNCTYPE(word, c.c_void_p, *([word] * 5))
sizes = {}


def nat(value):
    if value & 1:
        return value >> 1
    # Perceus.BigNatLayout and ArrayLayout use little-endian UInt64 limbs.
    if not value or value % 8 or value + 24 > capacity:
        raise ValueError("invalid Nat pointer")
    header, length, reserved = struct.unpack_from("<QQQ", views[0], value)
    if (header >> 32) & 0xffff != 0xfffb or length > reserved or value + 24 + 8 * length > capacity:
        raise ValueError("invalid Nat object")
    start = value + 24
    big = int.from_bytes(views[0][start:start + 8 * length], "little")
    return big if length < 200 else hex(big)



while True:
    header = source.read(12)
    if not header:
        break
    op, count, entry = struct.unpack("<III", header)
    args = struct.unpack("<5Q", source.read(40))
    if op == 1 and count > 1:
        permissions(mmap.PROT_READ | mmap.PROT_WRITE)
    for _ in range(count):
        pc, length = struct.unpack("<II", source.read(8))
        data = source.read(length)
        if len(data) != length or not length or pc + length > size:
            raise ValueError("bad native update")
        if op == 2:
            if sizes.get(pc) != length or code[pc:pc + length] != data:
                raise ValueError("mapping differs from cold compilation")
        else:
            stop = pc + sizes.get(pc, 0)
            # The compiler page-aligns every slot. A single edit needs
            # two permission changes on just its own pages.
            span = max(length, stop - pc)
            if count == 1:
                permissions(mmap.PROT_READ | mmap.PROT_WRITE, pc, span)
            code[pc:pc + length] = data
            if stop > pc + length:
                code[pc + length:stop] = bytes(stop - pc - length)
            if count == 1:
                permissions(mmap.PROT_READ | mmap.PROT_EXEC, pc, span)
            sizes[pc] = length
    if op == 1 and count > 1:
        permissions(mmap.PROT_READ | mmap.PROT_EXEC)
    if entry == 0xffffffff:
        print("-", flush=True)
    else:
        if entry not in sizes:
            raise ValueError("unpublished entry")
        # Include all domain rows, static slots and scratch boxes.
        c.memset(heap, 0, 32768)
        c.memset(work, 0, 4096)
        struct.pack_into("<QQ", views[0], 0, 128, capacity)
        result = invoke(address + entry)(arenas, *args)
        print(nat(result), flush=True)
