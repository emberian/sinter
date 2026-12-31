#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""Audit sinterc images and optionally run the Darwin file-copy fixture in Unicorn."""
import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import tempfile


def check(*cmd):
    return subprocess.check_output(cmd, text=True)


def elf(exe):
    nm = check("nm", "--unicode=escape", "-S", exe)
    # Escape Unicode in both readers. Some readelf versions render UTF-8
    # continuation bytes in the C1 range as control characters by default.
    table = check("readelf", "--unicode=escape", "-sW", exe)
    table = table.split("Symbol table '.symtab'")[-1].split("Symbol table ", 1)[0]
    assert "NEEDED" not in check("readelf", "-dW", exe)
    rows = [(int(a, 16), int(n, 16), name) for a, n, name in
            re.findall(r"^([0-9a-f]+) ([0-9a-f]+) T (.+)$", nm, re.M)]
    symbols = [(int(a, 16), int(n, 0), name) for a, n, name in
               re.findall(r"^\s*\d+: ([0-9a-f]+)\s+(\S+) FUNC\s+GLOBAL\s+DEFAULT\s+1 (.+)$", table, re.M)]
    assert rows and sorted(rows) == sorted(symbols), (set(rows)-set(symbols), set(symbols)-set(rows))
    names = {name for _, _, name in rows}
    assert "mach_drop_lazy" in names and "mach_drain_drops" in names
    if "_start" not in names:
        assert "mach_drop_lazy" in check("nm", "-D", exe)
        print(exe.name, len(rows), "ELF symbols")
        return
    data = exe.read_bytes()
    phoff = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    assert (stride, count) == (56, 4)
    ph = [struct.unpack_from("<II6Q", data, phoff + stride*i) for i in range(count)]
    assert [(kind, flags) for kind, flags, *_ in ph] == [
        (1, 5), (1, 4), (0x6474e551, 6), (0x6474e550, 4)]
    size = ph[0][5]
    eh, va, length = ph[3][2], ph[3][3], ph[3][5]
    assert size <= eh == ph[1][2] and va == ph[1][3] == 0x400000 + eh
    assert eh + length < eh + ph[1][5] <= len(data)
    # Decode the actual search table, including both kinds of relative
    # pointer. Folded symbols must resolve to one physical record.
    fmt, rel, count = struct.unpack_from("<IiI", data, eh)
    ranges = sorted({(a, n) for a, n, _ in rows})
    assert fmt == 0x3b031b01 and count == len(ranges) and length == 12 + 8*count
    cie = eh + 4 + rel
    assert cie % 8 == 0 and data[cie+8:cie+12] == b"\x04zR\0"
    cursor = cie + 24
    for i, (a, n) in enumerate(ranges):
        key, ptr = struct.unpack_from("<ii", data, eh+12+8*i)
        assert va + key == a and eh + ptr == cursor and cursor % 8 == 0
        record, back, delta, size_pc = struct.unpack_from("<IIiI", data, cursor)
        assert cursor+4-back == cie and 0x400000+cursor+8+delta == a and size_pc == n
        cursor += 4 + record
    assert cursor+4 == eh+ph[1][5] and data[cursor:cursor+4] == bytes(4)
    assert ".lean:" in check("addr2line", "-f", "-e", exe, hex(ranges[1][0]))
    text = sorted(r for r in rows if r[2] != "_start")
    assert text[0][0] == 0x401000 and text[-1][0] + text[-1][1] == 0x400000 + size
    # Folded procedures share an exact range. Every distinct extent must
    # abut its physical successor, including after a backward alias.
    spans = sorted({(a, n) for a, n, _ in text})
    assert all(n > 0 for _, n in spans)
    assert all(a + n == b for (a, n), (b, _) in zip(spans, spans[1:]))
    pc, n = next((a, n) for a, n, s in text if s == "mach_process")
    port = data[pc-0x400000:pc-0x400000+n]
    pos = port.index(bytes.fromhex("83 fe 00 0f 84"))
    # Files.lean reaches write, readFile, writeFile, append and argv.
    # The port may also be linked in full when slicing is disabled.
    selectors = [0, 1, 2, 4, 8] if port[pos+3*9+2] == 4 else list(range(30))
    start = pos + len(selectors) * 9 + 2
    for i in selectors:
        assert port[pos:pos+5] == bytes([0x83, 0xfe, i, 0x0f, 0x84])
        dest = pos + 9 + struct.unpack_from("<i", port, pos+5)[0]
        assert start <= dest < n
        pos += 9
    assert port[pos:pos+2] == bytes.fromhex("0f 0b")
    print(exe.name, len(rows), "ELF symbols,", count, "FDEs,", len(selectors), "linked selectors")
    print(*[line for line in nm.splitlines() if line.endswith((" _start", " mach_process", " main"))], sep="\n")


def macho(path, executable):
    data = path.read_bytes()
    magic, cpu, _, kind, count, length = struct.unpack_from("<6I", data)
    assert (magic, cpu, kind) == (0xfeedfacf, 0x100000c, 2 if executable else 6)
    cmds = {}
    deps = []
    p = 32
    for _ in range(count):
        op, n = struct.unpack_from("<II", data, p)
        assert n >= 8 and n % 8 == 0 and p+n <= 32+length
        if op == 12:
            name = struct.unpack_from("<I", data, p+8)[0]
            deps.append(data[p+name:p+n].split(b'\0')[0])
        cmds[op] = p
        p += n
    assert p == 32+length
    assert deps == ([b"/usr/lib/libSystem.B.dylib"] if executable else [])
    sy, num, st, size = struct.unpack_from("<4I", data, cmds[2]+8)
    assert st == sy+16*num and st+size <= len(data)
    names = {}
    for i in range(num):
        off, ty, section, _, pc = struct.unpack_from("<IBBHQ", data, sy+i*16)
        assert off < size and section == 1 and ty in (14, 15)
        name = data[st+off:data.index(0, st+off, st+size)].decode()
        names[name] = pc
    assert "_mach_drop_lazy" in names
    hdr = check("llvm-readobj", "--file-headers", "--symbols", path)
    assert "_mach_drop_lazy" in hdr
    print(path.name, num, "Mach-O symbols", deps)
    if not executable:
        return
    assert "_sinter_main" in names
    dis = check("llvm-objdump", "--macho", "--disassemble", path)
    assert "svc" in dis and "<unknown>" not in dis
    p, n = struct.unpack_from("<II", data, cmds[29]+8)
    assert p+n == len(data) and p % 16 == 0 and st+size <= p
    magic, total, count, kind, offset = struct.unpack_from(">5I", data, p)
    assert (magic, total, count, kind) == (0xfade0cc0, n, 1, 0)
    cd = p+offset
    magic, total, version, flags, hashes, ident, special, slots, limit = struct.unpack_from(">9I", data, cd)
    assert (magic, total, version, flags, special, limit) == (0xfade0c02, n-offset, 0x20400, 0x20002, 0, p)
    assert 88 <= ident < hashes and data[cd+36:cd+40] == bytes([32, 2, 0, 12])
    assert slots == (p+4095)//4096 and cd+hashes+32*slots == len(data)
    for i in range(slots):
        block = data[4096*i:min(p,4096*(i+1))]
        q = cd+hashes+32*i
        assert hashlib.sha256(block).digest() == data[q:q+32]
    print("MH_EXECUTE", len(data), "bytes, LC_CODE_SIGNATURE", p, n, "verified SHA-256 slots", slots)
    return data, struct.unpack_from("<Q", data, cmds[0x80000028]+8)[0]


def emulate(image, args, source=None):
    from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM, UC_HOOK_INTR
    from unicorn.arm64_const import UC_ARM64_REG_X0, UC_ARM64_REG_X16, UC_ARM64_REG_NZCV, UC_ARM64_REG_SP
    data, entry = image
    vm = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    base, stack, buf = 1 << 32, 0x800000, 0x100000
    vm.mem_map(base, (len(data)+4095) & -4096)
    vm.mem_write(base, data)
    vm.mem_map(stack-0x400000, 0x400000)
    vm.mem_map(buf, 0x10000)
    vm.reg_write(UC_ARM64_REG_SP, stack-16)
    argv = ["app", *args]
    for i, arg in enumerate(argv):
        at = buf+256+1024*i
        vm.mem_write(buf+8*i, struct.pack("<Q", at))
        vm.mem_write(at, arg.encode()+b'\0')
    vm.reg_write(UC_ARM64_REG_X0, len(argv))
    vm.reg_write(UC_ARM64_REG_X0+1, buf)
    output = {1: b'', 2: b'', 4: b''}
    status = []
    maps = iter([0x10000000, 0x60000000, 0x64000000, 0x68000000])
    cursor = 0

    def trap(vm, irq, _):
        nonlocal cursor
        assert irq == 2, (irq, vm.reg_read(UC_ARM64_REG_X16))
        sysno = vm.reg_read(UC_ARM64_REG_X16) & 0xffff
        a, b, c = [vm.reg_read(UC_ARM64_REG_X0+i) for i in range(3)]
        err, rc = False, 0
        if sysno == (-89 & 0xffff):
            vm.mem_write(a, struct.pack("<II", 125, 3))
        elif sysno == (-3 & 0xffff):
            rc = 90000000000000001
        elif sysno == 197:
            rc = next(maps)
            assert c == 3 and b > 0
            vm.mem_map(rc, min((b+4095) & -4096, 1 << 23))
        elif sysno == 1:
            status.append(a)
            vm.emu_stop()
        elif sysno == 5:
            path = bytes(vm.mem_read(a, 128)).split(b'\0')[0].decode()
            assert (path, b) in [(args[0], 0), (args[1], 0x601)]
            rc = 3 if b == 0 else 4
            if source is None:
                rc, err = 2, True
        elif sysno == 3:
            assert a == 3
            chunk = source[cursor:cursor+min(619, c)]
            rc = len(chunk)
            if chunk:
                vm.mem_write(b, chunk)
            cursor += rc
        elif sysno == 4:
            rc = min(c, 211)
            output[a] += bytes(vm.mem_read(b, rc))
        elif sysno == 6:
            assert a in (3, 4)
        else:
            raise AssertionError(sysno)
        vm.reg_write(UC_ARM64_REG_X0, rc)
        vm.reg_write(UC_ARM64_REG_X0+1, 0)
        vm.reg_write(UC_ARM64_REG_NZCV, int(err) << 29)

    vm.hook_add(UC_HOOK_INTR, trap)
    vm.emu_start(base+entry, base+len(data), count=30000000)
    assert len(status) == 1, status
    return status[0], output[1], output[2], output[4]


def run(root, simulate):
    cli = Path(".lake/build/bin/sinterc")
    for name in ["Files", "ProcessOps", "Native"]:
        check("lean", "-o", root/(name+".olean"), "tests/standalone/"+name+".lean")

    def emit(name, entry, target):
        path = root/(entry+"."+target)
        check(cli, "compile-olean", root/(name+".olean"), "--entry", entry,
              "--exe", "--target", target, "--verify", "-o", path)
        return path

    files = emit("Files", "main", "x86_64")
    elf(files)
    ops = emit("ProcessOps", "main", "x86_64")
    src, dst = root/"λ", root/"β"
    src.write_bytes(b"example")
    with subprocess.Popen([ops, src, dst], stdout=subprocess.PIPE) as proc:
        assert proc.communicate()[0] == f"{proc.pid}\n".encode() and proc.returncode == 0
    assert dst.read_bytes() == b"example" and dst.stat().st_mode & 0o777 == 0o640
    assert subprocess.run([ops, src, dst], capture_output=True).returncode == 7
    check(cli, "compile-olean", root/"Native.olean", "--entry", "identity",
          "--target", "all", "--out-dir", root)
    elf(root/"libsinter_out.so")
    macho(root/"libsinter_out.dylib", False)
    image = macho(emit("Files", "main", "arm64"), True)
    clock = macho(emit("ProcessOps", "ticks", "arm64"), True)
    greeting = macho(emit("ProcessOps", "greet", "arm64"), True)
    numeric = macho(emit("Native", "identity", "arm64"), True)
    if simulate:
        assert emulate(clock, []) == (0, b"3750000000000000041\n", b"", b"")
        assert emulate(greeting, ["λ🌲"]) == (0, "hello, λ🌲\n".encode(), b"", b"")
        for blob in [b"", "hello λ🌲\n".encode(), b"x"*20000+b"\0"]:
            assert emulate(image, ["λ", "copy"], blob) == (17, blob, b"", blob)
        for blob in [None, b"\xc0\x80", b"\xf4\x90\x80\x80", b"\xe2\x82"]:
            assert emulate(image, ["λ", "copy"], blob) == (23, b"", b"file error\n", b"")
        assert emulate(image, []) == (3, b"", b"", b"")
        for digits in ["0", "12345", str(2**256 + 101)]:
            result = emulate(numeric, [digits])
            assert result == (0, digits.encode()+b"\n", b"", b""), (digits, result)
        print("PASS ARM64 emulation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--emulate", action="store_true", help="use Python Unicorn for ARM64 execution")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=".lake") as tmp:
        run(Path(tmp), args.emulate)
