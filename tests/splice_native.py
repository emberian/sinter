# -- SPDX-License-Identifier: AGPL-3.0-only
"""Run the emitted splice between ABI loads and stores on a supporting host."""
import ctypes
import pathlib
import platform
import subprocess
import sys
import tempfile


def reference(x, y):
    """Independent bit-serial polynomial multiplication, low bit constant."""
    out = 0
    for _ in range(128):
        if x & 1:
            out ^= y
        x >>= 1
        y <<= 1
        if y >> 128:
            y ^= (1 << 128) | 0x87
    return out


def assemble(root, tmp, arm):
    tag = "arm64" if arm else "x64"
    regs = list(map(int, (root / (tag + ".regs")).read_text().split()))
    body = (root / (tag + ".bin")).read_bytes()
    assert len(regs) == len(set(regs)) == 10
    assert len(body) == (176 if arm else 252)
    if arm:
        assert set(regs) <= set(range(8)) | set(range(16, 24))
    else:
        assert set(regs) <= set(range(12))
    mac = sys.platform == "darwin"
    sym = "_continuant" if mac else "continuant"
    lines = ["// -- SPDX-License-Identifier: AGPL-3.0-only", ".text", ".p2align 4",
             ".globl " + sym, sym + ":"]
    for i, r in enumerate(regs[:6]):
        lines.append(f"ldr q{r}, [x0, #{16*i}]" if arm else
                     f"movdqu {16*i}(%rdi), %xmm{r}")
    lines.append(".byte " + ",".join(map(str, body)))
    for i, r in enumerate(regs[:6]):
        lines.append(f"str q{r}, [x0, #{16*i}]" if arm else
                     f"movdqu %xmm{r}, {16*i}(%rdi)")
    lines.append("ret")
    if not mac:
        lines.append('.section .note.GNU-stack,"",%progbits')
    src, lib = tmp / "run.S", tmp / ("run.dylib" if mac else "run.so")
    src.write_text("\n".join(lines) + "\n")
    subprocess.run(["clang", "-dynamiclib" if mac else "-shared", "-o", lib, src], check=True)
    fn = ctypes.CDLL(str(lib.resolve())).continuant
    fn.argtypes = [ctypes.c_void_p]
    fn.restype = None
    return fn, regs, len(body)


def main(root):
    arch = platform.machine()
    if arch not in ("arm64", "aarch64", "x86_64"):
        raise SystemExit("Need an ARM64 PMULL or x86-64 PCLMULQDQ host")
    arm = arch != "x86_64"
    if sys.platform == "linux":
        flags = pathlib.Path("/proc/cpuinfo").read_text().lower().split()
        if ("pmull" if arm else "pclmulqdq") not in flags:
            raise SystemExit("Required polynomial multiply CPU extension is unavailable")
    rows = [list(map(int, line.split())) for line in (root / "vectors.txt").read_text().splitlines()
            if line and not line.startswith("#")]
    assert len(rows) == 256
    with tempfile.TemporaryDirectory(dir=root) as work:
        fn, regs, size = assemble(root, pathlib.Path(work), arm)
        last = [1, 0, 0, 1]
        for idx, row in enumerate(rows):
            a, b, c, d, k, r = row[:6]
            if idx < 128:
                assert row[:4] == last
            last = row[6:]
            expected = [reference(a, k) ^ b, a, reference(c, k) ^ d, c]
            assert expected == last, ("Lean / bit-serial", idx)
            raw = b"".join(x.to_bytes(16, "little") for x in row[:6])
            buf = ctypes.create_string_buffer(raw, len(raw))
            fn(buf)
            actual = [int.from_bytes(buf.raw[i:i+16], "little") for i in range(0, 96, 16)]
            assert actual == expected + [k, r], ("ISA / Lean", idx, actual, expected)
        print(f"{arch} {size} bytes, 44 instructions, SIMD {regs}, "
              f"{len(rows)} rows passed (128 chained, 128 independent)")


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]))
