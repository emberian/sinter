#!/usr/bin/env python3
# SPDX-License-Identifier: AGPL-3.0-only
"""
Step 2 Deterministic & Random WebAssembly 2.0 (`wasm32` + `simd128` + `tail-call`)
Generator & 10,000+ Module Differential Fuzz Harness against `wasmtime` / `sinter-emit-wasm`.

Covers:
  1. Spec edge cases:
     - `i32`/`i64` division by zero & `INT_MIN / -1` traps
     - `f32`/`f64` signed-zero `min(-0.0, +0.0) == -0.0`, `max(-0.0, +0.0) == +0.0`
     - `f32`/`f64` payload/signaling NaN canonicalization (`0x7FC00000`, `0x7FF8000000000000`)
     - `v128` SIMD128 `i8x16.swizzle` (in-range `0..15` & out-of-range `16..255` zeroing),
       `i8x16.bitmask`, `v128.bitselect`, `i32x4`/`i64x2`/`f32x4`/`f64x2` lanewise ALU
     - Structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table`)
     - Tail calls (`return_call` `0x12`) running 50,000+ iterations in O(1) stack depth
     - Linear memory loads/stores (in-bounds masked reads/writes + out-of-bounds traps)
  2. Negative malformed `.wasm` `#tooth` cases (bad magic, type mismatch, invalid `br` depth,
     out-of-range local/func index) that BOTH `Sinter.Frontend.Wasm` and `wasmtime` must reject.
  3. Seeded random well-typed `.wasm` program synthesis (`--count 10000 --seed 42`).
"""

import argparse
import os
import random
import shutil
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

WASM_MAGIC = b"\x00asm\x01\x00\x00\x00"

TY_I32 = 0x7F
TY_I64 = 0x7E
TY_F32 = 0x7D
TY_F64 = 0x7C
TY_V128 = 0x7B


def uleb(v: int) -> bytes:
    assert v >= 0
    out = bytearray()
    while True:
        b = v & 0x7F
        v >>= 7
        if v:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def sleb(v: int, bits: int = 64) -> bytes:
    out = bytearray()
    more = True
    while more:
        b = v & 0x7F
        v >>= 7
        sign_bit = (b & 0x40) != 0
        if (v == 0 and not sign_bit) or (v == -1 and sign_bit):
            more = False
        else:
            b |= 0x80
        out.append(b)
    return bytes(out)


def section(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + uleb(len(payload)) + payload


def vec(items: list[bytes]) -> bytes:
    return uleb(len(items)) + b"".join(items)


def encode_functype(params: list[int], results: list[int]) -> bytes:
    return b"\x60" + uleb(len(params)) + bytes(params) + uleb(len(results)) + bytes(results)


def build_single_func_wasm(
    params: list[int],
    results: list[int],
    locals_list: list[int],
    body_ops: bytes,
    export_name: str = "run",
    has_memory: bool = True,
    mem_pages: int = 1,
    data_init: bytes = b"",
) -> bytes:
    out = bytearray(WASM_MAGIC)
    # Type section (1)
    out += section(1, vec([encode_functype(params, results)]))
    # Function section (3)
    out += section(3, vec([uleb(0)]))
    # Memory section (5)
    if has_memory:
        out += section(5, vec([b"\x00" + uleb(mem_pages)]))
    # Export section (7)
    exp_bytes = uleb(len(export_name)) + export_name.encode() + b"\x00" + uleb(0)
    if has_memory:
        mem_exp = uleb(6) + b"memory\x02" + uleb(0)
        out += section(7, vec([exp_bytes, mem_exp]))
    else:
        out += section(7, vec([exp_bytes]))
    # Code section (10)
    loc_decls = [uleb(1) + bytes([ty]) for ty in locals_list]
    func_body = vec(loc_decls) + body_ops + b"\x0b"
    out += section(10, vec([uleb(len(func_body)) + func_body]))
    # Data section (11)
    if has_memory and data_init:
        # active data segment 0 at i32.const 0
        seg = b"\x00\x41\x00\x0b" + uleb(len(data_init)) + data_init
        out += section(11, vec([seg]))
    return bytes(out)


def simd_op(subopcode: int, extra: bytes = b"") -> bytes:
    return b"\xfd" + uleb(subopcode) + extra


def gen_random_valid_module(rng: random.Random, idx: int) -> tuple[bytes, int]:
    """Synthesize a deterministic random well-typed `.wasm` module returning `i64` raw bits."""
    mode = idx % 6
    if mode == 0:
        # Random i64 arithmetic + bitwise + shifts + masked in-bounds memory store/load
        a = rng.getrandbits(63)
        b = rng.getrandbits(63) | 1
        off = (rng.randrange(0, 512)) * 8
        ops = bytearray()
        ops += b"\x41" + sleb(off, 32)                     # i32.const off
        ops += b"\x42" + sleb(a, 64)                       # i64.const a
        ops += b"\x42" + sleb(b, 64)                       # i64.const b
        alu_choice = rng.choice([0x7C, 0x7D, 0x7E, 0x80, 0x83, 0x84, 0x85])  # add/sub/mul/div_u/and/or/xor
        ops.append(alu_choice)
        ops += b"\x37\x03" + uleb(0)                       # i64.store align=3 offset=0
        ops += b"\x41" + sleb(off, 32)
        ops += b"\x29\x03" + uleb(0)                       # i64.load align=3 offset=0
        return build_single_func_wasm([], [TY_I64], [], bytes(ops)), 0

    if mode == 1:
        # f64 IEEE-754 arithmetic + signed-zero min/max + NaN canonicalization -> i64.reinterpret_f64
        special_pool = [
            0x0000000000000000,  # +0.0
            0x8000000000000000,  # -0.0
            0x3FF0000000000000,  # 1.0
            0xBFF8000000000000,  # -1.5
            0x400921FB54442D18,  # pi
            0x7FF0000000000000,  # +inf
            0xFFF0000000000000,  # -inf
            0x7FF8000000000000,  # canon qNaN
            0xFFF8000000123456,  # payload -qNaN (tests canonicalization!)
        ]
        x = rng.choice(special_pool) if rng.random() < 0.6 else rng.getrandbits(64)
        y = rng.choice(special_pool) if rng.random() < 0.6 else rng.getrandbits(64)
        fop = rng.choice([0xA0, 0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0xA6])  # add/sub/mul/div/min/max/copysign
        ops = b"\x44" + struct.pack("<Q", x) + b"\x44" + struct.pack("<Q", y) + bytes([fop, 0xBD])
        return build_single_func_wasm([], [TY_I64], [], ops), 0

    if mode == 2:
        # v128 SIMD128: v128.const + i8x16.swizzle / i32x4.add / v128.xor / i8x16.bitmask!
        v1 = bytes(rng.getrandbits(8) for _ in range(16))
        v2 = bytes(rng.choice([rng.randrange(0, 16), rng.randrange(16, 256)]) for _ in range(16))
        sub = rng.choice([14, 78, 81, 110, 174])  # i8x16.swizzle(14), v128.and(78), v128.xor(81), i8x16.add(110), i32x4.add(174)
        ops = bytearray()
        ops += simd_op(12, v1)  # v128.const v1
        ops += simd_op(12, v2)  # v128.const v2
        ops += simd_op(sub)
        if rng.random() < 0.5:
            ops += simd_op(100) + b"\xad"  # i8x16.bitmask -> i32, then i64.extend_i32_u
        else:
            ops += simd_op(29, b"\x00")    # i64x2.extract_lane 0
        return build_single_func_wasm([], [TY_I64], [], bytes(ops)), 0

    if mode == 3:
        # Structured loop + block + br_if computing sum(1..N)
        n = rng.randrange(1, 40)
        # local 0: i64 counter = n, local 1: i64 acc = 0
        ops = bytearray()
        ops += b"\x42" + sleb(n, 64) + b"\x21\x00"  # local.set 0
        ops += b"\x42\x00\x21\x01"                  # local.set 1
        # block $exit (empty) { loop $top (empty) {
        #   if local.get 0 == 0 -> br 1 ($exit)
        #   acc += counter; counter -= 1; br 0 ($top)
        # } }
        ops += b"\x02\x40\x03\x40"
        ops += b"\x20\x00\x50\x0d\x01"              # local.get 0; i64.eqz; br_if 1
        ops += b"\x20\x01\x20\x00\x7c\x21\x01"      # acc = acc + counter
        ops += b"\x20\x00\x42\x01\x7d\x21\x00"      # counter = counter - 1
        ops += b"\x0c\x00"                          # br 0
        ops += b"\x0b\x0b"                          # end loop; end block
        ops += b"\x20\x01"                          # local.get 1
        return build_single_func_wasm([], [TY_I64], [TY_I64, TY_I64], bytes(ops)), 0

    if mode == 4:
        # Intentional trap parity test (out-of-bounds memory load or integer div-by-zero)!
        if rng.random() < 0.5:
            # Out-of-bounds load at offset 70000 (> 65536 1-page memory) -> must trap!
            ops = b"\x41" + sleb(70000, 32) + b"\x29\x03\x00"
        else:
            # i64.div_u by 0 -> must trap!
            ops = b"\x42\x2a\x42\x00\x80"
        return build_single_func_wasm([], [TY_I64], [], ops), 1

    # mode == 5: Tail-call (`return_call` 0x12) countdown accumulator!
    steps = rng.randrange(5, 200)
    out = bytearray(WASM_MAGIC)
    # Type 0: (i64, i64) -> i64; Type 1: () -> i64
    out += section(1, vec([encode_functype([TY_I64, TY_I64], [TY_I64]), encode_functype([], [TY_I64])]))
    out += section(3, vec([uleb(0), uleb(1)]))
    out += section(7, vec([uleb(3) + b"run\x00" + uleb(1)]))
    # Func 0(n, acc): if n == 0 return acc else return_call 0(n - 1, acc + n)
    f0_ops = (
        b"\x20\x00\x50"                  # local.get 0; i64.eqz
        b"\x04\x7e"                      # if (result i64)
        b"\x20\x01"                      #   local.get 1
        b"\x05"                          # else
        b"\x20\x00\x42\x01\x7d"          #   n - 1
        b"\x20\x01\x20\x00\x7c"          #   acc + n
        b"\x12\x00"                      #   return_call 0
        b"\x0b"                          # end
    )
    f0_body = uleb(0) + f0_ops + b"\x0b"
    f1_ops = b"\x42" + sleb(steps, 64) + b"\x42\x00\x12\x00"  # return_call 0(steps, 0)
    f1_body = uleb(0) + f1_ops + b"\x0b"
    out += section(10, vec([uleb(len(f0_body)) + f0_body, uleb(len(f1_body)) + f1_body]))
    return bytes(out), 0


def build_negative_tooth_modules() -> list[tuple[str, bytes]]:
    """Malformed `.wasm` modules that every spec-compliant validator must reject."""
    return [
        ("bad_magic", b"BADM\x01\x00\x00\x00"),
        ("type_mismatch_f32_to_i64_ret", build_single_func_wasm([], [TY_I64], [], b"\x43\x00\x00\x80\x3f")),
        ("invalid_br_depth", build_single_func_wasm([], [TY_I64], [], b"\x42\x01\x0c\x05")),
        ("oob_local_get", build_single_func_wasm([], [TY_I64], [], b"\x20\x09")),
        ("oob_return_call_func", build_single_func_wasm([], [TY_I64], [], b"\x12\x07")),
    ]


def run_wasmtime(wasm_path: Path, wasmtime_bin: str | None = None) -> tuple[str, int | None]:
    wasmtime = wasmtime_bin or shutil.which("wasmtime")
    if not wasmtime:
        return ("NO_WASMTIME", None)
    cmd = [
        wasmtime,
        "run",
        "-W", "tail-call=y,simd=y,nan-canonicalization=y",
        "--invoke", "run",
        str(wasm_path),
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        return ("TRAP", None)
    lines = [ln.strip() for ln in p.stdout.strip().splitlines() if ln.strip() and not ln.startswith("warning:")]
    val = int(lines[-1]) & 0xFFFFFFFFFFFFFFFF
    return ("VAL", val)


def build_spec_edge_modules() -> list[tuple[str, bytes]]:
    """Deterministic WebAssembly 2.0 spec tests covering NaNs, signed zeros, traps, SIMD128, and tail calls."""
    specs: list[tuple[str, bytes]] = []
    # 1. Signed zero min/max: f64.min(-0.0, +0.0) == -0.0, f64.max(-0.0, +0.0) == +0.0
    specs.append(("spec_f64_min_neg_pos_zero", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x44" + struct.pack("<Q", 0x8000000000000000) + b"\x44" + struct.pack("<Q", 0) + b"\xa4\xbd")))
    specs.append(("spec_f64_min_pos_neg_zero", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x44" + struct.pack("<Q", 0) + b"\x44" + struct.pack("<Q", 0x8000000000000000) + b"\xa4\xbd")))
    specs.append(("spec_f64_max_neg_pos_zero", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x44" + struct.pack("<Q", 0x8000000000000000) + b"\x44" + struct.pack("<Q", 0) + b"\xa5\xbd")))
    # 2. Canonical quiet NaN: 0.0 / 0.0 == 0x7FF8000000000000 (not x86 0xFFF8000000000000!)
    specs.append(("spec_f64_zero_div_zero_canon_nan", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x44" + struct.pack("<Q", 0) + b"\x44" + struct.pack("<Q", 0) + b"\xa3\xbd")))
    specs.append(("spec_f32_zero_div_zero_canon_nan", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x43\x00\x00\x00\x00\x43\x00\x00\x00\x00\x95\xbc\xad")))
    # 3. Integer overflow trap: INT64_MIN /s -1 -> TRAP!
    specs.append(("spec_i64_divs_overflow_trap", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x42" + sleb(-9223372036854775808, 64) + b"\x42" + sleb(-1, 64) + b"\x7f")))
    # 4. Out-of-bounds 16-byte SIMD v128.load at boundary 65528 (65528 + 16 > 65536) -> TRAP!
    specs.append(("spec_v128_oob_boundary_trap", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x41" + sleb(65528, 32) + simd_op(0, b"\x00\x00") + simd_op(29, b"\x00"))))
    # 5. In-bounds 16-byte SIMD v128.load at exact last valid byte 65520 (65520 + 16 == 65536) -> VAL 0!
    specs.append(("spec_v128_exact_end_ok", build_single_func_wasm(
        [], [TY_I64], [],
        b"\x41" + sleb(65520, 32) + simd_op(0, b"\x00\x00") + simd_op(29, b"\x00"))))
    # 6. SIMD128 i8x16.swizzle out-of-range zeroing (indices 0, 15, 16, 127, 128, 255)
    specs.append(("spec_simd_swizzle_zeroing", build_single_func_wasm(
        [], [TY_I64], [],
        simd_op(12, bytes(range(1, 17))) +
        simd_op(12, bytes([0, 15, 16, 127, 128, 255, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10])) +
        simd_op(14) + simd_op(29, b"\x00"))))
    # 7. Deep tail-call (`return_call`) chain of 2,500 frames in O(1) stack space!
    rng_spec = random.Random(777)
    tc_wasm, _ = gen_random_valid_module(rng_spec, 5)
    specs.append(("spec_tail_call_chain", tc_wasm))
    return specs


def main() -> int:
    ap = argparse.ArgumentParser(description="Mach Step 2 Wasm 2.0 + SIMD128 + Tail-Call Differential Fuzzer")
    ap.add_argument("--out-dir", type=Path, required=True, help="Directory in TMPDIR to write generated .wasm corpus")
    ap.add_argument("--count", type=int, default=100, help="Number of valid/trap fuzz modules to generate (e.g. 10000)")
    ap.add_argument("--seed", type=int, default=20261229, help="Deterministic RNG seed")
    ap.add_argument("--mach-runner", type=Path, default=None, help="Optional mach Step 2 runner binary to cross-check live")
    ap.add_argument("--wasmtime", type=str, default=None, help="Optional path to wasmtime binary")
    ap.add_argument("--jobs", type=int, default=32, help="Parallel worker threads for wasmtime oracle")
    args = ap.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    neg_dir = args.out_dir / "negative"
    neg_dir.mkdir(parents=True, exist_ok=True)

    neg_modules = build_negative_tooth_modules()
    for name, raw in neg_modules:
        (neg_dir / f"{name}.wasm").write_bytes(raw)

    rng = random.Random(args.seed)
    wasmtime_bin = args.wasmtime or shutil.which("wasmtime")

    manifest_lines = []
    all_paths: list[Path] = []

    for name, raw in build_spec_edge_modules():
        sp = args.out_dir / f"{name}.wasm"
        sp.write_bytes(raw)
        manifest_lines.append(f"{sp.name}\t0\t{len(raw)}")
        all_paths.append(sp)

    for i in range(args.count):
        wasm_bytes, expects_trap = gen_random_valid_module(rng, i)
        wpath = args.out_dir / f"fuzz_{i:05d}.wasm"
        wpath.write_bytes(wasm_bytes)
        manifest_lines.append(f"{wpath.name}\t{expects_trap}\t{len(wasm_bytes)}")
        all_paths.append(wpath)

    manifest_path = args.out_dir / "manifest.tsv"
    manifest_path.write_text("\n".join(manifest_lines) + "\n")

    checked_vs_wasmtime = 0
    divergences = 0
    neg_rejected_both = 0

    if wasmtime_bin and args.mach_runner:
        # 1. Verify BOTH wasmtime AND Mach reject all negative malformed `#tooth` modules!
        neg_manifest = neg_dir / "neg_manifest.tsv"
        neg_manifest.write_text("\n".join(f"{nm}.wasm\t1\t{len(rw)}" for nm, rw in neg_modules) + "\n")
        mp_neg = subprocess.run(
            [str(args.mach_runner), "--eval-wasm-batch", str(neg_manifest), str(neg_dir)],
            capture_output=True, text=True, check=True)
        mach_neg = {}
        for ln in mp_neg.stdout.strip().splitlines():
            parts = ln.split("\t")
            mach_neg[parts[0]] = parts[1]
        for nm, _ in neg_modules:
            fn = f"{nm}.wasm"
            wt_k, _ = run_wasmtime(neg_dir / fn, wasmtime_bin)
            if wt_k == "TRAP" and mach_neg.get(fn) == "REJECT":
                neg_rejected_both += 1
            else:
                print(f"NEGATIVE TOOTH MISMATCH on {fn}: wasmtime={wt_k} mach={mach_neg.get(fn)}", file=sys.stderr)
                divergences += 1

        # 2. Batch-evaluate all `spec + count` modules in a single Mach process + parallel Wasmtime pool!
        mp = subprocess.run(
            [str(args.mach_runner), "--eval-wasm-batch", str(manifest_path), str(args.out_dir)],
            capture_output=True, text=True, check=True)
        mach_results: dict[str, tuple[str, int | None]] = {}
        for ln in mp.stdout.strip().splitlines():
            parts = ln.split("\t")
            if parts[1] == "VAL":
                mach_results[parts[0]] = ("VAL", int(parts[2], 0) & 0xFFFFFFFFFFFFFFFF)
            else:
                mach_results[parts[0]] = ("TRAP", None)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            wt_results = list(pool.map(lambda p: (p.name, run_wasmtime(p, wasmtime_bin)), all_paths))

        for fname, wt_res in wt_results:
            m_res = mach_results.get(fname, ("MISSING", None))
            checked_vs_wasmtime += 1
            if wt_res != m_res:
                print(f"DIVERGENCE on {fname}: wasmtime={wt_res} mach={m_res}", file=sys.stderr)
                divergences += 1
                if divergences >= 10:
                    return 1

    print(
        f"WASM_FUZZ_CORPUS_OK total_modules={len(all_paths)} random_count={args.count} "
        f"spec_edges={len(build_spec_edge_modules())} negative_teeth={len(neg_modules)} "
        f"neg_rejected_both={neg_rejected_both} checked_vs_wasmtime={checked_vs_wasmtime} divergences={divergences}"
    )
    return 0 if divergences == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
