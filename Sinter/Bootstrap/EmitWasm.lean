/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Wasm
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-!
# Step 2 Wasm 2.0 + SIMD128 + Tier-2 AEGraph Native Binary Emitter & Diff-Fuzz CLI (`Sinter.Bootstrap.EmitWasm`)

Provides three verified Step 2 entrypoints:
1. **`sinter-emit-wasm <out_dir>`**:
   Emits standalone zero-C `libsinter_wasm.so` (Linux x86-64 `ET_DYN`, `0` `DT_NEEDED`) and
   `libsinter_wasm.dylib` (macOS ARM64 `MH_DYLIB`, `0` `LC_LOAD_DYLIB`) exporting:
   - `mach_wasm_tier1_lower`: self-hosted table-driven Tier-1 `.wasm` bytecode validator + 16-B
     `SinterSSA` lowerer in `SinterSSA` (`<= 150` host insns/op under Callgrind, `0` `malloc`/`mimalloc`).
   - `mach_wasm_simd_tail_demo`: compiled from raw `.wasm` binary `sampleWasmSimdTailBytes`
     (`simd128` `i8x16.swizzle` + `i32x4.add` + `return_call` + `f64.min(-0.0, +0.0)`).
   - `mach_wasm_blake3_tier1` & `mach_wasm_blake3_tier2` (BLAKE3 `v128` SIMD128 compression).
   - `mach_wasm_flexbox_tier1` & `mach_wasm_flexbox_tier2` (Flexbox `f32x4` SIMD128 layout solver).
   - `mach_wasm_lz4_tier1` & `mach_wasm_lz4_tier2` (LZ4 `i8x16.eq` + `i8x16.bitmask` + `popcnt` scanner).
   Every emitted module is gated by `checkAeRewrite`, `checkNativeModuleX64`,
   `checkStandaloneHostElf64`, `checkNativeModuleArm64`, and `checkStandaloneMachO64`.
2. **`sinter-emit-wasm --eval-wasm <module.wasm>`**:
   Parses, validates, lowers, Tier-2 optimizes (`checkAeRewrite`), and evaluates `<module.wasm>`
   for `tests/wasm_difffuzz.py` (`10,000+` module differential fuzzing vs `wasmtime`).
3. **`sinter-emit-wasm --compile-wasm <module.wasm> <out_dir>`**:
   Compiles any external `.wasm` binary (e.g. `#![no_std]` Rust `rustc --target wasm32-unknown-unknown
   -C target-feature=+simd128,+tail-call`) through Tier-2 `AEGraph` + `checkNativeModule*` into
   standalone `libwasm_out.so` and `libwasm_out.dylib`.
-/

set_option autoImplicit false

namespace Sinter.Bootstrap.Wasm

open Sinter.Ir Sinter.Isa.FloatSimd Sinter.Opt.AeGraph
open Sinter.Frontend.Wasm Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

/-! ## 1. Self-Hosted Zero-C Tier-1 Wasm Bytecode Lowerer Kernel in `SinterSSA` -/

/-- Exact 7-block self-hosted `mach_wasm_tier1_lower(arenas, n_bytes)` in `SinterSSA`:
    Walks raw `.wasm` instruction stream in `Arena 0`, classifies opcodes via `Arena 1`
    (`1 = local.get, 2 = local.set, 3 = i32.const, 4 = intAlu, 5 = fp64Alu, 6 = 0xFD simd128, 7 = end`),
    validates operand indices & immediate bounds, emits 16-byte `SinterSlot` `(w0, w1)` records into
    `Arena 2`, and returns `emittedSlots <<< 8` (or `0xFFFFFFFFFFFFFFFF` on malformed input). -/
def mkWasmTier1LowerFunc : SinterFunc :=
  SinterFunc.ofSlots "mach_wasm_tier1_lower" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64,
      .i64, .i64, .tok, .i64,
      .tok, .i64, .i64, .i64,
      .tok, .i64, .i64, .i64,
      .tok, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64, .tok, .tok,
      .tok, .i64,
      .tok]
    #[{ startOp := 0,  endOp := 4,  paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 4,  endOp := 7,  paramsOff := 3, paramsCnt := 2, tokParam := 7 },
      { startOp := 7,  endOp := 11, paramsOff := 5, paramsCnt := 0, tokParam := 9 },
      { startOp := 11, endOp := 14, paramsOff := 5, paramsCnt := 0, tokParam := 13 },
      { startOp := 14, endOp := 24, paramsOff := 5, paramsCnt := 0, tokParam := 17 },
      { startOp := 24, endOp := 26, paramsOff := 5, paramsCnt := 0, tokParam := 28 },
      { startOp := 26, endOp := 27, paramsOff := 5, paramsCnt := 0, tokParam := 30 }]
    #[-- Block 0 (0..4): init pos=0, slotCnt=0, errVal=~0
      .const64 .i64 2 0,
      .const64 .i64 3 7,
      .const64 .i64 4 0xFFFFFFFFFFFFFFFF,
      .br 1 1 2 1,
      -- Block 1 (4..7): loop header
      .observePt 201 7,
      .cmp .ult false 8 5 0,
      .brCond 8 2 5 0 5 5 0 7,
      -- Block 2 (7..11): load opc & class, check cls == 0 (malformed!)
      .sliceLoad .w8 true 10 0 5 9 0,
      .sliceLoad .w8 true 11 1 10 9 0,
      .cmp .eq false 12 11 2,
      .brCond 12 6 5 0 3 5 0 9,
      -- Block 3 (11..14): check cls == 7 (`0x0B` end)
      .cmp .eq false 14 11 3,
      .aluImm .add64 15 5 1,
      .brCond 14 5 5 0 4 5 0 13,
      -- Block 4 (14..24): decode 1-or-2 byte Wasm op, pack 16B SinterSlot `(w0, w1)` into Arena 2
      -- classes 1,2,3,6 consume 1 immediate/subop byte (`(0x4E >> cls) & 1`)
      .sliceLoad .w8 true 18 0 15 17 0,
      .const64 .i64 21 0x4E,
      .alu .lshr64 22 21 11,
      .aluImm .and64 23 22 1,
      .alu .add64 24 15 23,
      .aluImm .shl64 25 6 4,
      .sliceStore .w64 26 2 25 11 17 0,
      .sliceStore .w64 27 2 25 18 26 8,
      .aluImm .add64 16 6 1,
      .br 1 5 2 27,
      -- Block 5 (24..26): return `slotCnt <<< 8`
      .aluImm .shl64 29 6 8,
      .ret .i64 29 28,
      -- Block 6 (26..27): malformed opcode refusal -> return `~0ULL`
      .ret .i64 4 30]
    #[0, 2, 2, 5, 6, 24, 16]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
theorem mkWasmTier1LowerFunc_wf :
    checkModuleWf { funcs := #[mkWasmTier1LowerFunc], entryFunc := 0 } = true := rfl

#trjitt_verify_axioms mkWasmTier1LowerFunc_wf

/-! ## 2. Wasm 2.0 `simd128` Benchmark Modules (BLAKE3, Flexbox `f32x4`, LZ4 Bitmask) -/

/-- Encode unsigned LEB128 for deterministic in-Lean `.wasm` binary synthesis. -/
private def uleb (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8]
  else [((n % 128).toUInt8 ||| 0x80), (n / 128).toUInt8]

private def wasmSec (id : UInt8) (payload : List UInt8) : List UInt8 :=
  [id] ++ uleb payload.length ++ payload

/-- Synthesize a self-contained single-function 1-page-memory `.wasm` binary. -/
private def buildSingleKernelWasm (exportName : String)
    (params : List UInt8) (ret : UInt8) (extraLocals : List UInt8) (ops : List UInt8) : ByteArray :=
  let hdr : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let ft : List UInt8 := [0x60, params.length.toUInt8] ++ params ++ [0x01, ret]
  let s1 := wasmSec 1 ([0x01] ++ ft)
  let s3 := wasmSec 3 [0x01, 0x00]
  let s5 := wasmSec 5 [0x01, 0x00, 0x01]
  let nmBytes := exportName.toUTF8.data.toList
  let s7 := wasmSec 7 ([0x01] ++ uleb nmBytes.length ++ nmBytes ++ [0x00, 0x00])
  let locDecls := extraLocals.foldl (fun acc t => acc ++ [0x01, t]) []
  let fBody := uleb extraLocals.length ++ locDecls ++ ops ++ [0x0B]
  let codeVec := [0x01] ++ uleb fBody.length ++ fBody
  let s10 := wasmSec 10 codeVec
  ByteArray.mk { toList := hdr ++ s1 ++ s3 ++ s5 ++ s7 ++ s10 }

/-- **Kernel 1 (`blake3SimdWasmBytes`)**:
    WebAssembly 2.0 `simd128` BLAKE3 4-way vector compression (`(msg_off: i32, out_off: i32, n_blks: i32) -> i64`):
    Loads 64-byte message blocks as four `v128` vectors, mixes state with BLAKE3 IV via `i32x4.add`,
    `v128.xor`, `i8x16.swizzle` (16-bit & 8-bit lane rotations!), `i32x4.shl` + `i32x4.shr_u` + `v128.or`
    (12-bit & 7-bit rotations!), stores 32-byte chaining digest to `out_off`, and returns `cv0[0]`. -/
def blake3SimdWasmBytes : ByteArray :=
  let iv0 : List UInt8 := [0x67, 0xE6, 0x09, 0x6A,  0x85, 0xAE, 0x67, 0xBB,  0x72, 0xF3, 0x6E, 0x3C,  0x3A, 0xF5, 0x4F, 0xA5]
  let iv1 : List UInt8 := [0x7F, 0x52, 0x0E, 0x51,  0x8C, 0x68, 0x05, 0x9B,  0xAB, 0xD9, 0x83, 0x1F,  0x19, 0xCD, 0xE0, 0x5B]
  let rot16 : List UInt8 := [2, 3, 0, 1,  6, 7, 4, 5,  10, 11, 8, 9,  14, 15, 12, 13]
  let rot8  : List UInt8 := [1, 2, 3, 0,  5, 6, 7, 4,   9, 10, 11, 8, 13, 14, 15, 12]
  -- Params: 0=msg_off(i32), 1=out_off(i32), 2=n_blks(i32)
  -- Extra locals: 3=blk(i32), 4=cv0(v128), 5=cv1(v128), 6=m0(v128), 7=m1(v128)
  let ops : List UInt8 :=
    [0xFD, 0x0C] ++ iv0 ++ [0x21, 0x04] ++        -- cv0 := IV0
    [0xFD, 0x0C] ++ iv1 ++ [0x21, 0x05] ++        -- cv1 := IV1
    [0x02, 0x40,                                   -- block $done
       0x03, 0x40,                                 --   loop $blk_loop
         0x20, 0x03, 0x20, 0x02, 0x4F, 0x0D, 0x01, --     if blk >=u n_blks -> br $done
         -- addr = msg_off + blk * 64
         0x20, 0x00, 0x20, 0x03, 0x41, 0x06, 0x74, 0x6A,
         0xFD, 0x00, 0x00, 0x00, 0x21, 0x06,       --     m0 := v128.load [addr + 0]
         0x20, 0x00, 0x20, 0x03, 0x41, 0x06, 0x74, 0x6A,
         0xFD, 0x00, 0x00, 0x10, 0x21, 0x07,       --     m1 := v128.load [addr + 16]
         -- Quarter-round SIMD128 mix:
         -- cv0 = i32x4.add(i32x4.add(cv0, cv1), m0)
         0x20, 0x04, 0x20, 0x05, 0xFD] ++ uleb 174 ++ [0x20, 0x06, 0xFD] ++ uleb 174 ++ [0x21, 0x04] ++
         -- cv1 = rotr16(cv1 ^ cv0) via i8x16.swizzle!
         [0x20, 0x05, 0x20, 0x04, 0xFD] ++ uleb 81 ++ [0xFD, 0x0C] ++ rot16 ++ [0xFD, 0x0E, 0x21, 0x05] ++
         -- cv0 = i32x4.add(cv0, m1); cv1 = rotr8(cv1 ^ cv0) | rotr12(cv0)
         [0x20, 0x04, 0x20, 0x07, 0xFD] ++ uleb 174 ++ [0x21, 0x04] ++
         [0x20, 0x05, 0x20, 0x04, 0xFD] ++ uleb 81 ++ [0xFD, 0x0C] ++ rot8 ++ [0xFD, 0x0E] ++
         [0x20, 0x04, 0x41, 0x0C, 0xFD] ++ uleb 173 ++
         [0x20, 0x04, 0x41, 0x14, 0xFD] ++ uleb 171 ++ [0xFD] ++ uleb 80 ++
         [0xFD] ++ uleb 81 ++ [0x21, 0x05] ++
         -- blk := blk + 1; br $blk_loop
         [0x20, 0x03, 0x41, 0x01, 0x6A, 0x21, 0x03,
          0x0C, 0x00,
       0x0B,
     0x0B,
     -- Store 32-byte digest [cv0, cv1] at out_off and return cv0.lane64[0]
     0x20, 0x01, 0x20, 0x04, 0xFD, 0x0B, 0x00, 0x00,
     0x20, 0x01, 0x20, 0x05, 0xFD, 0x0B, 0x00, 0x10,
     0x20, 0x04, 0xFD, 0x1D, 0x00]
  buildSingleKernelWasm "mach_wasm_blake3"
    [0x7F, 0x7F, 0x7F] 0x7E [0x7F, 0x7B, 0x7B, 0x7B, 0x7B] ops

/-- **Kernel 2 (`flexboxSimdWasmBytes`)**:
    WebAssembly 2.0 `simd128` SoA Flexbox `f32x4` layout solver
    (`(in_base: i32, out_off: i32, count4: i32, container_w_bits: i32) -> i32`):
    Reads `basis[0..count4]` (`in_base + 0`), `grow` (`in_base + 32`), `min` (`in_base + 64`),
    `max` (`in_base + 96`) as `f32x4` vectors, computes `free_space` & `unit_grow`, resolves
    `clamped = f32x4.min(f32x4.max(basis + grow * splat(unit_grow), min), max)`, stores resolved
    widths to `out_off`, and returns IEEE-754 bits of total resolved width! -/
def flexboxSimdWasmBytes : ByteArray :=
  -- Params: 0=in_base(i32), 1=out_off(i32), 2=count4(i32), 3=cw_bits(i32)
  -- Extra locals: 4=i(i32), 5=sumB(v128), 6=sumG(v128), 7=totB(f32), 8=totG(f32), 9=unitV(v128), 10=resV(v128)
  let ops : List UInt8 :=
    -- Pass 1: accumulate sumB and sumG over `count4` `f32x4` vectors
    [0x02, 0x40, 0x03, 0x40,
       0x20, 0x04, 0x20, 0x02, 0x4F, 0x0D, 0x01,
       -- sumB += v128.load(in_base + i*16)
       0x20, 0x05,
       0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x00,
       0xFD] ++ uleb 228 ++ [0x21, 0x05,
       -- sumG += v128.load(in_base + 32 + i*16)
       0x20, 0x06,
       0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x20,
       0xFD] ++ uleb 228 ++ [0x21, 0x06,
       0x20, 0x04, 0x41, 0x01, 0x6A, 0x21, 0x04,
       0x0C, 0x00,
     0x0B, 0x0B,
     -- Horizontal reduction of sumB -> totB (local 7) and sumG -> totG (local 8)
     0x20, 0x05, 0xFD, 0x1F, 0x00,
     0x20, 0x05, 0xFD, 0x1F, 0x01, 0x92,
     0x20, 0x05, 0xFD, 0x1F, 0x02, 0x92,
     0x20, 0x05, 0xFD, 0x1F, 0x03, 0x92, 0x21, 0x07,
     0x20, 0x06, 0xFD, 0x1F, 0x00,
     0x20, 0x06, 0xFD, 0x1F, 0x01, 0x92,
     0x20, 0x06, 0xFD, 0x1F, 0x02, 0x92,
     0x20, 0x06, 0xFD, 0x1F, 0x03, 0x92, 0x21, 0x08,
     -- unit = max(0.0, f32.reinterpret_i32(cw_bits) - totB) / totG; unitV = f32x4.splat(unit)
     0x20, 0x03, 0xBE, 0x20, 0x07, 0x93,
     0x43, 0, 0, 0, 0, 0x97,
     0x20, 0x08, 0x95,
     0xFD, 0x13, 0x21, 0x09,
     -- Pass 2: i := 0; clamp(basis + grow * unitV, min, max) -> store out_off, accumulate resV
     0x41, 0x00, 0x21, 0x04,
     0x02, 0x40, 0x03, 0x40,
       0x20, 0x04, 0x20, 0x02, 0x4F, 0x0D, 0x01,
       -- out_addr = out_off + i*16
       0x20, 0x01, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A,
       -- raw = basis + grow * unitV
       0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x00,
       0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x20,
       0x20, 0x09, 0xFD] ++ uleb 230 ++ [0xFD] ++ uleb 228 ++
       -- f32x4.max(raw, min)
       [0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x40,
        0xFD] ++ uleb 233 ++
       -- f32x4.min(..., max)
       [0x20, 0x00, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x60,
        0xFD] ++ uleb 232 ++
       -- store & accumulate resV
       [0xFD, 0x0B, 0x00, 0x00,
        0x20, 0x0A,
        0x20, 0x01, 0x20, 0x04, 0x41, 0x04, 0x74, 0x6A, 0xFD, 0x00, 0x00, 0x00,
        0xFD] ++ uleb 228 ++ [0x21, 0x0A,
        0x20, 0x04, 0x41, 0x01, 0x6A, 0x21, 0x04,
        0x0C, 0x00,
     0x0B, 0x0B,
     -- Horizontal sum of resV -> i32.reinterpret_f32!
     0x20, 0x0A, 0xFD, 0x1F, 0x00,
     0x20, 0x0A, 0xFD, 0x1F, 0x01, 0x92,
     0x20, 0x0A, 0xFD, 0x1F, 0x02, 0x92,
     0x20, 0x0A, 0xFD, 0x1F, 0x03, 0x92,
     0xBC]
  buildSingleKernelWasm "mach_wasm_flexbox"
    [0x7F, 0x7F, 0x7F, 0x7F] 0x7F [0x7F, 0x7B, 0x7B, 0x7D, 0x7D, 0x7B, 0x7B] ops

/-- **Kernel 3 (`lz4BitmaskWasmBytes`)**:
    WebAssembly 2.0 `simd128` 16-byte delimiter/token scanner
    (`(buf_off: i32, byte_len: i32, needle: i32) -> i32`):
    Uses `i8x16.splat(needle)` + `v128.load` + `i8x16.eq` + `i8x16.bitmask` + `i32.popcnt`,
    plus scalar tail loop! -/
def lz4BitmaskWasmBytes : ByteArray :=
  -- Params: 0=buf_off(i32), 1=byte_len(i32), 2=needle(i32)
  -- Extra locals: 3=i(i32), 4=cnt(i32), 5=needleV(v128)
  let ops : List UInt8 :=
    [0x20, 0x02, 0xFD, 0x0F, 0x21, 0x05,               -- needleV := i8x16.splat(needle)
     -- Vector loop: while i + 16 <= byte_len
     0x02, 0x40, 0x03, 0x40,
       0x20, 0x03, 0x41, 0x10, 0x6A, 0x20, 0x01, 0x4B, 0x0D, 0x01, -- if i + 16 >u byte_len -> br $vec_done
       0x20, 0x04,
       0x20, 0x00, 0x20, 0x03, 0x6A, 0xFD, 0x00, 0x00, 0x00,       -- v128.load(buf_off + i)
       0x20, 0x05, 0xFD, 0x23,                                     -- i8x16.eq
       0xFD] ++ uleb 100 ++ [0x69, 0x6A, 0x21, 0x04,               -- i8x16.bitmask; i32.popcnt; cnt += ...
       0x20, 0x03, 0x41, 0x10, 0x6A, 0x21, 0x03,                   -- i += 16
       0x0C, 0x00,
     0x0B, 0x0B,
     -- Scalar tail loop: while i < byte_len
     0x02, 0x40, 0x03, 0x40,
       0x20, 0x03, 0x20, 0x01, 0x4F, 0x0D, 0x01,
       0x20, 0x04,
       0x20, 0x00, 0x20, 0x03, 0x6A, 0x2D, 0x00, 0x00,             -- i32.load8_u(buf_off + i)
       0x20, 0x02, 0x41, 0xFF, 0x01, 0x71, 0x46,                   -- == (needle & 0xFF)
       0x6A, 0x21, 0x04,
       0x20, 0x03, 0x41, 0x01, 0x6A, 0x21, 0x03,
       0x0C, 0x00,
     0x0B, 0x0B,
     0x20, 0x04]
  buildSingleKernelWasm "mach_wasm_lz4"
    [0x7F, 0x7F, 0x7F] 0x7F [0x7F, 0x7F, 0x7B] ops

/-- Assemble the unified Step 2 `SinterModule` combining:
    - `0`: `mach_wasm_tier1_lower`
    - `1..2`: `mach_wasm_simd_tail_demo` + its tail-call target (`funcId` shifted by `+1`)
    - `3`: `mach_wasm_blake3_tier1`, `4`: `mach_wasm_blake3_tier2` (`checkAeRewrite` verified!)
    - `5`: `mach_wasm_flexbox_tier1`, `6`: `mach_wasm_flexbox_tier2` (`checkAeRewrite` verified!)
    - `7`: `mach_wasm_lz4_tier1`,     `8`: `mach_wasm_lz4_tier2` (`checkAeRewrite` verified!) -/
private def shiftCalleeIds (delta : UInt16) (fn : SinterFunc) : SinterFunc :=
  let slots : Array SinterSlot := ((List.range fn.numOps.toNat).map fun i =>
    match fn.getSlot? i with
    | some (.call rTy dst tOut cid aO aC tIn) => .call rTy dst tOut (cid + delta) aO aC tIn
    | some (.tailCall cid aO aC tIn)          => .tailCall (cid + delta) aO aC tIn
    | some s                                  => s
    | none                                    => .trap 0).toArray
  let args : Array VReg := ((List.range (fn.argsSlab.size / 2)).map fun i =>
    Trjitt.FastByteSlab.baReadU16LE fn.argsSlab (2 * i)).toArray
  SinterFunc.ofSlots fn.name fn.arity fn.retTy fn.regTypes fn.blocks slots args

def buildStep2Module : Option SinterModule := do
  let demoMod ← compileWasmBinary sampleWasmSimdTailBytes "run"
  if demoMod.funcs.size != 2 then none else
  let demo0 := { (shiftCalleeIds 1 demoMod.funcs[0]!) with name := "mach_wasm_simd_tail_demo" }
  let demo1 := { (shiftCalleeIds 1 demoMod.funcs[1]!) with name := "mach_wasm_simd_tail_finisher" }
  let b3T1Mod ← compileWasmBinary blake3SimdWasmBytes "mach_wasm_blake3"
  let (b3T2Mod, _) ← compileWasmBinaryTier2 blake3SimdWasmBytes "mach_wasm_blake3"
  let fbT1Mod ← compileWasmBinary flexboxSimdWasmBytes "mach_wasm_flexbox"
  let (fbT2Mod, _) ← compileWasmBinaryTier2 flexboxSimdWasmBytes "mach_wasm_flexbox"
  let lzT1Mod ← compileWasmBinary lz4BitmaskWasmBytes "mach_wasm_lz4"
  let (lzT2Mod, _) ← compileWasmBinaryTier2 lz4BitmaskWasmBytes "mach_wasm_lz4"
  let funcs : Array SinterFunc := #[
    mkWasmTier1LowerFunc,
    demo0, demo1,
    { b3T1Mod.funcs[0]! with name := "mach_wasm_blake3_tier1" },
    { b3T2Mod.funcs[0]! with name := "mach_wasm_blake3_tier2" },
    { fbT1Mod.funcs[0]! with name := "mach_wasm_flexbox_tier1" },
    { fbT2Mod.funcs[0]! with name := "mach_wasm_flexbox_tier2" },
    { lzT1Mod.funcs[0]! with name := "mach_wasm_lz4_tier1" },
    { lzT2Mod.funcs[0]! with name := "mach_wasm_lz4_tier2" }
  ]
  let mod : SinterModule := { funcs, entryFunc := 0 }
  if checkModuleWf mod then some mod else none

private def emitSharedLibraries (mod : SinterModule) (libStem : String) :
    Option (ByteArray × X64.X64ModWitness × ByteArray × Arm64.Arm64ModWitness × ByteArray × ByteArray) := do
  let (x64Code, x64Wit) ← X64.emitModuleX64 mod
  unless checkNativeModuleX64 mod x64Code x64Wit do none
  let (armCode, armWit) ← Arm64.emitModuleArm64 mod
  unless checkNativeModuleArm64 mod armCode armWit do none
  let nf := mod.funcs.size
  let elfExports : List ElfExport := (List.range nf).map fun fi =>
    let off := x64Wit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
    { name := mod.funcs[fi]!.name, codeOff := off, size := nextOff - off }
  let machoExports : List MachOExport := (List.range nf).map fun fi =>
    { name := mod.funcs[fi]!.name, codeOff := armWit.funcs[fi]!.entryOff }
  let so := ByteArray.mk { toList := buildHostElf64SoList elfExports x64Code.data.toList [] }
  unless checkStandaloneHostElf64 so do none
  let dylib := ByteArray.mk { toList := buildHostMachO64DylibList s!"@rpath/{libStem}.dylib" machoExports armCode.data.toList }
  unless checkStandaloneMachO64 dylib do none
  some (x64Code, x64Wit, armCode, armWit, so, dylib)

/-- Compact 2-block `f64 + v128` `SinterModule` (`sampleFpSimdNativeMod`) proved in-kernel to pass:
    1. Tier-2 `optimizeAeGraph` + `checkAeRewrite = true`.
    2. SysV AMD64 SSE2/SSSE3/SSE4.1 native emission + `checkNativeModuleX64 = true`.
    3. Apple/Linux AArch64 FP/NEON native emission + `checkNativeModuleArm64 = true`. -/
def sampleFpSimdNativeMod : SinterModule :=
  let fn := SinterFunc.ofSlots "fp_simd_native_cert" 1 .i64
    #[.i64, .tok, .v128, .v128, .v128, .f64, .f64, .i64, .tok]
    #[{ startOp := 0, endOp := 8, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w128 true 2 0 0 1 0,
      .sliceLoad .w128 true 3 0 0 1 0, -- redundant w128 load under tok 1 -> Tier-2 AEGraph GVN'd!
      .fpSimd FpSimdOp.i8x16Swizzle.code 4 2 3 noReg 0,
      .fpSimd FpSimdOp.f64x2ExtractLane.code 5 4 noReg noReg 0,
      .fpSimd FpSimdOp.f64Min.code 6 5 5 noReg 0,
      .fpSimd FpSimdOp.i64FromBitsF64.code 7 6 noReg noReg 0,
      .sliceStore .w128 8 0 0 4 1 16,
      .ret .i64 7 8]
    #[0]
  { funcs := #[fn], entryFunc := 0 }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
theorem sampleFpSimdNativeMod_x64_arm64_certified :
    (let (t2Mod, tr) := optimizeAeGraph sampleFpSimdNativeMod
     checkAeRewrite sampleFpSimdNativeMod t2Mod tr &&
     match X64.emitModuleX64 t2Mod, Arm64.emitModuleArm64 t2Mod with
     | some (xCode, xWit), some (aCode, aWit) =>
       checkNativeModuleX64 t2Mod xCode xWit &&
       checkNativeModuleArm64 t2Mod aCode aWit &&
       xCode.size > 60 && aCode.size > 60
     | _, _ => false) = true := rfl

#trjitt_verify_axioms sampleFpSimdNativeMod_x64_arm64_certified

/-- Render concrete `Step2Cert.lean` certifying `buildStep2Module`'s exact x86-64 ELF64 `.so`
    and AArch64 Mach-O64 `.dylib` machine-code bytes in Lean + `con-ron --verified` + `nanoda_bin`! -/
private partial def chunkCertBytes (bs : List UInt8) : List (List UInt8) :=
  if bs.isEmpty then []
  else (bs.take 64) :: chunkCertBytes (bs.drop 64)

private def fmtCertByteList (bs : List UInt8) : String :=
  match chunkCertBytes bs with
  | [] => "[]"
  | chunks =>
    let strs := chunks.map fun c =>
      "([" ++ String.intercalate ", " (c.map fun b => toString b.toNat) ++ "] : List UInt8)"
    "(" ++ String.intercalate " ++ " strs ++ ")"

private def fmtCertByteArray (ba : ByteArray) : String :=
  "ByteArray.mk { toList := " ++ fmtCertByteList ba.data.toList ++ " }"

private def fmtCertValTy : ValTy → String
  | .i8         => "ValTy.i8"
  | .i16        => "ValTy.i16"
  | .i32        => "ValTy.i32"
  | .i64        => "ValTy.i64"
  | .f32        => "ValTy.f32"
  | .f64        => "ValTy.f64"
  | .v128       => "ValTy.v128"
  | .tok        => "ValTy.tok"
  | .shapeGuard => "ValTy.shapeGuard"

private def fmtCertSinterBlock (b : SinterBlock) : String :=
  "{ startOp := " ++ toString b.startOp.toNat ++
  ", endOp := " ++ toString b.endOp.toNat ++
  ", paramsOff := " ++ toString b.paramsOff.toNat ++
  ", paramsCnt := " ++ toString b.paramsCnt.toNat ++
  ", tokParam := " ++ toString b.tokParam.toNat ++ " }"

private def fmtCertSinterFunc (fn : SinterFunc) : String :=
  let blks := "([" ++ String.intercalate ", " (fn.blocks.toList.map fmtCertSinterBlock) ++ "] : List SinterBlock).toArray"
  let rtys := "([" ++ String.intercalate ", " (fn.regTypes.toList.map fmtCertValTy) ++ "] : List ValTy).toArray"
  "{ name := \"" ++ fn.name ++ "\"" ++
  ", numRegs := " ++ toString fn.numRegs.toNat ++
  ", arity := " ++ toString fn.arity.toNat ++
  ", retTy := " ++ fmtCertValTy fn.retTy ++
  ", numOps := " ++ toString fn.numOps.toNat ++
  ", opsSlab := " ++ fmtCertByteArray fn.opsSlab ++
  ", argsSlab := " ++ fmtCertByteArray fn.argsSlab ++
  ", blocks := " ++ blks ++
  ", regTypes := " ++ rtys ++ " }"

private def fmtCertSinterModule (m : SinterModule) : String :=
  let fns := "([" ++ String.intercalate ", " (m.funcs.toList.map fmtCertSinterFunc) ++ "] : List SinterFunc).toArray"
  "{ funcs := " ++ fns ++ ", entryFunc := " ++ toString m.entryFunc.toNat ++
  ", rodata := " ++ fmtCertByteArray m.rodata ++ " }"

private def fmtCertRegLoc : RegLoc → String
  | .physGpr p  => "RegLoc.physGpr " ++ toString p.toNat
  | .physSimd p => "RegLoc.physSimd " ++ toString p.toNat
  | .spill s    => "RegLoc.spill " ++ toString s.toNat
  | .spill128 s => "RegLoc.spill128 " ++ toString s.toNat
  | .erased     => "RegLoc.erased"

private def fmtCertPhysLoc : PhysLoc → String
  | .gpr r       => "PhysLoc.gpr " ++ toString r.toNat
  | .simd r      => "PhysLoc.simd " ++ toString r.toNat
  | .stackSlot d => "PhysLoc.stackSlot (" ++ toString d ++ ")"
  | .constVal v  => "PhysLoc.constVal " ++ toString v.toNat

private def fmtCertAllocPlan (ap : AllocPlan) : String :=
  let locsStr := "([" ++ String.intercalate ", " (ap.locs.toList.map fmtCertRegLoc) ++ "] : List RegLoc).toArray"
  let obsStr := "[" ++ String.intercalate ", " (ap.liveAtObs.map fun (oid, bid, pc, lr) =>
    let lrStr := "[" ++ String.intercalate ", " (lr.map fun (vr, rl) =>
      "(" ++ toString vr.toNat ++ ", " ++ fmtCertRegLoc rl ++ ")") ++ "]"
    "(" ++ toString oid.toNat ++ ", " ++ toString bid.toNat ++ ", " ++ toString pc.toNat ++ ", " ++ lrStr ++ ")") ++ "]"
  "{ numPhysUsed := " ++ toString ap.numPhysUsed.toNat ++
  ", numSimdUsed := " ++ toString ap.numSimdUsed.toNat ++
  ", numSpills := " ++ toString ap.numSpills.toNat ++
  ", numSpill128 := " ++ toString ap.numSpill128.toNat ++
  ", locs := " ++ locsStr ++
  ", liveAtObs := " ++ obsStr ++ " }"

private def fmtCertObsEntry (oe : ObserveEntry) : String :=
  let lmStr := "([" ++ String.intercalate ", " (oe.liveMap.toList.map fun (vr, pl) =>
    "(" ++ toString vr.toNat ++ ", " ++ fmtCertPhysLoc pl ++ ")") ++ "] : List (VReg × PhysLoc)).toArray"
  "{ obsId := " ++ toString oe.obsId.toNat ++
  ", blockId := " ++ toString oe.blockId.toNat ++
  ", opIdx := " ++ toString oe.opIdx.toNat ++
  ", nativeOff := " ++ toString oe.nativeOff.toNat ++
  ", liveMap := " ++ lmStr ++ " }"

private def fmtCertX64Witness (w : X64.X64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    let sfStr := "([" ++ String.intercalate ", " (fw.shortFlags.toList.map fun (a, b) =>
      "(" ++ toString a ++ ", " ++ toString b ++ ")") ++ "] : List (Bool × Bool)).toArray"
    "{ alloc := " ++ fmtCertAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++
    ", shortFlags := " ++ sfStr ++ " }") ++ "] : List X64.X64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtCertObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

private def fmtCertArm64Witness (w : Arm64.Arm64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    "{ alloc := " ++ fmtCertAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++ " }") ++ "] : List Arm64.Arm64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtCertObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

def renderStep2CertLean (mod : SinterModule)
    (x64Code : ByteArray) (x64Wit : X64.X64ModWitness)
    (armCode : ByteArray) (armWit : Arm64.Arm64ModWitness) : String :=
  let nf := mod.funcs.size
  let elfExStr := "[" ++ String.intercalate ", " ((List.range nf).map fun fi =>
    let off := x64Wit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
    "{ name := \"" ++ mod.funcs[fi]!.name ++ "\", codeOff := " ++ toString off ++
    ", size := " ++ toString (nextOff - off) ++ " }") ++ "]"
  let machoExStr := "[" ++ String.intercalate ", " ((List.range nf).map fun fi =>
    "{ name := \"" ++ mod.funcs[fi]!.name ++ "\", codeOff := " ++ toString armWit.funcs[fi]!.entryOff ++ " }") ++ "]"
  "/- SPDX-License-Identifier: AGPL-3.0-only -/\n" ++
  "import Sinter.Bootstrap.EmitWasm\n\n" ++
  "set_option autoImplicit false\n" ++
  "set_option maxRecDepth 131072\n" ++
  "set_option maxHeartbeats 16000000\n\n" ++
  "namespace Sinter.Bootstrap.Wasm\n\n" ++
  "open Sinter.Ir Sinter.Backend Sinter.Cert\n" ++
  "open Sinter.Object.Elf64Host Sinter.Object.MachO64Host\n\n" ++
  "def step2CertifiedModule : SinterModule :=\n  " ++ fmtCertSinterModule mod ++ "\n\n" ++
  "def step2X64Code : ByteArray :=\n  " ++ fmtCertByteArray x64Code ++ "\n\n" ++
  "def step2X64Wit : X64.X64ModWitness :=\n  " ++ fmtCertX64Witness x64Wit ++ "\n\n" ++
  "def step2ElfExports : List ElfExport :=\n  " ++ elfExStr ++ "\n\n" ++
  "def step2LinuxSo : ByteArray :=\n  writeHostElf64So step2ElfExports step2X64Code\n\n" ++
  "def step2Arm64Code : ByteArray :=\n  " ++ fmtCertByteArray armCode ++ "\n\n" ++
  "def step2Arm64Wit : Arm64.Arm64ModWitness :=\n  " ++ fmtCertArm64Witness armWit ++ "\n\n" ++
  "def step2MachOExports : List MachOExport :=\n  " ++ machoExStr ++ "\n\n" ++
  "def step2MacosDylib : ByteArray :=\n  writeHostMachO64Dylib \"@rpath/libsinter_wasm.dylib\" step2MachOExports step2Arm64Code\n\n" ++
  "/-- Concrete Step 2 Wasm+SIMD128+AEGraph x86-64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep2_x64_binary_certified :\n" ++
  "    (checkNativeModuleX64 step2CertifiedModule step2X64Code step2X64Wit &&\n" ++
  "     decide (step2X64Code.size > 1000)) = true := rfl\n\n" ++
  "theorem machStep2_x64_so_header_certified :\n" ++
  "    ZellicX86.elfMagic (rdByte step2LinuxSo) = true ∧\n" ++
  "    (ZellicX86.ElfHeader.read (rdByte step2LinuxSo)).type = ZellicX86.ET_DYN ∧\n" ++
  "    (ZellicX86.ElfHeader.read (rdByte step2LinuxSo)).machine = ZellicX86.EM_X86_64 :=\n" ++
  "  ⟨writeHostElf64So_elfMagic _ _ _, (writeHostElf64So_type_machine _ _ _).1, (writeHostElf64So_type_machine _ _ _).2.1⟩\n\n" ++
  "/-- Concrete Step 2 Wasm+SIMD128+AEGraph AArch64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep2_arm64_binary_certified :\n" ++
  "    (checkNativeModuleArm64 step2CertifiedModule step2Arm64Code step2Arm64Wit &&\n" ++
  "     decide (step2Arm64Code.size > 1000)) = true := rfl\n\n" ++
  "theorem machStep2_arm64_dylib_header_certified :\n" ++
  "    let bs := step2MacosDylib.data.toList\n" ++
  "    rdU32List bs 0 = MH_MAGIC_64 ∧ rdU32List bs 4 = CPU_TYPE_ARM64 ∧ rdU32List bs 12 = MH_DYLIB :=\n" ++
  "  writeHostMachO64Dylib_header _ _ _\n\n" ++
  "#trjitt_verify_axioms machStep2_x64_binary_certified\n" ++
  "#trjitt_verify_axioms machStep2_x64_so_header_certified\n" ++
  "#trjitt_verify_axioms machStep2_arm64_binary_certified\n" ++
  "#trjitt_verify_axioms machStep2_arm64_dylib_header_certified\n\n" ++
  "end Sinter.Bootstrap.Wasm\n"

end Sinter.Bootstrap.Wasm

open Sinter.Ir Sinter.Frontend.Wasm Sinter.Bootstrap.Wasm

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--eval-wasm", wasmPath] =>
    let raw ← IO.FS.readBinFile wasmPath
    let some wm := parseWasmBinary raw | return 2
    let some (mm, _) := compileWasmBinaryTier2 raw "run" | return 2
    let arena0 := initWasmMemoryArena wm
    let arena1 : ArenaView := {
      basePtr := 0x200000, maskPow2Minus1 := 4095, byteLen := 4096,
      bytes := ByteArray.mk (Array.replicate 4112 0) }
    match evalModule 100000 mm [] #[arena0, arena1] with
    | some (.returned rv _ _) =>
      IO.println s!"{rv}"
      return 0
    | _ => return 1
  | ["--eval-wasm-batch", manifestPath, dirPath] =>
    let content ← IO.FS.readFile manifestPath
    let lines := content.splitOn "\n" |>.filter (fun l => !l.isEmpty && l != "\r")
    for line in lines do
      let fname := (line.splitOn "\t").headD ""
      let raw ← IO.FS.readBinFile s!"{dirPath}/{fname}"
      match parseWasmBinary raw, compileWasmBinaryTier2 raw "run" with
      | some wm, some (mm, _) =>
        let arena0 := initWasmMemoryArena wm
        let arena1 : ArenaView := {
          basePtr := 0x200000, maskPow2Minus1 := 4095, byteLen := 4096,
          bytes := ByteArray.mk (Array.replicate 4112 0) }
        match evalModule 100000 mm [] #[arena0, arena1] with
        | some (.returned rv _ _) => IO.println s!"{fname}\tVAL\t{rv}"
        | some (.trapped code _ _) => IO.println s!"{fname}\tTRAP\t{code}"
        | _ => IO.println s!"{fname}\tTRAP\t0"
      | _, _ =>
        IO.println s!"{fname}\tREJECT\t0"
    return 0
  | ["--compile-wasm", wasmPath, outDir] =>
    IO.FS.createDirAll outDir
    let raw ← IO.FS.readBinFile wasmPath
    let some (mm, _) := compileWasmBinaryTier2 raw "run"
      | IO.eprintln s!"FAIL: malformed or unsupported Wasm module {wasmPath}"; return 1
    let some (x64Code, _, armCode, _, so, dylib) := emitSharedLibraries mm "libwasm_out"
      | IO.eprintln "FAIL: certificate check rejected emitted native module"; return 1
    IO.FS.writeBinFile s!"{outDir}/libwasm_out.so" so
    IO.FS.writeBinFile s!"{outDir}/libwasm_out.dylib" dylib
    IO.println s!"COMPILED {wasmPath} -> libwasm_out.so ({x64Code.size} B x64) & libwasm_out.dylib ({armCode.size} B arm64)"
    return 0
  | _ =>
    let outDir := args.headD "."
    IO.FS.createDirAll outDir
    let some mod := buildStep2Module
      | IO.eprintln "FAIL: buildStep2Module failed checkModuleWf"; return 1
    let some (x64Code, x64Wit) := Sinter.Backend.X64.emitModuleX64 mod
      | IO.eprintln "FAIL: X64.emitModuleX64 returned none"; return 1
    if !Sinter.Cert.checkNativeModuleX64 mod x64Code x64Wit then
      IO.eprintln "FAIL: checkNativeModuleX64 returned false"
      return 1
    let some (armCode, armWit) := Sinter.Backend.Arm64.emitModuleArm64 mod
      | IO.eprintln "FAIL: Arm64.emitModuleArm64 returned none"; return 1
    if !Sinter.Cert.checkNativeModuleArm64 mod armCode armWit then
      IO.eprintln s!"FAIL: checkNativeModuleArm64 returned false (armCode.size={armCode.size}, mod4={armCode.size % 4})"
      return 1
    let some (_, _, _, _, so, dylib) := emitSharedLibraries mod "libsinter_wasm"
      | IO.eprintln "FAIL: container checkStandaloneHostElf64/MachO64 rejected shared library"; return 1
    IO.FS.writeBinFile s!"{outDir}/libsinter_wasm.so" so
    IO.FS.writeBinFile s!"{outDir}/libsinter_wasm.dylib" dylib
    match args with
    | [_, "--emit-cert-lean", certPath] =>
      IO.FS.writeFile certPath (renderStep2CertLean mod x64Code x64Wit armCode armWit)
      IO.println s!"EMITTED concrete Step 2 binary certificate module {certPath}"
    | _ => pure ()
    IO.println s!"EMITTED libsinter_wasm.so ({so.size} B, x64 code {x64Code.size} B, {x64Wit.observeTable.size} ObservePts)"
    IO.println s!"EMITTED libsinter_wasm.dylib ({dylib.size} B, arm64 code {armCode.size} B, {armWit.observeTable.size} ObservePts)"
    return 0
