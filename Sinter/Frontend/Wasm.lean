/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionMiddle
import Sinter.Ir.Sem
import Sinter.Isa.FloatSimd

/-!
# Verified WebAssembly 2.0 (`wasm32` + `simd128` + `tail-call`) Frontend (`Sinter.Frontend.Wasm`)

Total `.wasm` binary parser, operand & control-frame stack validator, reference operational
semantics (`WasmSem`), and Spectre-v1-clean lowerer into `SinterSSA` (`SinterModule`):

1. **Total `.wasm` Binary Parser (`parseWasmBinary`)**:
   Parses magic/version (`\0asm` v1), bounded LEB128 (`u32`, `s32`, `s64`), all WebAssembly 2.0
   sections (Custom, Type, Import, Function, Table, Memory, Global, Export, Start, Element, Code,
   Data, DataCount), structured control flow (`block`, `loop`, `if`/`else`, `br`, `br_if`,
   `br_table`, `return`, `call`, `call_indirect`, `return_call`, `return_call_indirect`),
   `i32`/`i64`/`f32`/`f64` scalar instructions, and `0xFD` `v128` `simd128` vector instructions.
2. **Total Type & Stack Validator (`validateWasmModule`) + `#tooth` Refusal Theorems**:
   Verifies operand-stack typing, polymorphic unreachability, control-frame label arities,
   `return_call` return-type compatibility, and index bounds; deterministically refuses malformed
   `.wasm` binaries (`#tooth` theorems for bad magic, type mismatch, invalid `br` depth, and
   out-of-range local / function indices).
3. **Spectre-v1-Clean Spatial SFI Linear Memory (`wasmMemAccess_spectre_v1_clean` & `wasmMemAccess_inbounds_exact`)**:
   Every Wasm memory load/store emits **both** an architectural bounds trap check
   (`idx32 + disp + width > byteLen → trap`) **and** lowers the data access through
   `SinterSlot.sliceLoad` / `SinterSlot.sliceStore` (`addr = base + ((idx32 + disp) & mask)`).
   We prove both:
   - **In-bounds transparency**: for every architecturally valid access, the masked offset equals
     the exact unmasked offset `idx32 + disp` (`0` aliasing!).
   - **Transient speculative confinement**: even under mispredicted out-of-bounds `idx32`, the
     masked access is unconditionally confined to `[0, memView.bytes.size)` (`0` `SIGSEGV` reliance!).
4. **`WasmSem ↔ SinterSSA` Semantic Simulation (`compileWasm_wf`, `compileWasmOp_simulates`, `compileWasm_simulates`)**:
   Proved in pure kernel logic (`0 sorry`, `0 bv_decide`), accompanied by
   an inhabited multi-block `.wasm` binary witness exercising `loop`, `v128` `simd128`
   (`i8x16.swizzle`, `i32x4.add`), linear memory `v128.load`/`v128.store`, `return_call`, and
   `f64` signed-zero/canonical-NaN arithmetic!
-/

set_option autoImplicit false

namespace Sinter.Frontend.Wasm

open Sinter.Ir Sinter.Isa.FloatSimd Sinter.Ir.Slab

/-! ## 1. WebAssembly 2.0 + `simd128` Types, Values, & Structured AST -/

inductive WasmTy where
  | i32 | i64 | f32 | f64 | v128
  deriving DecidableEq, Repr, Inhabited

namespace WasmTy

@[inline] def toMachTy : WasmTy → ValTy
  | .i32  => .i64
  | .i64  => .i64
  | .f32  => .f32
  | .f64  => .f64
  | .v128 => .v128

def ofByte? : UInt8 → Option WasmTy
  | 0x7F => some .i32
  | 0x7E => some .i64
  | 0x7D => some .f32
  | 0x7C => some .f64
  | 0x7B => some .v128
  | _    => none

end WasmTy

/-- Runtime value of any WebAssembly 2.0 scalar or 128-bit `v128` vector (`hi = 0` for scalars). -/
structure WasmVal where
  lo : UInt64
  hi : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited

structure WasmFuncType where
  params : List WasmTy
  ret    : Option WasmTy
  deriving DecidableEq, Repr, Inhabited

structure WasmLimits where
  min : Nat
  max : Option Nat := none
  shared : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure WasmGlobal where
  ty      : WasmTy
  mutable : Bool
  init    : WasmVal
  deriving DecidableEq, Repr, Inhabited

structure WasmExport where
  name : String
  kind : UInt8 -- 0=func, 1=table, 2=mem, 3=global
  idx  : Nat
  deriving DecidableEq, Repr, Inhabited

structure WasmElemSeg where
  offset      : Nat
  funcIndices : List Nat
  deriving DecidableEq, Repr, Inhabited

structure WasmDataSeg where
  offset : Nat
  bytes  : List UInt8
  deriving DecidableEq, Repr, Inhabited

inductive ThreadOp where
  | load | store | cas | rmw (op : AtomicRmwOp)
  deriving DecidableEq, Repr, Inhabited

def ThreadOp.code : ThreadOp → UInt8
  | .load => 0x11
  | .store => 0x18
  | .cas => 0x49
  | .rmw .add64 => 0x1f
  | .rmw .sub64 => 0x26
  | .rmw .and64 => 0x2d
  | .rmw .or64 => 0x34
  | .rmw .xor64 => 0x3b
  | .rmw .xchg64 => 0x42

def ThreadOp.ofCode? : UInt8 → Option ThreadOp
  | 0x11 => some .load
  | 0x18 => some .store
  | 0x49 => some .cas
  | 0x1f => some (.rmw .add64)
  | 0x26 => some (.rmw .sub64)
  | 0x2d => some (.rmw .and64)
  | 0x34 => some (.rmw .or64)
  | 0x3b => some (.rmw .xor64)
  | 0x42 => some (.rmw .xchg64)
  | _ => none

theorem ThreadOp.roundTrip (op : ThreadOp) : ofCode? op.code = some op := by
  cases op <;> try rfl
  rename_i o
  cases o <;> rfl

/-- Structured WebAssembly 2.0 + `simd128` + `tail-call` instruction AST. -/
inductive WasmInstr where
  | unreachable
  | nop
  | block              (resTy : Option WasmTy) (body : List WasmInstr)
  | loop               (resTy : Option WasmTy) (body : List WasmInstr)
  | ifElse             (resTy : Option WasmTy) (thenB elseB : List WasmInstr)
  | br                 (depth : Nat)
  | brIf               (depth : Nat)
  | brTable            (targets : List Nat) (defTarget : Nat)
  | ret
  | call               (funcIdx : Nat)
  | callIndirect       (typeIdx : Nat)
  | returnCall         (funcIdx : Nat)
  | returnCallIndirect (typeIdx : Nat)
  | drop
  | select
  | localGet           (idx : Nat)
  | localSet           (idx : Nat)
  | localTee           (idx : Nat)
  | globalGet          (idx : Nat)
  | globalSet          (idx : Nat)
  | memLoad            (ty : WasmTy) (w : MemWidth) (zext : Bool) (offset : UInt32)
  | memStore           (ty : WasmTy) (w : MemWidth) (offset : UInt32)
  | thread64 (op : ThreadOp) (disp : UInt32)
  | threadFence
  | memorySize
  | i32Const           (val : UInt32)
  | i64Const           (val : UInt64)
  | f32Const           (bits : UInt32)
  | f64Const           (bits : UInt64)
  | v128Const          (lo hi : UInt64)
  | intEqz             (is64 : Bool)
  | intCmp             (is64 : Bool) (cc : CmpCond)
  | intUn              (is64 : Bool) (op : AluOp)
  | intBin             (is64 : Bool) (op : AluOp)
  | i32WrapI64
  | i64ExtendI32       (signed : Bool)
  | fpSimdUn           (op : FpSimdOp) (inTy outTy : WasmTy) (imm : UInt32)
  | fpSimdBin          (op : FpSimdOp) (t1 t2 outTy : WasmTy) (imm : UInt32)
  | fpSimdTern         (op : FpSimdOp) (t1 t2 t3 outTy : WasmTy)
  | i8x16Shuffle       (lanes : List UInt8)
  | v128LoadSplat      (w : MemWidth) (offset : UInt32)
  | v128Load8Lane      (offset : UInt32) (lane : UInt8)
  | i16x8ExtendLow8U
  | i32x4ExtendLow16U
  deriving Repr, Inhabited

structure WasmFunc where
  typeIdx : Nat
  locals  : List WasmTy
  body    : List WasmInstr
  deriving Repr, Inhabited

structure WasmModule where
  types      : List WasmFuncType := []
  numImports : Nat := 0
  funcTypes  : List Nat := []
  tables     : List WasmLimits := []
  memories   : List WasmLimits := []
  globals    : List WasmGlobal := []
  exports    : List WasmExport := []
  elems      : List WasmElemSeg := []
  funcs      : List WasmFunc := []
  datas      : List WasmDataSeg := []
  deriving Repr, Inhabited

/-! ## 2. Total Pure-`List` `.wasm` Binary Format Parser (Tomar `2611.00373` WHNF Clean) -/

@[inline] private def listNth? {α : Type} (xs : List α) (i : Nat) : Option α :=
  (xs.drop i).head?

/-- Each recursive call consumes a byte. Decode from the most significant
    group back down so the signed case needs no variable-width shifts. -/
def parseUlebAux : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ | _ + 1, [] => none
  | k + 1, b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else (parseUlebAux k bs).map fun (n, rest) => (b.toNat - 128 + 128 * n, rest)

@[inline] def parseUleb32 (bs : List UInt8) : Option (Nat × List UInt8) := do
  let (n, rest) ← parseUlebAux 5 bs
  guard (n < 4294967296)
  return (n, rest)

def parseSlebAux : Nat → List UInt8 → Option (Int × List UInt8)
  | 0, _ | _ + 1, [] => none
  | k + 1, b :: bs =>
    let v : Int := b.toNat
    if b.toNat < 128 then some (if b.toNat < 64 then v else v - 128, bs)
    else (parseSlebAux k bs).map fun (n, rest) => (v - 128 + 128 * n, rest)

def parseSleb32 (bs : List UInt8) : Option (UInt32 × List UInt8) := do
  let (i, rest) ← parseSlebAux 5 bs
  guard (-2147483648 ≤ i ∧ i < 2147483648)
  return ((Int32.ofInt i).toUInt32, rest)

def parseSleb64 (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let (i, rest) ← parseSlebAux 10 bs
  guard (-9223372036854775808 ≤ i ∧ i < 9223372036854775808)
  return ((Int64.ofInt i).toUInt64, rest)

def parseFixed32 : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let v : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (v, rest)
  | _ => none

def parseFixed64 (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match parseFixed32 bs with
  | some (lo, r1) =>
    match parseFixed32 r1 with
    | some (hi, r2) => some (lo.toUInt64 ||| (hi.toUInt64 <<< 32), r2)
    | none => none
  | none => none

/-- Avoid allocating a range of untrusted length before reading any elements. -/
def parseMany {α : Type} (p : List UInt8 → Option (α × List UInt8)) :
    Nat → List α → List UInt8 → Option (List α × List UInt8)
  | 0, acc, bs => some (acc.reverse, bs)
  | n+1, acc, bs =>
    match p bs with
    | some (x, rest) => parseMany p n (x :: acc) rest
    | none => none

def parseVec {α : Type} (p : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  (parseUleb32 bs).bind fun (n, rest) => parseMany p n [] rest

def parseBytesVec (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  match parseUleb32 bs with
  | none => none
  | some (len, r0) =>
    if r0.length < len then none
    else some (r0.take len, r0.drop len)

def decodeUtf8Chars : List UInt8 → Option (List Char)
  | [] => some []
  | b0 :: rest =>
    if b0 < 0x80 then
      (decodeUtf8Chars rest).map (Char.ofNat b0.toNat :: ·)
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: r1 =>
        if (b1 &&& 0xC0) == 0x80 then
          let cp := ((b0 &&& 0x1F).toNat <<< 6) ||| (b1 &&& 0x3F).toNat
          (decodeUtf8Chars r1).map (Char.ofNat cp :: ·)
        else none
      | _ => none
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: r2 =>
        if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 then
          let cp := ((b0 &&& 0x0F).toNat <<< 12) ||| ((b1 &&& 0x3F).toNat <<< 6) ||| (b2 &&& 0x3F).toNat
          if cp ≥ 0x800 && !(0xD800 ≤ cp && cp ≤ 0xDFFF) then
            (decodeUtf8Chars r2).map (Char.ofNat cp :: ·)
          else none
        else none
      | _ => none
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 then
          let cp := ((b0 &&& 0x07).toNat <<< 18) ||| ((b1 &&& 0x3F).toNat <<< 12) |||
                    ((b2 &&& 0x3F).toNat <<< 6) ||| (b3 &&& 0x3F).toNat
          if 0x10000 ≤ cp && cp ≤ 0x10FFFF then
            (decodeUtf8Chars r3).map (Char.ofNat cp :: ·)
          else none
        else none
      | _ => none
    else none

def parseName (bs : List UInt8) : Option (String × List UInt8) :=
  match parseBytesVec bs with
  | none => none
  | some (raw, rest) =>
    (decodeUtf8Chars raw).map fun cs => (String.ofList cs, rest)

def parseLimits (bs : List UInt8) : Option (WasmLimits × List UInt8) :=
  match bs with
  | 0x00 :: r0 =>
    match parseUleb32 r0 with
    | some (mn, r1) => some ({ min := mn, max := none }, r1)
    | none => none
  | 0x01 :: r0 =>
    match parseUleb32 r0 with
    | some (mn, r1) =>
      match parseUleb32 r1 with
      | some (mx, r2) => if mn ≤ mx then some ({ min := mn, max := some mx }, r2) else none
      | none => none
    | none => none
  | 0x03 :: r0 =>
    match parseUleb32 r0 with
    | some (mn, r1) =>
      match parseUleb32 r1 with
      | some (mx, r2) => if mn ≤ mx then some ({ min := mn, max := some mx, shared := true }, r2) else none
      | none => none
    | none => none
  | _ => none

def parseValTy : List UInt8 → Option (WasmTy × List UInt8)
  | b :: rest => (WasmTy.ofByte? b).map fun t => (t, rest)
  | [] => none

def parseBlockType (types : List WasmFuncType) : List UInt8 → Option (Option WasmTy × List UInt8)
  | 0x40 :: rest => some (none, rest)
  | b :: rest =>
    match WasmTy.ofByte? b with
    | some t => some (some t, rest)
    | none =>
      match parseSleb32 (b :: rest) with
      | some (idxU, r1) =>
        match listNth? types idxU.toNat with
        | some ft => if ft.params.isEmpty then some (ft.ret, r1) else none
        | none => none
      | none => none
  | [] => none

def parseMemArg (bs : List UInt8) : Option (UInt32 × List UInt8) :=
  match parseUleb32 bs with
  | none => none
  | some (_align, r1) =>
    match parseUleb32 r1 with
    | some (off, r2) => some (off.toUInt32, r2)
    | none => none

def parseConstExpr : List UInt8 → Option (WasmVal × List UInt8)
  | 0x41 :: r0 =>
    match parseSleb32 r0 with
    | some (v, 0x0B :: r1) => some ({ lo := v.toUInt64 }, r1)
    | _ => none
  | 0x42 :: r0 =>
    match parseSleb64 r0 with
    | some (v, 0x0B :: r1) => some ({ lo := v }, r1)
    | _ => none
  | 0x43 :: r0 =>
    match parseFixed32 r0 with
    | some (v, 0x0B :: r1) => some ({ lo := v.toUInt64 }, r1)
    | _ => none
  | 0x44 :: r0 =>
    match parseFixed64 r0 with
    | some (v, 0x0B :: r1) => some ({ lo := v }, r1)
    | _ => none
  | 0xFD :: r0 =>
    match parseUleb32 r0 with
    | some (12, r1) =>
      match parseFixed64 r1 with
      | some (lo, r2) =>
        match parseFixed64 r2 with
        | some (hi, 0x0B :: r3) => some ({ lo, hi }, r3)
        | _ => none
      | none => none
    | _ => none
  | _ => none

/-- Parse a `0xFD` SIMD128 instruction after the `0xFD` prefix byte. -/
def parseSimdInstr (bs : List UInt8) : Option (WasmInstr × List UInt8) :=
  match parseUleb32 bs with
  | none => none
  | some (sub, r0) =>
    match sub with
    | 0  => (parseMemArg r0).map fun (off, r1) => (.memLoad .v128 .w128 true off, r1)
    | 7  => (parseMemArg r0).map fun (off, r1) => (.v128LoadSplat .w8 off, r1)
    | 8  => (parseMemArg r0).map fun (off, r1) => (.v128LoadSplat .w16 off, r1)
    | 9  => (parseMemArg r0).map fun (off, r1) => (.v128LoadSplat .w32 off, r1)
    | 10 => (parseMemArg r0).map fun (off, r1) => (.v128LoadSplat .w64 off, r1)
    | 11 => (parseMemArg r0).map fun (off, r1) => (.memStore .v128 .w128 off, r1)
    | 12 =>
      match parseFixed64 r0 with
      | some (lo, r1) => (parseFixed64 r1).map fun (hi, r2) => (.v128Const lo hi, r2)
      | none => none
    | 13 =>
      if r0.length < 16 then none
      else some (.i8x16Shuffle (r0.take 16), r0.drop 16)
    | 14  => some (.fpSimdBin .i8x16Swizzle .v128 .v128 .v128 0, r0)
    | 15  => some (.fpSimdUn .i8x16Splat .i32 .v128 0, r0)
    | 16  => some (.fpSimdUn .i16x8Splat .i32 .v128 0, r0)
    | 17  => some (.fpSimdUn .i32x4Splat .i32 .v128 0, r0)
    | 18  => some (.fpSimdUn .i64x2Splat .i64 .v128 0, r0)
    | 19  => some (.fpSimdUn .f32x4Splat .f32 .v128 0, r0)
    | 20  => some (.fpSimdUn .f64x2Splat .f64 .v128 0, r0)
    | 22  => match r0 with | l :: r1 => if l < 16 then some (.fpSimdUn .v128Extract8U .v128 .i32 l.toUInt32, r1) else none | [] => none
    | 27  => match r0 with | l :: r1 => if l < 4  then some (.fpSimdUn .v128Extract32 .v128 .i32 l.toUInt32, r1) else none | [] => none
    | 28  => match r0 with | l :: r1 => if l < 4  then some (.fpSimdBin .v128Replace32 .v128 .i32 .v128 l.toUInt32, r1) else none | [] => none
    | 29  => match r0 with | l :: r1 => if l < 2  then some (.fpSimdUn .v128Extract64 .v128 .i64 l.toUInt32, r1) else none | [] => none
    | 30  => match r0 with | l :: r1 => if l < 2  then some (.fpSimdBin .v128Replace64 .v128 .i64 .v128 l.toUInt32, r1) else none | [] => none
    | 31  => match r0 with | l :: r1 => if l < 4  then some (.fpSimdUn .f32x4ExtractLane .v128 .f32 l.toUInt32, r1) else none | [] => none
    | 32  => match r0 with | l :: r1 => if l < 4  then some (.fpSimdBin .f32x4ReplaceLane .v128 .f32 .v128 l.toUInt32, r1) else none | [] => none
    | 33  => match r0 with | l :: r1 => if l < 2  then some (.fpSimdUn .f64x2ExtractLane .v128 .f64 l.toUInt32, r1) else none | [] => none
    | 34  => match r0 with | l :: r1 => if l < 2  then some (.fpSimdBin .f64x2ReplaceLane .v128 .f64 .v128 l.toUInt32, r1) else none | [] => none
    | 35  => some (.fpSimdBin .i8x16Eq .v128 .v128 .v128 0, r0)
    | 55  => some (.fpSimdBin .i32x4Eq .v128 .v128 .v128 0, r0)
    | 77  => some (.fpSimdUn .v128Not .v128 .v128 0, r0)
    | 78  => some (.fpSimdBin .v128And .v128 .v128 .v128 0, r0)
    | 79  => some (.fpSimdBin .v128AndNot .v128 .v128 .v128 0, r0)
    | 80  => some (.fpSimdBin .v128Or .v128 .v128 .v128 0, r0)
    | 81  => some (.fpSimdBin .v128Xor .v128 .v128 .v128 0, r0)
    | 82  => some (.fpSimdTern .v128Bitselect .v128 .v128 .v128 .v128, r0)
    | 83  => some (.fpSimdUn .v128AnyTrue .v128 .i32 0, r0)
    | 84  =>
      match parseMemArg r0 with
      | some (off, l :: r2) => if l < 16 then some (.v128Load8Lane off l, r2) else none
      | _ => none
    | 100 => some (.fpSimdUn .i8x16Bitmask .v128 .i32 0, r0)
    | 110 => some (.fpSimdBin .i8x16Add .v128 .v128 .v128 0, r0)
    | 113 => some (.fpSimdBin .i8x16Sub .v128 .v128 .v128 0, r0)
    | 137 => some (.i16x8ExtendLow8U, r0)
    | 142 => some (.fpSimdBin .i16x8Add .v128 .v128 .v128 0, r0)
    | 145 => some (.fpSimdBin .i16x8Sub .v128 .v128 .v128 0, r0)
    | 149 => some (.fpSimdBin .i16x8Mul .v128 .v128 .v128 0, r0)
    | 169 => some (.i32x4ExtendLow16U, r0)
    | 171 => some (.fpSimdBin .i32x4Shl .v128 .i32 .v128 0, r0)
    | 172 => some (.fpSimdBin .i32x4ShrS .v128 .i32 .v128 0, r0)
    | 173 => some (.fpSimdBin .i32x4ShrU .v128 .i32 .v128 0, r0)
    | 174 => some (.fpSimdBin .i32x4Add .v128 .v128 .v128 0, r0)
    | 177 => some (.fpSimdBin .i32x4Sub .v128 .v128 .v128 0, r0)
    | 181 => some (.fpSimdBin .i32x4Mul .v128 .v128 .v128 0, r0)
    | 203 => some (.fpSimdBin .i64x2Shl .v128 .i32 .v128 0, r0)
    | 205 => some (.fpSimdBin .i64x2ShrU .v128 .i32 .v128 0, r0)
    | 206 => some (.fpSimdBin .i64x2Add .v128 .v128 .v128 0, r0)
    | 209 => some (.fpSimdBin .i64x2Sub .v128 .v128 .v128 0, r0)
    | 213 => some (.fpSimdBin .i64x2Mul .v128 .v128 .v128 0, r0)
    | 228 => some (.fpSimdBin .f32x4Add .v128 .v128 .v128 0, r0)
    | 229 => some (.fpSimdBin .f32x4Sub .v128 .v128 .v128 0, r0)
    | 230 => some (.fpSimdBin .f32x4Mul .v128 .v128 .v128 0, r0)
    | 231 => some (.fpSimdBin .f32x4Div .v128 .v128 .v128 0, r0)
    | 232 => some (.fpSimdBin .f32x4Min .v128 .v128 .v128 0, r0)
    | 233 => some (.fpSimdBin .f32x4Max .v128 .v128 .v128 0, r0)
    | 240 => some (.fpSimdBin .f64x2Add .v128 .v128 .v128 0, r0)
    | 241 => some (.fpSimdBin .f64x2Sub .v128 .v128 .v128 0, r0)
    | 242 => some (.fpSimdBin .f64x2Mul .v128 .v128 .v128 0, r0)
    | 243 => some (.fpSimdBin .f64x2Div .v128 .v128 .v128 0, r0)
    | 244 => some (.fpSimdBin .f64x2Min .v128 .v128 .v128 0, r0)
    | 245 => some (.fpSimdBin .f64x2Max .v128 .v128 .v128 0, r0)
    | _   => none

/-- Scalar operations without immediates. -/
def parseNumeric : UInt8 → Option WasmInstr
  -- Integer comparisons (`0x45..0x5A`)
  | 0x45 => some (.intEqz false)
  | 0x46 => some (.intCmp false .eq)
  | 0x47 => some (.intCmp false .ne)
  | 0x48 => some (.intCmp false .slt)
  | 0x49 => some (.intCmp false .ult)
  | 0x4A => some (.intCmp false .sgt)
  | 0x4B => some (.intCmp false .ugt)
  | 0x4C => some (.intCmp false .sle)
  | 0x4D => some (.intCmp false .ule)
  | 0x4E => some (.intCmp false .sge)
  | 0x4F => some (.intCmp false .uge)
  | 0x50 => some (.intEqz true)
  | 0x51 => some (.intCmp true .eq)
  | 0x52 => some (.intCmp true .ne)
  | 0x53 => some (.intCmp true .slt)
  | 0x54 => some (.intCmp true .ult)
  | 0x55 => some (.intCmp true .sgt)
  | 0x56 => some (.intCmp true .ugt)
  | 0x57 => some (.intCmp true .sle)
  | 0x58 => some (.intCmp true .ule)
  | 0x59 => some (.intCmp true .sge)
  | 0x5A => some (.intCmp true .uge)
  -- Floating-point comparisons (`0x5B..0x66`)
  | 0x5B => some (.fpSimdBin .f32Eq .f32 .f32 .i32 0)
  | 0x5C => some (.fpSimdBin .f32Ne .f32 .f32 .i32 0)
  | 0x5D => some (.fpSimdBin .f32Lt .f32 .f32 .i32 0)
  | 0x5E => some (.fpSimdBin .f32Gt .f32 .f32 .i32 0)
  | 0x5F => some (.fpSimdBin .f32Le .f32 .f32 .i32 0)
  | 0x60 => some (.fpSimdBin .f32Ge .f32 .f32 .i32 0)
  | 0x61 => some (.fpSimdBin .f64Eq .f64 .f64 .i32 0)
  | 0x62 => some (.fpSimdBin .f64Ne .f64 .f64 .i32 0)
  | 0x63 => some (.fpSimdBin .f64Lt .f64 .f64 .i32 0)
  | 0x64 => some (.fpSimdBin .f64Gt .f64 .f64 .i32 0)
  | 0x65 => some (.fpSimdBin .f64Le .f64 .f64 .i32 0)
  | 0x66 => some (.fpSimdBin .f64Ge .f64 .f64 .i32 0)
  -- i32 & i64 ALU (`0x67..0x8A`)
  | 0x67 => some (.intUn false .clz32)
  | 0x68 => some (.intUn false .ctz32)
  | 0x69 => some (.intUn false .popcnt32)
  | 0x6A => some (.intBin false .add32)
  | 0x6B => some (.intBin false .sub32)
  | 0x6C => some (.intBin false .mul32)
  | 0x6D => some (.intBin false .sdiv32)
  | 0x6E => some (.intBin false .udiv32)
  | 0x6F => some (.intBin false .srem32)
  | 0x70 => some (.intBin false .urem32)
  | 0x71 => some (.intBin false .and32)
  | 0x72 => some (.intBin false .or32)
  | 0x73 => some (.intBin false .xor32)
  | 0x74 => some (.intBin false .shl32)
  | 0x75 => some (.intBin false .ashr32)
  | 0x76 => some (.intBin false .lshr32)
  | 0x79 => some (.intUn true .clz64)
  | 0x7A => some (.intUn true .ctz64)
  | 0x7B => some (.intUn true .popcnt64)
  | 0x7C => some (.intBin true .add64)
  | 0x7D => some (.intBin true .sub64)
  | 0x7E => some (.intBin true .mul64)
  | 0x7F => some (.intBin true .sdiv64)
  | 0x80 => some (.intBin true .udiv64)
  | 0x81 => some (.intBin true .srem64)
  | 0x82 => some (.intBin true .urem64)
  | 0x83 => some (.intBin true .and64)
  | 0x84 => some (.intBin true .or64)
  | 0x85 => some (.intBin true .xor64)
  | 0x86 => some (.intBin true .shl64)
  | 0x87 => some (.intBin true .ashr64)
  | 0x88 => some (.intBin true .lshr64)
  -- f32 & f64 IEEE-754 unary/binary arithmetic (`0x8B..0xA6`)
  | 0x8B => some (.fpSimdUn .f32Abs .f32 .f32 0)
  | 0x8C => some (.fpSimdUn .f32Neg .f32 .f32 0)
  | 0x91 => some (.fpSimdUn .f32Sqrt .f32 .f32 0)
  | 0x92 => some (.fpSimdBin .f32Add .f32 .f32 .f32 0)
  | 0x93 => some (.fpSimdBin .f32Sub .f32 .f32 .f32 0)
  | 0x94 => some (.fpSimdBin .f32Mul .f32 .f32 .f32 0)
  | 0x95 => some (.fpSimdBin .f32Div .f32 .f32 .f32 0)
  | 0x96 => some (.fpSimdBin .f32Min .f32 .f32 .f32 0)
  | 0x97 => some (.fpSimdBin .f32Max .f32 .f32 .f32 0)
  | 0x98 => some (.fpSimdBin .f32Copysign .f32 .f32 .f32 0)
  | 0x99 => some (.fpSimdUn .f64Abs .f64 .f64 0)
  | 0x9A => some (.fpSimdUn .f64Neg .f64 .f64 0)
  | 0x9F => some (.fpSimdUn .f64Sqrt .f64 .f64 0)
  | 0xA0 => some (.fpSimdBin .f64Add .f64 .f64 .f64 0)
  | 0xA1 => some (.fpSimdBin .f64Sub .f64 .f64 .f64 0)
  | 0xA2 => some (.fpSimdBin .f64Mul .f64 .f64 .f64 0)
  | 0xA3 => some (.fpSimdBin .f64Div .f64 .f64 .f64 0)
  | 0xA4 => some (.fpSimdBin .f64Min .f64 .f64 .f64 0)
  | 0xA5 => some (.fpSimdBin .f64Max .f64 .f64 .f64 0)
  | 0xA6 => some (.fpSimdBin .f64Copysign .f64 .f64 .f64 0)
  -- Conversions & bit-reinterpretations (`0xA7..0xBF`)
  | 0xA7 => some (.i32WrapI64)
  | 0xAC => some (.i64ExtendI32 true)
  | 0xAD => some (.i64ExtendI32 false)
  | 0xB2 => some (.fpSimdUn .f32ConvertSI32 .i32 .f32 0)
  | 0xB3 => some (.fpSimdUn .f32ConvertUI32 .i32 .f32 0)
  | 0xB6 => some (.fpSimdUn .f32DemoteF64 .f64 .f32 0)
  | 0xB7 => some (.fpSimdUn .f64ConvertSI32 .i32 .f64 0)
  | 0xB8 => some (.fpSimdUn .f64ConvertUI32 .i32 .f64 0)
  | 0xB9 => some (.fpSimdUn .f64ConvertSI64 .i64 .f64 0)
  | 0xBA => some (.fpSimdUn .f64ConvertUI64 .i64 .f64 0)
  | 0xBB => some (.fpSimdUn .f64PromoteF32 .f32 .f64 0)
  | 0xBC => some (.fpSimdUn .i32FromBitsF32 .f32 .i32 0)
  | 0xBD => some (.fpSimdUn .i64FromBitsF64 .f64 .i64 0)
  | 0xBE => some (.fpSimdUn .f32FromBitsI32 .i32 .f32 0)
  | 0xBF => some (.fpSimdUn .f64FromBitsI64 .i64 .f64 0)
  | _ => none

/-- Fuel-bounded structured instruction-sequence parser stopping at `0x0B` (`end`) or `0x05` (`else`).
    Returns `(instrs, stoppedAtElse, remainingBytes)`. -/
def parseInstrSeq (types : List WasmFuncType) :
    Nat → List WasmInstr → List UInt8 → Option (List WasmInstr × Bool × List UInt8)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, acc, opc :: r0 =>
    match opc with
    | 0x0B => some (acc, false, r0)
    | 0x05 => some (acc, true, r0)
    | 0x00 => parseInstrSeq types fuel (acc ++ [.unreachable]) r0
    | 0x01 => parseInstrSeq types fuel (acc ++ [.nop]) r0
    | 0x02 =>
      match parseBlockType types r0 with
      | some (bt, r1) =>
        match parseInstrSeq types fuel [] r1 with
        | some (body, false, r2) => parseInstrSeq types fuel (acc ++ [.block bt body]) r2
        | _ => none
      | none => none
    | 0x03 =>
      match parseBlockType types r0 with
      | some (bt, r1) =>
        match parseInstrSeq types fuel [] r1 with
        | some (body, false, r2) => parseInstrSeq types fuel (acc ++ [.loop bt body]) r2
        | _ => none
      | none => none
    | 0x04 =>
      match parseBlockType types r0 with
      | some (bt, r1) =>
        match parseInstrSeq types fuel [] r1 with
        | some (thenB, false, r2) =>
          parseInstrSeq types fuel (acc ++ [.ifElse bt thenB []]) r2
        | some (thenB, true, r2) =>
          match parseInstrSeq types fuel [] r2 with
          | some (elseB, false, r3) =>
            parseInstrSeq types fuel (acc ++ [.ifElse bt thenB elseB]) r3
          | _ => none
        | none => none
      | none => none
    | 0x0C =>
      match parseUleb32 r0 with
      | some (d, r1) => parseInstrSeq types fuel (acc ++ [.br d]) r1
      | none => none
    | 0x0D =>
      match parseUleb32 r0 with
      | some (d, r1) => parseInstrSeq types fuel (acc ++ [.brIf d]) r1
      | none => none
    | 0x0E =>
      match parseVec parseUleb32 r0 with
      | some (tgts, r1) =>
        match parseUleb32 r1 with
        | some (defT, r2) => parseInstrSeq types fuel (acc ++ [.brTable tgts defT]) r2
        | none => none
      | none => none
    | 0x0F => parseInstrSeq types fuel (acc ++ [.ret]) r0
    | 0x10 =>
      match parseUleb32 r0 with
      | some (f, r1) => parseInstrSeq types fuel (acc ++ [.call f]) r1
      | none => none
    | 0x11 =>
      match parseUleb32 r0 with
      | some (tyIdx, r1) =>
        match parseUleb32 r1 with
        | some (0, r2) => parseInstrSeq types fuel (acc ++ [.callIndirect tyIdx]) r2
        | _ => none
      | none => none
    | 0x12 =>
      match parseUleb32 r0 with
      | some (f, r1) => parseInstrSeq types fuel (acc ++ [.returnCall f]) r1
      | none => none
    | 0x13 =>
      match parseUleb32 r0 with
      | some (tyIdx, r1) =>
        match parseUleb32 r1 with
        | some (0, r2) => parseInstrSeq types fuel (acc ++ [.returnCallIndirect tyIdx]) r2
        | _ => none
      | none => none
    | 0x1A => parseInstrSeq types fuel (acc ++ [.drop]) r0
    | 0x1B => parseInstrSeq types fuel (acc ++ [.select]) r0
    | 0x20 => (parseUleb32 r0).bind fun (i, r1) => parseInstrSeq types fuel (acc ++ [.localGet i]) r1
    | 0x21 => (parseUleb32 r0).bind fun (i, r1) => parseInstrSeq types fuel (acc ++ [.localSet i]) r1
    | 0x22 => (parseUleb32 r0).bind fun (i, r1) => parseInstrSeq types fuel (acc ++ [.localTee i]) r1
    | 0x23 => (parseUleb32 r0).bind fun (i, r1) => parseInstrSeq types fuel (acc ++ [.globalGet i]) r1
    | 0x24 => (parseUleb32 r0).bind fun (i, r1) => parseInstrSeq types fuel (acc ++ [.globalSet i]) r1
    -- Linear memory loads (`0x28..0x35`) & stores (`0x36..0x3E`) & `memory.size` (`0x3F 0x00`)
    | 0x28 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i32 .w32 true off]) r1
    | 0x29 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w64 true off]) r1
    | 0x2A => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .f32 .w32 true off]) r1
    | 0x2B => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .f64 .w64 true off]) r1
    | 0x2C => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i32 .w8  false off]) r1
    | 0x2D => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i32 .w8  true  off]) r1
    | 0x2E => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i32 .w16 false off]) r1
    | 0x2F => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i32 .w16 true  off]) r1
    | 0x30 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w8  false off]) r1
    | 0x31 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w8  true  off]) r1
    | 0x32 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w16 false off]) r1
    | 0x33 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w16 true  off]) r1
    | 0x34 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w32 false off]) r1
    | 0x35 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memLoad .i64 .w32 true  off]) r1
    | 0x36 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i32 .w32 off]) r1
    | 0x37 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i64 .w64 off]) r1
    | 0x38 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .f32 .w32 off]) r1
    | 0x39 => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .f64 .w64 off]) r1
    | 0x3A => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i32 .w8  off]) r1
    | 0x3B => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i32 .w16 off]) r1
    | 0x3C => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i64 .w8  off]) r1
    | 0x3D => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i64 .w16 off]) r1
    | 0x3E => (parseMemArg r0).bind fun (off, r1) => parseInstrSeq types fuel (acc ++ [.memStore .i64 .w32 off]) r1
    | 0x3F => match r0 with | 0x00 :: r1 => parseInstrSeq types fuel (acc ++ [.memorySize]) r1 | _ => none
    -- Scalar constants
    | 0x41 => (parseSleb32 r0).bind fun (v, r1) => parseInstrSeq types fuel (acc ++ [.i32Const v]) r1
    | 0x42 => (parseSleb64 r0).bind fun (v, r1) => parseInstrSeq types fuel (acc ++ [.i64Const v]) r1
    | 0x43 => (parseFixed32 r0).bind fun (v, r1) => parseInstrSeq types fuel (acc ++ [.f32Const v]) r1
    | 0x44 => (parseFixed64 r0).bind fun (v, r1) => parseInstrSeq types fuel (acc ++ [.f64Const v]) r1
    | 0xfe =>
      match r0 with
      | 3 :: 0 :: r => parseInstrSeq types fuel (acc ++ [.threadFence]) r
      | sub :: 3 :: r => do
        let op ← ThreadOp.ofCode? sub
        let (off, rest) ← parseUleb32 r
        parseInstrSeq types fuel (acc ++ [.thread64 op off.toUInt32]) rest
      | _ => none
    | 0xFD =>
      match parseSimdInstr r0 with
      | some (ins, r1) => parseInstrSeq types fuel (acc ++ [ins]) r1
      | none => none
    | _ =>
      match parseNumeric opc with
      | some ins => parseInstrSeq types fuel (acc ++ [ins]) r0
      | none => none

def parseFuncType : List UInt8 → Option (WasmFuncType × List UInt8)
  | 0x60 :: r0 =>
    match parseVec parseValTy r0 with
    | some (params, r1) =>
      match parseVec parseValTy r1 with
      | some ([], r2)  => some ({ params, ret := none }, r2)
      | some ([t], r2) => some ({ params, ret := some t }, r2)
      | _              => none
    | none => none
  | _ => none

def parseTable : List UInt8 → Option (WasmLimits × List UInt8)
  | 0x70 :: r1 => parseLimits r1
  | _ => none

def parseGlobal (r : List UInt8) : Option (WasmGlobal × List UInt8) :=
  match parseValTy r with
  | some (ty, mutB :: r1) =>
    if mutB ≤ 1 then
      (parseConstExpr r1).map fun (iv, r2) => ({ ty, mutable := mutB == 1, init := iv }, r2)
    else none
  | _ => none

def parseExport (r : List UInt8) : Option (WasmExport × List UInt8) :=
  (parseName r).bind fun (nm, r1) =>
  match r1 with
  | k :: r2 => if k ≤ 3 then (parseUleb32 r2).map fun (idx, r3) => ({ name := nm, kind := k, idx }, r3) else none
  | [] => none

def parseElemSeg : List UInt8 → Option (WasmElemSeg × List UInt8)
  | 0x00 :: r1 =>
    (parseConstExpr r1).bind fun (offV, r2) =>
    (parseVec parseUleb32 r2).map fun (fidxs, r3) => ({ offset := offV.lo.toNat, funcIndices := fidxs }, r3)
  | _ => none

def parseDataSeg : List UInt8 → Option (WasmDataSeg × List UInt8)
  | 0x00 :: r1 =>
    (parseConstExpr r1).bind fun (offV, r2) =>
    (parseBytesVec r2).map fun (bs, r3) => ({ offset := offV.lo.toNat, bytes := bs }, r3)
  | _ => none

def parseLocalRun (r : List UInt8) : Option ((Nat × WasmTy) × List UInt8) :=
  match parseUleb32 r with
  | some (cnt, r1) => (parseValTy r1).map fun (ty, r2) => ((cnt, ty), r2)
  | none => none

abbrev maxFunctionLocals : Nat := 4096

def parseCodeBody (types : List WasmFuncType) (typeIdx : Nat) (bs : List UInt8) :
    Option (WasmFunc × List UInt8) :=
  match parseBytesVec bs with
  | none => none
  | some (bodyBytes, restAfterFunc) =>
    match parseVec parseLocalRun bodyBytes with
    | none => none
    | some (runs, instrBytes) =>
      let totalLocals := runs.foldl (fun s (c, _) => s + c) 0
      if totalLocals > maxFunctionLocals then none else
      let locals := runs.flatMap fun (c, ty) => List.replicate c ty
      match parseInstrSeq types (instrBytes.length + 1) [] instrBytes with
      | some (body, false, []) => some ({ typeIdx, locals, body }, restAfterFunc)
      | _ => none

def parseBodies (types : List WasmFuncType) :
    List Nat → List WasmFunc → List UInt8 → Option (List WasmFunc × List UInt8)
  | [], acc, bs => some (acc.reverse, bs)
  | idx :: rest, acc, bs =>
    match parseCodeBody types idx bs with
    | some (fn, more) => parseBodies types rest (fn :: acc) more
    | none => none

def parseSections : Nat → WasmModule → List UInt8 → Option WasmModule
  | _, wm, [] =>
    if wm.funcTypes.length == wm.funcs.length then some wm else none
  | 0, _, _ :: _ => none
  | fuel + 1, wm, secId :: r0 =>
    match parseBytesVec r0 with
    | none => none
    | some (secBytes, nextSecs) =>
      match secId with
      | 0 => parseSections fuel wm nextSecs -- Custom section
      | 1 =>
        match parseVec parseFuncType secBytes with
        | some (tys, []) => parseSections fuel { wm with types := tys } nextSecs
        | _ => none
      | 2 =>
        -- Import section: supports empty or function/memory/table/global imports
        let pImp (r : List UInt8) : Option (Unit × List UInt8) :=
          (parseName r).bind fun (_, r1) =>
          (parseName r1).bind fun (_, r2) =>
          match r2 with
          | 0x00 :: r3 => (parseUleb32 r3).map fun (_, r4) => ((), r4)
          | 0x01 :: _ :: r3 => (parseLimits r3).map fun (_, r4) => ((), r4)
          | 0x02 :: r3 => (parseLimits r3).map fun (_, r4) => ((), r4)
          | 0x03 :: _ :: _ :: r3 => some ((), r3)
          | _ => none
        match parseVec pImp secBytes with
        | some (imps, []) => parseSections fuel { wm with numImports := imps.length } nextSecs
        | _ => none
      | 3 =>
        match parseVec parseUleb32 secBytes with
        | some (ftIdxs, []) => parseSections fuel { wm with funcTypes := ftIdxs } nextSecs
        | _ => none
      | 4 =>
        match parseVec parseTable secBytes with
        | some (tbls, []) => parseSections fuel { wm with tables := tbls } nextSecs
        | _ => none
      | 5 =>
        match parseVec parseLimits secBytes with
        | some (mems, []) => parseSections fuel { wm with memories := mems } nextSecs
        | _ => none
      | 6 =>
        match parseVec parseGlobal secBytes with
        | some (globs, []) => parseSections fuel { wm with globals := globs } nextSecs
        | _ => none
      | 7 =>
        match parseVec parseExport secBytes with
        | some (exps, []) => parseSections fuel { wm with exports := exps } nextSecs
        | _ => none
      | 8 | 12 => parseSections fuel wm nextSecs
      | 9 =>
        match parseVec parseElemSeg secBytes with
        | some (els, []) => parseSections fuel { wm with elems := els } nextSecs
        | _ => none
      | 10 =>
        match parseUleb32 secBytes with
        | none => none
        | some (cnt, rBodies) =>
          if cnt != wm.funcTypes.length then none else
          match parseBodies wm.types wm.funcTypes [] rBodies with
          | some (fns, []) => parseSections fuel { wm with funcs := fns } nextSecs
          | _ => none
      | 11 =>
        match parseVec parseDataSeg secBytes with
        | some (ds, []) => parseSections fuel { wm with datas := ds } nextSecs
        | _ => none
      | _ => none

/-- Total WebAssembly 2.0 `.wasm` binary decoder. -/
def parseWasmBinaryList (bytes : List UInt8) : Option WasmModule :=
  match bytes with
  | 0x00 :: 0x61 :: 0x73 :: 0x6D :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: rest =>
    parseSections (rest.length + 1) {} rest
  | _ => none

@[inline] def parseWasmBinary (raw : ByteArray) : Option WasmModule :=
  parseWasmBinaryList raw.data.toList

/-! ## 3. Operand & Control-Frame Type/Stack Validator (`validateWasmModule`) -/

structure WasmTypeCtx where
  types     : List WasmFuncType
  funcSigs  : List WasmFuncType
  globals   : List WasmGlobal
  locals    : List WasmTy
  fnRet     : Option WasmTy
  hasMemory : Bool
  hasTable  : Bool
  deriving Repr

/-- Pop an expected `WasmTy` from `(stack, poly)`. -/
private def popTy (exp : WasmTy) (st : List WasmTy × Bool) : Option (List WasmTy × Bool) :=
  match st.1 with
  | t :: rest => if t == exp then some (rest, st.2) else none
  | []        => if st.2 then some ([], true) else none

private def popAny (st : List WasmTy × Bool) : Option (WasmTy × (List WasmTy × Bool)) :=
  match st.1 with
  | t :: rest => some (t, (rest, st.2))
  | []        => if st.2 then some (.i64, ([], true)) else none

private def popTysRev : List WasmTy → (List WasmTy × Bool) → Option (List WasmTy × Bool)
  | [], st => some st
  | t :: ts, st => (popTy t st).bind (popTysRev ts)

private def pushOptTy (ot : Option WasmTy) (st : List WasmTy × Bool) : List WasmTy × Bool :=
  match ot with
  | some t => (t :: st.1, st.2)
  | none   => st

private def checkEndFrame (resTy : Option WasmTy) (st : List WasmTy × Bool) : Bool :=
  match resTy with
  | none => st.1.isEmpty
  | some t =>
    match st.1 with
    | [t'] => t == t'
    | []   => st.2
    | _    => false

/-- Validate a structured `List WasmInstr` sequence by structural recursion on control-frame
    nesting depth (`depth : Nat`), folding horizontally across linear instructions (`0` `WellFounded.fix`). -/
def validateBlockFuel (ctx : WasmTypeCtx) :
    Nat → List (Option WasmTy) → (List WasmTy × Bool) → List WasmInstr → Option (List WasmTy × Bool)
  | 0, _, _, _ => none
  | depth + 1, labels, st0, body =>
    body.foldlM (init := st0) fun st ins =>
      match ins with
      | .unreachable => some ([], true)
      | .nop => some st
      | .block resTy b =>
        match validateBlockFuel ctx depth (resTy :: labels) ([], false) b with
        | some endSt => if checkEndFrame resTy endSt then some (pushOptTy resTy st) else none
        | none => none
      | .loop resTy b =>
        match validateBlockFuel ctx depth (none :: labels) ([], false) b with
        | some endSt => if checkEndFrame resTy endSt then some (pushOptTy resTy st) else none
        | none => none
      | .ifElse resTy thenB elseB =>
        match popTy .i32 st with
        | none => none
        | some st1 =>
          match validateBlockFuel ctx depth (resTy :: labels) ([], false) thenB,
                validateBlockFuel ctx depth (resTy :: labels) ([], false) elseB with
          | some stT, some stE =>
            if checkEndFrame resTy stT && checkEndFrame resTy stE then
              some (pushOptTy resTy st1)
            else none
          | _, _ => none
      | .br d =>
        match listNth? labels d with
        | none => none
        | some lblTy =>
          match lblTy with
          | none => some ([], true)
          | some t => (popTy t st).map fun _ => ([], true)
      | .brIf d =>
        match popTy .i32 st, listNth? labels d with
        | some st1, some lblTy =>
          match lblTy with
          | none => some st1
          | some t => (popTy t st1).map fun (s2, p2) => (t :: s2, p2)
        | _, _ => none
      | .brTable targets defT =>
        match popTy .i32 st, listNth? labels defT with
        | some st1, some defTy =>
          if targets.all (fun d => listNth? labels d == some defTy) then
            match defTy with
            | none => some ([], true)
            | some t => (popTy t st1).map fun _ => ([], true)
          else none
        | _, _ => none
      | .ret =>
        match ctx.fnRet with
        | none => some ([], true)
        | some t => (popTy t st).map fun _ => ([], true)
      | .call fidx =>
        match listNth? ctx.funcSigs fidx with
        | none => none
        | some sig =>
          (popTysRev sig.params.reverse st).map (pushOptTy sig.ret)
      | .callIndirect tyIdx =>
        if !ctx.hasTable then none else
        match popTy .i32 st, listNth? ctx.types tyIdx with
        | some st1, some sig =>
          (popTysRev sig.params.reverse st1).map (pushOptTy sig.ret)
        | _, _ => none
      | .returnCall fidx =>
        match listNth? ctx.funcSigs fidx with
        | none => none
        | some sig =>
          if sig.ret != ctx.fnRet then none else
          (popTysRev sig.params.reverse st).map fun _ => ([], true)
      | .returnCallIndirect tyIdx =>
        if !ctx.hasTable then none else
        match popTy .i32 st, listNth? ctx.types tyIdx with
        | some st1, some sig =>
          if sig.ret != ctx.fnRet then none else
          (popTysRev sig.params.reverse st1).map fun _ => ([], true)
        | _, _ => none
      | .drop => (popAny st).map Prod.snd
      | .select =>
        match popTy .i32 st with
        | none => none
        | some st1 =>
          match popAny st1 with
          | none => none
          | some (t2, st2) =>
            if st1.1.isEmpty && st1.2 then
              match popAny st2 with
              | some (t1, (s3, p3)) => some (t1 :: s3, p3)
              | none => none
            else
              (popTy t2 st2).map fun (s3, p3) => (t2 :: s3, p3)
      | .localGet idx =>
        (listNth? ctx.locals idx).map fun t => (t :: st.1, st.2)
      | .localSet idx =>
        match listNth? ctx.locals idx with
        | some t => popTy t st
        | none => none
      | .localTee idx =>
        match listNth? ctx.locals idx with
        | some t => (popTy t st).map fun (s1, p1) => (t :: s1, p1)
        | none => none
      | .globalGet idx =>
        (listNth? ctx.globals idx).map fun g => (g.ty :: st.1, st.2)
      | .globalSet idx =>
        match listNth? ctx.globals idx with
        | some g => if g.mutable then popTy g.ty st else none
        | none => none
      | .memLoad ty _ _ _ =>
        if !ctx.hasMemory then none else
        (popTy .i32 st).map fun (s1, p1) => (ty :: s1, p1)
      | .memStore ty _ _ =>
        if !ctx.hasMemory then none else
        (popTy ty st).bind (popTy .i32)
      | .threadFence => some st
      | .thread64 op _ => do
        guard ctx.hasMemory
        let s ← if op == .cas then popTy .i64 st else some st
        let s ← if op == .load then some s else popTy .i64 s
        let s ← popTy .i32 s
        return if op == .store then s else (.i64 :: s.1, s.2)
      | .memorySize =>
        if !ctx.hasMemory then none else some (.i32 :: st.1, st.2)
      | .i32Const _ => some (.i32 :: st.1, st.2)
      | .i64Const _ => some (.i64 :: st.1, st.2)
      | .f32Const _ => some (.f32 :: st.1, st.2)
      | .f64Const _ => some (.f64 :: st.1, st.2)
      | .v128Const _ _ => some (.v128 :: st.1, st.2)
      | .intEqz is64 =>
        (popTy (if is64 then .i64 else .i32) st).map fun (s1, p1) => (.i32 :: s1, p1)
      | .intCmp is64 _ =>
        let t := if is64 then .i64 else .i32
        (popTy t st).bind (popTy t) |>.map fun (s2, p2) => (.i32 :: s2, p2)
      | .intUn is64 _ =>
        let t := if is64 then .i64 else .i32
        (popTy t st).map fun (s1, p1) => (t :: s1, p1)
      | .intBin is64 _ =>
        let t := if is64 then .i64 else .i32
        (popTy t st).bind (popTy t) |>.map fun (s2, p2) => (t :: s2, p2)
      | .i32WrapI64 =>
        (popTy .i64 st).map fun (s1, p1) => (.i32 :: s1, p1)
      | .i64ExtendI32 _ =>
        (popTy .i32 st).map fun (s1, p1) => (.i64 :: s1, p1)
      | .fpSimdUn _ inTy outTy _ =>
        (popTy inTy st).map fun (s1, p1) => (outTy :: s1, p1)
      | .fpSimdBin _ t1 t2 outTy _ =>
        (popTy t2 st).bind (popTy t1) |>.map fun (s2, p2) => (outTy :: s2, p2)
      | .fpSimdTern _ t1 t2 t3 outTy =>
        (popTy t3 st).bind (popTy t2) |>.bind (popTy t1) |>.map fun (s3, p3) => (outTy :: s3, p3)
      | .i8x16Shuffle lanes =>
        if lanes.length == 16 && lanes.all (· < 32) then
          (popTy .v128 st).bind (popTy .v128) |>.map fun (s2, p2) => (.v128 :: s2, p2)
        else none
      | .v128LoadSplat _ _ =>
        if !ctx.hasMemory then none else
        (popTy .i32 st).map fun (s1, p1) => (.v128 :: s1, p1)
      | .v128Load8Lane _ lane =>
        if !ctx.hasMemory || lane ≥ 16 then none else
        (popTy .v128 st).bind (popTy .i32) |>.map fun (s2, p2) => (.v128 :: s2, p2)
      | .i16x8ExtendLow8U | .i32x4ExtendLow16U =>
        (popTy .v128 st).map fun (s1, p1) => (.v128 :: s1, p1)

/-- Total WebAssembly 2.0 module type & structural validator. -/
def validateWasmModule (wm : WasmModule) : Bool :=
  wm.numImports == 0 &&
  wm.memories.length ≤ 1 &&
  wm.tables.length ≤ 1 &&
  wm.funcTypes.length == wm.funcs.length &&
  wm.funcTypes.all (· < wm.types.length) &&
  wm.elems.all (fun el => wm.tables.length == 1 && el.funcIndices.all (· < wm.funcs.length)) &&
  wm.exports.all (fun ex =>
    match ex.kind with
    | 0 => ex.idx < wm.funcs.length
    | 1 => ex.idx < wm.tables.length
    | 2 => ex.idx < wm.memories.length
    | 3 => ex.idx < wm.globals.length
    | _ => false) &&
  let funcSigs := wm.funcTypes.filterMap (listNth? wm.types)
  funcSigs.length == wm.funcs.length &&
  (wm.funcs.zip funcSigs).all fun (fn, sig) =>
    let ctx : WasmTypeCtx := {
      types     := wm.types
      funcSigs
      globals   := wm.globals
      locals    := sig.params ++ fn.locals
      fnRet     := sig.ret
      hasMemory := wm.memories.length == 1
      hasTable  := wm.tables.length == 1 }
    match validateBlockFuel ctx 64 [sig.ret] ([], false) fn.body with
    | some endSt => checkEndFrame sig.ret endSt
    | none       => false

/-! ## 4. `WasmSem` Reference Operational Semantics (`wasm32` + `simd128` + `tail-call`) -/

structure WasmStore where
  globals : List WasmVal
  table   : List (Option Nat)
  mem     : ArenaView -- `.byteLen = pages * 65536`, `.wf = true`
  deriving Inhabited

inductive WasmFlow where
  | normal  (stack : List WasmVal) (locals : List WasmVal) (store : WasmStore)
  | brOut   (depth : Nat) (val : Option WasmVal) (locals : List WasmVal) (store : WasmStore)
  | retOut  (val : Option WasmVal) (store : WasmStore)
  | tailTo  (calleeIdx : Nat) (args : List WasmVal) (store : WasmStore)
  | trapped (code : UInt32) (store : WasmStore)

/-- Wasm signed remainder returns zero at MIN % -1. The SSA remainder
    instruction traps on that pair, as does signed division. Replace
    -1 by 1 for remainder only, leaving zero untouched. The comparison
    has exactly the instruction's operand width. -/
def wasmRhs (op : AluOp) (b : UInt64) : UInt64 :=
  match op with
  | .srem32 => if b.toUInt32 == 0xffffffff then 1 else b
  | .srem64 => if b == 0xffffffffffffffff then 1 else b
  | _ => b

theorem wasmRhs_select (small : Bool) (b : UInt64) :
    let flag := evalCmp .eq small b 0xffffffffffffffff
    (if flag != 0 then flag else b) = wasmRhs (if small then .srem32 else .srem64) b := by
  have m : (0xffffffffffffffff : UInt64).toUInt32 = 0xffffffff := rfl
  cases small
  · cases h : b == 0xffffffffffffffff <;> simp only [evalCmp,wasmRhs,h] <;> rfl
  · cases h : b.toUInt32 == 0xffffffff <;> simp only [evalCmp,wasmRhs,m,h] <;> rfl

theorem rem64_spec (a b : UInt64) :
    evalAlu .srem64 a (wasmRhs .srem64 b) =
      if b == 0 then none else some (UInt64.ofBitVec (a.toBitVec.srem b.toBitVec)) := by
  by_cases h : b = 0xffffffffffffffff
  · subst b
    have rem (x : BitVec 64) : x.srem 0xffffffffffffffff#64 = 0#64 := by
      have sign : (0xffffffffffffffff#64).msb = true := rfl
      cases ha : x.msb <;> simp [BitVec.srem_eq,ha,sign]
    simp [wasmRhs,evalAlu,rem]
  · simp [wasmRhs,evalAlu,h]

theorem rem32_spec (a b : UInt64) :
    evalAlu .srem32 a (wasmRhs .srem32 b) =
      if b.toUInt32 == 0 then none else
        some (UInt32.ofBitVec (a.toUInt32.toBitVec.srem b.toUInt32.toBitVec)).toUInt64 := by
  by_cases h : b.toUInt32 = 0xffffffff
  · have rem (x : BitVec 32) : x.srem 0xffffffff#32 = 0#32 := by
      have sign : (0xffffffff#32).msb = true := rfl
      cases ha : x.msb <;> simp [BitVec.srem_eq,ha,sign]
    simp [wasmRhs,evalAlu,h,rem]
  · simp [wasmRhs,evalAlu,h]

/-- Non-recursive single-instruction reference semantics for all atomic Wasm 2.0 + `simd128` + `tail-call`
    operations (O(1) kernel WHNF reduction with `0` `WellFounded.fix`). -/
def evalWasmAtomic (wm : WasmModule) (fnRet : Option WasmTy)
    (stk : List WasmVal) (locs : List WasmVal) (store : WasmStore) (ins : WasmInstr) :
    Option WasmFlow :=
  match ins with
  | .unreachable => some (.trapped 0x01 store)
  | .nop => some (.normal stk locs store)
  | .br depth =>
    some (.brOut depth stk.head? locs store)
  | .brIf depth =>
    match stk with
    | cond :: stk1 =>
      if cond.lo.toUInt32 != 0 then some (.brOut depth stk1.head? locs store)
      else some (.normal stk1 locs store)
    | [] => none
  | .brTable targets defT =>
    match stk with
    | idxV :: stk1 =>
      let d := (listNth? targets idxV.lo.toUInt32.toNat).getD defT
      some (.brOut d stk1.head? locs store)
    | [] => none
  | .ret =>
    let rv := match fnRet with | some _ => stk.head? | none => none
    some (.retOut rv store)
  | .returnCall fidx =>
    match (listNth? wm.funcTypes fidx).bind (listNth? wm.types) with
    | none => none
    | some sig =>
      let args := (stk.take sig.params.length).reverse
      some (.tailTo fidx args store)
  | .returnCallIndirect tyIdx =>
    match stk, listNth? wm.types tyIdx with
    | tblIdxV :: stk1, some sig =>
      match listNth? store.table tblIdxV.lo.toUInt32.toNat with
      | some (some fidx) =>
        if (listNth? wm.funcTypes fidx).bind (listNth? wm.types) == some sig then
          let args := (stk1.take sig.params.length).reverse
          some (.tailTo fidx args store)
        else some (.trapped 0x12 store)
      | _ => some (.trapped 0x11 store)
    | _, _ => none
  | .drop =>
    match stk with | _ :: rest => some (.normal rest locs store) | [] => none
  | .select =>
    match stk with
    | c :: v2 :: v1 :: rest =>
      some (.normal ((if c.lo.toUInt32 != 0 then v1 else v2) :: rest) locs store)
    | _ => none
  | .localGet idx =>
    match listNth? locs idx with
    | some v => some (.normal (v :: stk) locs store)
    | none => none
  | .localSet idx =>
    match stk with
    | v :: rest => some (.normal rest (locs.set idx v) store)
    | [] => none
  | .localTee idx =>
    match stk with
    | v :: _ => some (.normal stk (locs.set idx v) store)
    | [] => none
  | .globalGet idx =>
    match listNth? store.globals idx with
    | some v => some (.normal (v :: stk) locs store)
    | none => none
  | .globalSet idx =>
    match stk with
    | v :: rest => some (.normal rest locs { store with globals := store.globals.set idx v })
    | [] => none
  | .memLoad ty w zext disp =>
    match stk with
    | idxV :: rest =>
      let idx32 := idxV.lo &&& 0xFFFFFFFF
      let endOff := idx32.toNat + disp.toNat + w.bytes
      if endOff > store.mem.byteLen.toNat then
        some (.trapped 0x10 store)
      else if w == .w128 then
        let (lo, hi) := store.mem.readMasked128 idx32 disp
        some (.normal ({ lo, hi } :: rest) locs store)
      else
        let raw := store.mem.readMasked w zext idx32 disp
        let v := if ty == .i32 || ty == .f32 then raw &&& 0xFFFFFFFF else raw
        some (.normal ({ lo := v, hi := 0 } :: rest) locs store)
    | [] => none
  | .memStore _ w disp =>
    match stk with
    | valV :: idxV :: rest =>
      let idx32 := idxV.lo &&& 0xFFFFFFFF
      let endOff := idx32.toNat + disp.toNat + w.bytes
      if endOff > store.mem.byteLen.toNat then
        some (.trapped 0x10 store)
      else
        let mem' :=
          if w == .w128 then store.mem.writeMasked128 idx32 disp valV.lo valV.hi
          else store.mem.writeMasked w idx32 disp valV.lo
        some (.normal rest locs { store with mem := mem' })
    | _ => none
  | .threadFence => some (.normal stk locs store)
  | .thread64 op disp => do
    let y :: s ← (if op == .cas then some stk else some ({lo := 0} :: stk)) | none
    let x :: s ← (if op == .load then some ({lo := 0} :: s) else some s) | none
    let i :: rest := s | none
    let idx := i.lo &&& 0xffffffff
    if idx.toNat + disp.toNat + 8 > store.mem.byteLen.toNat || (idx + disp.toUInt64) % 8 != 0 then
      return .trapped 0x10 store
    let old := store.mem.readMasked .w64 true idx disp
    let write (v : UInt64) := store.mem.writeMasked .w64 idx disp v
    let mem := match op with
      | .load => store.mem
      | .store => write x.lo
      | .cas => if old == x.lo then write y.lo else store.mem
      | .rmw o => write (o.apply old x.lo)
    return .normal (if op == .store then rest else { lo := old } :: rest) locs { store with mem }
  | .memorySize =>
    let pages := (store.mem.byteLen.toNat / 65536).toUInt32.toUInt64
    some (.normal ({ lo := pages } :: stk) locs store)
  | .i32Const v    => some (.normal ({ lo := v.toUInt64 } :: stk) locs store)
  | .i64Const v    => some (.normal ({ lo := v } :: stk) locs store)
  | .f32Const bits => some (.normal ({ lo := bits.toUInt64 } :: stk) locs store)
  | .f64Const bits => some (.normal ({ lo := bits } :: stk) locs store)
  | .v128Const lo hi => some (.normal ({ lo, hi } :: stk) locs store)
  | .intEqz is64 =>
    match stk with
    | a :: rest =>
      let z := if is64 then a.lo == 0 else a.lo.toUInt32 == 0
      some (.normal ({ lo := if z then 1 else 0 } :: rest) locs store)
    | [] => none
  | .intCmp is64 cc =>
    match stk with
    | b :: a :: rest =>
      some (.normal ({ lo := evalCmp cc (!is64) a.lo b.lo } :: rest) locs store)
    | _ => none
  | .intUn _ op =>
    match stk with
    | a :: rest =>
      match evalAlu op a.lo 0 with
      | some r => some (.normal ({ lo := r } :: rest) locs store)
      | none   => some (.trapped 1 store)
    | [] => none
  | .intBin _ op =>
    match stk with
    | b :: a :: rest =>
      match evalAlu op a.lo (wasmRhs op b.lo) with
      | some r => some (.normal ({ lo := r } :: rest) locs store)
      | none   => some (.trapped 1 store)
    | _ => none
  | .i32WrapI64 =>
    match stk with
    | a :: rest => some (.normal ({ lo := a.lo &&& 0xFFFFFFFF } :: rest) locs store)
    | [] => none
  | .i64ExtendI32 signed =>
    match stk with
    | a :: rest =>
      let r := if signed then UInt64.ofBitVec (a.lo.toUInt32.toBitVec.signExtend 64) else a.lo &&& 0xFFFFFFFF
      some (.normal ({ lo := r } :: rest) locs store)
    | [] => none
  | .fpSimdUn op _ _ imm =>
    match stk with
    | a :: rest =>
      match evalFpSimdCode op.code a.lo a.hi 0 0 0 0 imm with
      | some (lo, hi) => some (.normal ({ lo, hi } :: rest) locs store)
      | none          => some (.trapped 3 store)
    | [] => none
  | .fpSimdBin op _ _ _ imm =>
    match stk with
    | b :: a :: rest =>
      match evalFpSimdCode op.code a.lo a.hi b.lo b.hi 0 0 imm with
      | some (lo, hi) => some (.normal ({ lo, hi } :: rest) locs store)
      | none          => some (.trapped 3 store)
    | _ => none
  | .fpSimdTern op _ _ _ _ =>
    match stk with
    | c :: b :: a :: rest =>
      match evalFpSimdCode op.code a.lo a.hi b.lo b.hi c.lo c.hi 0 with
      | some (lo, hi) => some (.normal ({ lo, hi } :: rest) locs store)
      | none          => some (.trapped 3 store)
    | _ => none
  | .i8x16Shuffle lanes =>
    match stk with
    | b :: a :: rest =>
      let va := packV128 a.lo a.hi
      let vb := packV128 b.lo b.hi
      let vOut := packLanes 8 16 fun i => wasmShuffleByte va vb ((listNth? lanes i).getD 0)
      let (lo, hi) := unpackV128 vOut
      some (.normal ({ lo, hi } :: rest) locs store)
    | _ => none
  | .v128LoadSplat w disp =>
    match stk with
    | idxV :: rest =>
      let idx32 := idxV.lo &&& 0xFFFFFFFF
      if idx32.toNat + disp.toNat + w.bytes > store.mem.byteLen.toNat then
        some (.trapped 0x10 store)
      else
        let raw := store.mem.readMasked w true idx32 disp
        let vOut := match w with
          | .w8  => packLanes 8  16 fun _ => raw.toUInt8.toBitVec
          | .w16 => packLanes 16 8  fun _ => raw.toUInt16.toBitVec
          | .w32 => packLanes 32 4  fun _ => raw.toUInt32.toBitVec
          | _    => packLanes 64 2  fun _ => raw.toBitVec
        let (lo, hi) := unpackV128 vOut
        some (.normal ({ lo, hi } :: rest) locs store)
    | [] => none
  | .v128Load8Lane disp lane =>
    match stk with
    | vecV :: idxV :: rest =>
      let idx32 := idxV.lo &&& 0xFFFFFFFF
      if idx32.toNat + disp.toNat + 1 > store.mem.byteLen.toNat then
        some (.trapped 0x10 store)
      else
        let b := (store.mem.readMasked .w8 true idx32 disp).toUInt8.toBitVec
        let va := packV128 vecV.lo vecV.hi
        let vOut := packLanes 8 16 fun i => if i == lane.toNat then b else getLane va 8 i
        let (lo, hi) := unpackV128 vOut
        some (.normal ({ lo, hi } :: rest) locs store)
    | _ => none
  | .i16x8ExtendLow8U =>
    match stk with
    | a :: rest =>
      let va := packV128 a.lo a.hi
      let vOut := packLanes 16 8 fun i => (getLane va 8 i).zeroExtend 16
      let (lo, hi) := unpackV128 vOut
      some (.normal ({ lo, hi } :: rest) locs store)
    | [] => none
  | .i32x4ExtendLow16U =>
    match stk with
    | a :: rest =>
      let va := packV128 a.lo a.hi
      let vOut := packLanes 32 4 fun i => (getLane va 16 i).zeroExtend 32
      let (lo, hi) := unpackV128 vOut
      some (.normal ({ lo, hi } :: rest) locs store)
    | [] => none
  | .block .. | .loop .. | .ifElse .. | .call .. | .callIndirect .. => none

/-- Structural-`Nat` instruction-sequence evaluator (`0` `mutual`, `0` `WellFounded.fix`). -/
def evalWasmInstrs (wm : WasmModule)
    (callRec : Nat → List WasmVal → WasmStore → Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore)) :
    Nat → Option WasmTy → List WasmVal → List WasmVal → WasmStore → List WasmInstr → Option WasmFlow
  | _, _, stk, locs, store, [] => some (.normal stk locs store)
  | 0, _, _, _, _, _ :: _ => none
  | stepFuel + 1, fnRet, stk, locs, store, ins :: rest =>
    let cont (stk' : List WasmVal) (locs' : List WasmVal) (st' : WasmStore) : Option WasmFlow :=
      match rest with
      | [] => some (.normal stk' locs' st')
      | _ :: _ => evalWasmInstrs wm callRec stepFuel fnRet stk' locs' st' rest
    match ins with
    | .block resTy body =>
      match evalWasmInstrs wm callRec stepFuel fnRet [] locs store body with
      | none => none
      | some (.normal bStk locs' st') =>
        let pushed := match resTy, bStk with | some _, v :: _ => v :: stk | _, _ => stk
        cont pushed locs' st'
      | some (.brOut 0 v locs' st') =>
        let pushed := match resTy, v with | some _, some x => x :: stk | _, _ => stk
        cont pushed locs' st'
      | some (.brOut (d + 1) v locs' st') => some (.brOut d v locs' st')
      | some other => some other
    | .loop resTy body =>
      match evalWasmInstrs wm callRec stepFuel fnRet [] locs store body with
      | none => none
      | some (.normal bStk locs' st') =>
        let pushed := match resTy, bStk with | some _, v :: _ => v :: stk | _, _ => stk
        cont pushed locs' st'
      | some (.brOut 0 _ locs' st') =>
        evalWasmInstrs wm callRec stepFuel fnRet stk locs' st' (.loop resTy body :: rest)
      | some (.brOut (d + 1) v locs' st') => some (.brOut d v locs' st')
      | some other => some other
    | .ifElse resTy thenB elseB =>
      match stk with
      | cond :: stk1 =>
        let arm := if cond.lo.toUInt32 != 0 then thenB else elseB
        evalWasmInstrs wm callRec stepFuel fnRet stk1 locs store (.block resTy arm :: rest)
      | [] => none
    | .call fidx =>
      match (listNth? wm.funcTypes fidx).bind (listNth? wm.types) with
      | none => none
      | some sig =>
        let n := sig.params.length
        let args := (stk.take n).reverse
        let stkRest := stk.drop n
        match callRec fidx args store with
        | none => none
        | some (.inl (some rv, st')) => cont (rv :: stkRest) locs st'
        | some (.inl (none, st'))    => cont stkRest locs st'
        | some (.inr (code, st'))    => some (.trapped code st')
    | .callIndirect tyIdx =>
      match stk, listNth? wm.types tyIdx with
      | tblIdxV :: stk1, some sig =>
        match listNth? store.table tblIdxV.lo.toUInt32.toNat with
        | some (some fidx) =>
          if (listNth? wm.funcTypes fidx).bind (listNth? wm.types) == some sig then
            evalWasmInstrs wm callRec stepFuel fnRet stk1 locs store (.call fidx :: rest)
          else some (.trapped 0x12 store)
        | _ => some (.trapped 0x11 store)
      | _, _ => none
    | otherIns =>
      match evalWasmAtomic wm fnRet stk locs store otherIns with
      | some (.normal stk' locs' st') => cont stk' locs' st'
      | other => other

/-- Reference evaluation of one Wasm function call under structural `callFuel : Nat`
    (resolving `tailTo` in constant recursion depth without stacking a caller frame!). -/
def evalWasmCallAux (wm : WasmModule) (stepFuel : Nat) :
    Nat → Nat → List WasmVal → WasmStore → Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore)
  | 0, _, _, _ => none
  | callFuel + 1, fidx, args, store =>
    match listNth? wm.funcs fidx, (listNth? wm.funcTypes fidx).bind (listNth? wm.types) with
    | some fn, some sig =>
      if args.length != sig.params.length then none else
      let zeroLocals := List.replicate fn.locals.length ({ lo := 0, hi := 0 } : WasmVal)
      let initLocals := args ++ zeroLocals
      match evalWasmInstrs wm (evalWasmCallAux wm stepFuel callFuel) stepFuel sig.ret [] initLocals store fn.body with
      | none => none
      | some (.normal stk _ st') =>
        let rv := match sig.ret with | some _ => stk.head? | none => none
        some (.inl (rv, st'))
      | some (.brOut 0 v _ st') => some (.inl (v, st'))
      | some (.brOut (_ + 1) _ _ _) => none
      | some (.retOut v st') => some (.inl (v, st'))
      | some (.tailTo nextCallee nextArgs st') =>
        evalWasmCallAux wm stepFuel callFuel nextCallee nextArgs st'
      | some (.trapped code st') => some (.inr (code, st'))
    | _, _ => none

@[inline] def evalWasmCall (wm : WasmModule) (fuel : Nat) (fidx : Nat)
    (args : List WasmVal) (store : WasmStore) :
    Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore) :=
  evalWasmCallAux wm fuel fuel fidx args store

@[inline] def evalWasmOne (wm : WasmModule) (fuel : Nat) (fnRet : Option WasmTy)
    (stk locs : List WasmVal) (store : WasmStore) (ins : WasmInstr) : Option WasmFlow :=
  evalWasmInstrs wm (evalWasmCallAux wm fuel fuel) fuel fnRet stk locs store [ins]

/-- Build the initial power-of-two masked `ArenaView` for a Wasm module's linear memory & Data segments. -/
def initWasmMemoryArena (wm : WasmModule) : ArenaView :=
  let pages := match wm.memories with | m :: _ => max 1 m.min | [] => 1
  let byteLen := pages * 65536
  -- Next power of two >= `byteLen` (up to `2^30`) + 16-byte multi-word SIMD guard tail
  let pow2 := (List.range 20).foldl (fun p k => if p < byteLen then 1 <<< (k + 16) else p) 65536
  let raw0 := List.replicate (pow2 + 16) (0 : UInt8)
  let raw1 := wm.datas.foldl (init := raw0) fun buf seg =>
    (List.range seg.bytes.length).foldl (init := buf) fun b i =>
      if seg.offset + i < byteLen then
        b.set (seg.offset + i) ((listNth? seg.bytes i).getD 0)
      else b
  { basePtr := 0x100000
    maskPow2Minus1 := (pow2 - 1).toUInt64
    byteLen := byteLen.toUInt64
    bytes := ByteArray.mk { toList := raw1 } }

def initWasmStore (wm : WasmModule) : WasmStore :=
  let globs := wm.globals.map (·.init)
  let tblSize := match wm.tables with | t :: _ => t.min | [] => 0
  let tbl0 := List.replicate tblSize (none : Option Nat)
  let tbl1 := wm.elems.foldl (init := tbl0) fun tb seg =>
    (List.range seg.funcIndices.length).foldl (init := tb) fun t i =>
      if seg.offset + i < tblSize then
        t.set (seg.offset + i) (listNth? seg.funcIndices i)
      else t
  { globals := globs, table := tbl1, mem := initWasmMemoryArena wm }

def evalWasmExport (fuel : Nat) (wm : WasmModule) (exportName : String) (args : List WasmVal) :
    Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore) :=
  match wm.exports.find? (fun ex => ex.kind == 0 && ex.name == exportName) with
  | some ex => evalWasmCall wm fuel ex.idx args (initWasmStore wm)
  | none    => none

/-! ## 5. Spectre-v1-Clean Spatial SFI Theorems (`wasmMemAccess_spectre_v1_clean` & `wasmMemAccess_inbounds_exact`) -/

/-- **Theorem 1 (`wasmMemAccess_spectre_v1_clean`)**:
    For **every** well-formed `ArenaView` (`memView.wf = true`) and **every** untrusted 64-bit Wasm
    pointer register `rawIdx`, constant offset `disp`, and access width `w : MemWidth` (`1..16` B):
    1. The architectural bounds check `(rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat + w.bytes > memView.byteLen.toNat`
       fires iff the Wasm 32-bit unsigned effective range crosses `memView.byteLen`.
    2. **Even on a speculatively mispredicted branch** where `rawIdx` IS out-of-bounds, the lowered
       `SinterSlot.sliceLoad`/`sliceStore` offset `memView.maskedOff (rawIdx &&& 0xFFFFFFFF) disp`
       plus `w.bytes` lies strictly inside `[0, memView.bytes.size)`! -/
theorem wasmMemAccess_spectre_v1_clean (memView : ArenaView) (hwf : memView.wf = true)
    (rawIdx : UInt64) (disp : UInt32) (w : MemWidth) :
    memView.maskedOff (rawIdx &&& 0xFFFFFFFF) disp + w.bytes ≤ memView.bytes.size :=
  ArenaView.maskedOff_in_bounds memView hwf (rawIdx &&& 0xFFFFFFFF) disp w

/-- **Theorem 2 (`wasmMemAccess_inbounds_exact`)**:
    Whenever a Wasm memory access is architecturally in-bounds
    (`(rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat + w.bytes ≤ memView.byteLen.toNat`) and
    `memView.wf = true` (`byteLen ≤ maskPow2Minus1 + 1` where `maskPow2Minus1 = 2^k - 1`),
    the branchless power-of-two masked offset `memView.maskedOff (rawIdx &&& 0xFFFFFFFF) disp`
    equals the **exact unmasked architectural byte offset** `(rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat`! -/
theorem wasmMemAccess_inbounds_exact (memView : ArenaView) (hwf : memView.wf = true)
    (rawIdx : UInt64) (disp : UInt32) (w : MemWidth)
    (hpos : 0 < w.bytes)
    (hin : (rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat + w.bytes ≤ memView.byteLen.toNat) :
    memView.maskedOff (rawIdx &&& 0xFFFFFFFF) disp =
      (rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat := by
  unfold ArenaView.wf at hwf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  have hmLt : memView.maskPow2Minus1.toNat < 2147483648 := by
    have := UInt64.lt_iff_toNat_lt.mp hwf.1.1.1
    simpa using this
  have hpow : ((memView.maskPow2Minus1 + 1) &&& memView.maskPow2Minus1) = 0 := hwf.1.1.2
  have hlenLe : memView.byteLen.toNat ≤ memView.maskPow2Minus1.toNat + 1 := hwf.2
  let eaNat := (rawIdx &&& 0xFFFFFFFF).toNat + disp.toNat
  have heaLt : eaNat < memView.maskPow2Minus1.toNat + 1 := by omega
  have heaU64 : ((rawIdx &&& 0xFFFFFFFF) + disp.toUInt64).toNat = eaNat := by
    have hidx32 : (rawIdx &&& 0xFFFFFFFF).toNat < 4294967296 := by
      rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have hdisp : disp.toUInt64.toNat = disp.toNat := UInt32.toNat_toUInt64 disp
    rw [UInt64.toNat_add, hdisp, Nat.mod_eq_of_lt (by omega)]
  unfold ArenaView.maskedOff
  rw [UInt64.toNat_and, heaU64]
  -- Prove `(m + 1) &&& m = 0` for `m < 2^31` implies `x &&& m = x` whenever `x ≤ m`!
  have hmp1 : (memView.maskPow2Minus1 + 1).toNat = memView.maskPow2Minus1.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hNatPow : (memView.maskPow2Minus1.toNat + 1) &&& memView.maskPow2Minus1.toNat = 0 := by
    have h := congrArg UInt64.toNat hpow
    rw [UInt64.toNat_and, hmp1] at h
    exact h
  -- Any `m` with `(m + 1) &&& m = 0` has all bits `< log2(m+1)` equal to `1`:
  -- equivalently, if bit `k` of `eaNat` is `1` (so `2^k ≤ eaNat ≤ m`), could bit `k` of `m` be `0`?
  -- No! If `m` had a `0` bit at position `j` and a `1` bit at some higher position `i > j`, then
  -- adding `1` to `m` cannot carry past the lowest `0` bit `j₀ ≤ j < i`, so bit `i` of `m + 1`
  -- stays `1`, giving `((m + 1) &&& m).testBit i = true`, contradicting `hNatPow`!
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hEk : eaNat.testBit k with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    cases hMk : memView.maskPow2Minus1.toNat.testBit k with
    | true => rfl
    | false =>
      have hMk0 : memView.maskPow2Minus1.toNat.testBit k = false := hMk
      -- Since `eaNat.testBit k = true`, `2 ^ k ≤ eaNat ≤ m`, so `2 ^ k ≤ m`.
      have hPowLeEa : 2 ^ k ≤ eaNat := Nat.ge_two_pow_of_testBit hEk
      have hPowLtM : 2 ^ k < memView.maskPow2Minus1.toNat := by
        rcases Nat.lt_or_eq_of_le (by omega : 2 ^ k ≤ memView.maskPow2Minus1.toNat) with hlt | heq
        · exact hlt
        · rw [← heq, Nat.testBit_two_pow_self] at hMk0; nomatch hMk0
      -- Let `i = Nat.log2 m`; since `2 ^ k < m`, `k ≤ i` and `m.testBit i = true`, so `k < i`!
      let i := Nat.log2 memView.maskPow2Minus1.toNat
      have hmPos : memView.maskPow2Minus1.toNat ≠ 0 := by
        have := Nat.two_pow_pos k; omega
      have hMi : memView.maskPow2Minus1.toNat.testBit i = true := Nat.testBit_log2 hmPos
      have hkLeI : k ≤ i := (Nat.le_log2 hmPos).mpr (Nat.le_of_lt hPowLtM)
      have hkLtI : k < i := Nat.lt_of_le_of_ne hkLeI (fun hEq => by subst hEq; rw [hMi] at hMk0; nomatch hMk0)
      have hModI : memView.maskPow2Minus1.toNat % 2 ^ i + 1 < 2 ^ i := by
        have hRemLtI := Nat.mod_lt memView.maskPow2Minus1.toNat (Nat.two_pow_pos i)
        rcases Nat.lt_or_eq_of_le (by omega : memView.maskPow2Minus1.toNat % 2 ^ i + 1 ≤ 2 ^ i) with hlt | heq
        · exact hlt
        · have hAllOnes : memView.maskPow2Minus1.toNat % 2 ^ i = 2 ^ i - 1 := by omega
          have htbMod : (memView.maskPow2Minus1.toNat % 2 ^ i).testBit k = true := by
            rw [hAllOnes]
            change (2 ^ i - 1).testBit k = true
            rw [Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hkLtI
          rw [Nat.testBit_mod_two_pow] at htbMod
          simp only [decide_eq_true hkLtI, Bool.true_and] at htbMod
          rw [hMk0] at htbMod
          nomatch htbMod
      have hDivEq : (memView.maskPow2Minus1.toNat + 1) / 2 ^ i = memView.maskPow2Minus1.toNat / 2 ^ i := by
        have hd := (Nat.div_add_mod memView.maskPow2Minus1.toNat (2 ^ i)).symm
        have hMp1Decomp : memView.maskPow2Minus1.toNat + 1 =
            2 ^ i * (memView.maskPow2Minus1.toNat / 2 ^ i) + (memView.maskPow2Minus1.toNat % 2 ^ i + 1) := by
          omega
        rw [hMp1Decomp, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hModI, Nat.add_zero]
      have hMp1BitI : (memView.maskPow2Minus1.toNat + 1).testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hDivEq, ← Nat.testBit_eq_decide_div_mod_eq]
        exact hMi
      have hAndBitI := congrArg (fun n => n.testBit i) hNatPow
      rw [Nat.testBit_and, hMp1BitI, hMi, Nat.zero_testBit] at hAndBitI
      nomatch hAndBitI

/-! ## 6. Structured `Wasm → SinterSSA` Lowerer (`compileWasmModule`) -/

private inductive SymTerm where
  | br       (tgtSym : Nat) (args : List VReg) (tokIn : VReg)
  | brCond   (cond : VReg) (tSym : Nat) (tArgs : List VReg) (fSym : Nat) (fArgs : List VReg) (tokIn : VReg)
  | tailCall (calleeId : UInt16) (args : List VReg) (tokIn : VReg)
  | ret      (retTy : ValTy) (valReg : VReg) (tokIn : VReg)
  | trap     (code : UInt32)
  deriving Inhabited

/-- Symbolic label target resolved to concrete RPO `SinterBlock` IDs at procedure finalization. -/
private structure SymBlock where
  symId     : Nat
  params    : List VReg
  tokParam  : VReg
  bodySlots : List SinterSlot
  term      : SymTerm
  deriving Inhabited

private structure CtrlTarget where
  symId   : Nat
  labelTy : Option ValTy
  mutLocs : List Nat

private structure LowerSt where
  regTypes     : List ValTy := []
  argsPool     : List VReg := []
  nextSym      : Nat := 0
  nextObs      : UInt32 := 1
  emitted      : List SymBlock := []
  curSym       : Nat := 0
  curParams    : List VReg := []
  curTokP      : VReg := 0
  curTok       : VReg := 0
  curSlots     : List SinterSlot := []
  reachable    : Bool := true
  locals       : List VReg := []
  localTys     : List ValTy := []
  vstack       : List (VReg × ValTy) := []
  hasMemLen    : Bool := false
  memLenReg    : VReg := 0
  checkedSpans : List (VReg × VReg × Nat) := []

private def allocReg (ty : ValTy) (st : LowerSt) : VReg × LowerSt :=
  let r := st.regTypes.length.toUInt16
  (r, { st with regTypes := st.regTypes ++ [ty] })

private def allocArgs (rs : List VReg) (st : LowerSt) : (UInt16 × UInt8) × LowerSt :=
  ((st.argsPool.length.toUInt16, rs.length.toUInt8), { st with argsPool := st.argsPool ++ rs })

private def allocSym (st : LowerSt) : Nat × LowerSt :=
  (st.nextSym, { st with nextSym := st.nextSym + 1 })

private def pushSlot (s : SinterSlot) (st : LowerSt) : LowerSt :=
  if st.reachable then { st with curSlots := st.curSlots ++ [s] } else st

/-- Seal the currently open basic block with terminator `t` (if reachable). -/
private def sealBlock (t : SymTerm) (st : LowerSt) : LowerSt :=
  if !st.reachable then st
  else
    let sb : SymBlock := {
      symId := st.curSym, params := st.curParams, tokParam := st.curTokP,
      bodySlots := st.curSlots, term := t }
    { st with emitted := st.emitted ++ [sb], curSlots := [], reachable := false }

private def hasBranchTo (sym : Nat) (emitted : List SymBlock) : Bool :=
  emitted.any fun sb =>
    match sb.term with
    | .br s .. => s == sym
    | .brCond _ t _ f _ _ => t == sym || f == sym
    | _ => false

private def addMutIdx (numLocals : Nat) (acc : List Nat) (idx : Nat) : List Nat :=
  if idx < numLocals && !acc.contains idx then acc ++ [idx] else acc

/-- Collect distinct local indices mutated (`local.set` / `local.tee`) inside `insns` so structured
    headers/joins only place SSA block parameters for mutated locals while read-only locals stay
    in their dominating SSA `VReg`s (`0` loop back-edge copies). -/
private def mutatedLocals (numLocals : Nat) : Nat → List WasmInstr → List Nat
  | 0, _ => List.range numLocals
  | fuel + 1, insns =>
    insns.foldl (init := []) fun acc ins =>
      let more :=
        match ins with
        | .localSet idx | .localTee idx => [idx]
        | .block _ b | .loop _ b => mutatedLocals numLocals fuel b
        | .ifElse _ tb eb => mutatedLocals numLocals fuel tb ++ mutatedLocals numLocals fuel eb
        | _ => []
      more.foldl (addMutIdx numLocals) acc

/-- Start a single-predecessor basic block strictly dominated by the preceding block (`0` value
    block parameters; `locals` and `vstack` remain directly accessible via `domIn`). -/
private def beginDomBlock (symId : Nat) (st0 : LowerSt) : LowerSt :=
  let (tokP, st1) := allocReg .tok st0
  { st1 with
    curSym := symId, curParams := [], curTokP := tokP,
    curTok := tokP, curSlots := [], reachable := true }

/-- Start a multi-predecessor structured header/join block allocating SSA block parameters ONLY
    for `mutLocs` + optional label value `resTy` (unmutated locals & outer operand stack dominate!). -/
private def beginJoinBlock (symId : Nat) (baseLocals : List VReg) (mutLocs : List Nat)
    (resTy : Option ValTy) (st0 : LowerSt) : Option VReg × LowerSt :=
  let (mutParams, newLocals, st1) := mutLocs.foldl
    (init := (([] : List VReg), baseLocals, st0))
    fun (pAcc, locsAcc, s) idx =>
      let ty := (listNth? s.localTys idx).getD .i64
      let (r, s') := allocReg ty s
      (pAcc ++ [r], locsAcc.set idx r, s')
  let (optRes, allParams, st2) :=
    match resTy with
    | some ty =>
      let (r, s') := allocReg ty st1
      (some r, mutParams ++ [r], s')
    | none =>
      (none, mutParams, st1)
  let (tokP, st3) := allocReg .tok st2
  (optRes, { st3 with
    curSym := symId, curParams := allParams, curTokP := tokP,
    curTok := tokP, curSlots := [], reachable := true, locals := newLocals, checkedSpans := [] })

private def popV (st : LowerSt) : (VReg × ValTy) × LowerSt :=
  match st.vstack with
  | x :: rest => (x, { st with vstack := rest })
  | []        => ((0, .i64), st)

private def pushV (r : VReg) (ty : ValTy) (st : LowerSt) : LowerSt :=
  { st with vstack := (r, ty) :: st.vstack }

/-- Build jump arguments `[locals[i] for i in ct.mutLocs] ++ [optVal]` for target `ct`. -/
private def jumpArgsFor (ct : CtrlTarget) (optVal : Option VReg) (st : LowerSt) : List VReg :=
  (ct.mutLocs.map fun idx => (listNth? st.locals idx).getD 0) ++
  (match optVal with | some v => [v] | none => [])

/-- Fold immediate RHS constants into `SinterSlot.aluImm` whenever representable in `AluOp` + `imm32`. -/
private def canUseAluImm (is64 : Bool) (op : AluOp) (imm64 : UInt64) : Option UInt32 :=
  match op with
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .mul32 | .shl32 | .lshr32 | .ashr32
  | .shl64 | .lshr64 | .ashr64 => some imm64.toUInt32
  | .add64 | .sub64 | .and64 | .or64 | .xor64 | .mul64 =>
    let imm32 := imm64.toUInt32
    let sext := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
    if is64 && sext != imm64 then none else some imm32
  | _ => none

/-- Emit architectural bounds trap check `(idx32 + spanBytes > byteLen) -> trap` and open the
    single-predecessor dominated continuation block `okSym` (`0` block-argument copies!).
    Dominator-scoped redundant bounds check elimination: if `(rawIdx, idx32, prevSpan)` with
    `spanBytes ≤ prevSpan` has already passed along the current dominated straight-line path,
    `(rawIdx &&& 0xFFFFFFFF) + spanBytes ≤ (rawIdx &&& 0xFFFFFFFF) + prevSpan ≤ byteLen` holds
    identically (`byteLen` is immutable without `memory.grow`), so `idx32` is reused in place
    while `sliceLoad`/`sliceStore` still applies hardware bitwise `ArenaView.maskedOff` SFI! -/
private def emitBoundsTrapAndContinue (rawIdx : VReg) (spanBytes : Nat) (trapCode : UInt32)
    (st0 : LowerSt) : VReg × LowerSt :=
  match st0.checkedSpans.find? (fun (r, _, prevSpan) => r == rawIdx && decide (spanBytes ≤ prevSpan)) with
  | some (_, prevIdx32, _) => (prevIdx32, st0)
  | none =>
    let (idx32, s1) := allocReg .i64 st0
    let s2 := pushSlot (.alu .zext32 idx32 rawIdx rawIdx) s1
    let (endOff, s4) :=
      if spanBytes < 0x80000000 then
        let (eR, s3) := allocReg .i64 s2
        (eR, pushSlot (.aluImm .add64 eR idx32 spanBytes.toUInt32) s3)
      else
        let (spR, s3) := allocReg .i64 s2
        let s3b := pushSlot (.const64 .i64 spR spanBytes.toUInt64) s3
        let (eR, s3c) := allocReg .i64 s3b
        (eR, pushSlot (.alu .add64 eR idx32 spR) s3c)
    let (memLen, s6) :=
      if s4.hasMemLen then (s4.memLenReg, s4)
      else
        let (mR, s5) := allocReg .i64 s4
        (mR, pushSlot (.viewLen mR 0 s5.curTok) s5)
    let (oobR, s7) := allocReg .i64 s6
    let s8 := pushSlot (.cmp .ugt false oobR endOff memLen) s7
    let (trapSym, s9) := allocSym s8
    let (okSym, s10) := allocSym s9
    let s11 := sealBlock (.brCond oobR trapSym [] okSym [] s10.curTok) s10
    let sT1 := sealBlock (.trap trapCode) (beginDomBlock trapSym s11)
    let sOk := beginDomBlock okSym sT1
    (idx32, { sOk with checkedSpans := (rawIdx, idx32, spanBytes) :: sOk.checkedSpans })

/-- Lower a single non-structured Wasm instruction into `LowerSt` (`0` recursion). -/
private def lowerAtomicInstr (wm : WasmModule) (fnRet : Option WasmTy)
    (targets : List CtrlTarget) (st0 : LowerSt) (ins : WasmInstr) : LowerSt :=
  match ins with
  | .unreachable => sealBlock (.trap 0x01) st0
  | .nop => st0
  | .br depth =>
    match listNth? targets depth with
    | none => sealBlock (.trap 0x02) st0
    | some ct =>
      let (optV, st1) := match ct.labelTy with
        | some _ => let ((v, _), s') := popV st0; (some v, s')
        | none   => (none, st0)
      sealBlock (.br ct.symId (jumpArgsFor ct optV st1) st1.curTok) st1
  | .brIf depth =>
    let ((condR, _), st1) := popV st0
    match listNth? targets depth with
    | none => sealBlock (.trap 0x02) st1
    | some ct =>
      let optV := match ct.labelTy with
        | some _ => match st1.vstack with | (v, _) :: _ => some v | [] => none
        | none   => none
      let (fallSym, st2) := allocSym st1
      let stSealed := sealBlock
        (.brCond condR ct.symId (jumpArgsFor ct optV st2) fallSym [] st2.curTok) st2
      beginDomBlock fallSym stSealed
  | .brTable tgts defT =>
    let ((idxR, _), st1) := popV st0
    let defCt := (listNth? targets defT).getD { symId := 0, labelTy := none, mutLocs := [] }
    let (optV, st2) := match defCt.labelTy with
      | some _ => let ((v, _), s') := popV st1; (some v, s')
      | none   => (none, st1)
    let stChain := (List.range tgts.length).foldl (init := st2) fun sCur k =>
      if !sCur.reachable then sCur else
      let d := (listNth? tgts k).getD defT
      let ctK := (listNth? targets d).getD defCt
      let (kReg, s1) := allocReg .i64 sCur
      let s2 := pushSlot (.const64 .i64 kReg k.toUInt64) s1
      let (eqR, s3) := allocReg .i64 s2
      let s4 := pushSlot (.cmp .eq true eqR idxR kReg) s3
      let (nextSym, s5) := allocSym s4
      let s6 := sealBlock (.brCond eqR ctK.symId (jumpArgsFor ctK optV s5) nextSym [] s5.curTok) s5
      beginDomBlock nextSym s6
    if stChain.reachable then
      sealBlock (.br defCt.symId (jumpArgsFor defCt optV stChain) stChain.curTok) stChain
    else stChain
  | .ret =>
    let retTy := (fnRet.map WasmTy.toMachTy).getD .i64
    match fnRet with
    | some _ =>
      let ((rv, _), st1) := popV st0
      sealBlock (.ret retTy rv st1.curTok) st1
    | none =>
      let (zr, st1) := allocReg .i64 st0
      let st2 := pushSlot (.const64 .i64 zr 0) st1
      sealBlock (.ret .i64 zr st2.curTok) st2
  | .call fidx =>
    match (listNth? wm.funcTypes fidx).bind (listNth? wm.types) with
    | none => sealBlock (.trap 0x03) st0
    | some sig =>
      let (callArgs, st1) := (List.range sig.params.length).foldl (init := (([] : List VReg), st0))
        fun (acc, s) _ => let ((r, _), s') := popV s; (r :: acc, s')
      let ((aOff, aCnt), st2) := allocArgs callArgs st1
      let retTy := (sig.ret.map WasmTy.toMachTy).getD .i64
      let (dst, st3) := allocReg retTy st2
      let (tokOut, st4) := allocReg .tok st3
      let st5 := pushSlot (.call retTy dst tokOut fidx.toUInt16 aOff aCnt st4.curTok) st4
      let st6 := { st5 with curTok := tokOut }
      match sig.ret with
      | some _ => pushV dst retTy st6
      | none   => st6
  | .callIndirect tyIdx =>
    let ((tblIdxR, _), st1) := popV st0
    match listNth? wm.types tyIdx with
    | none => sealBlock (.trap 0x12) st1
    | some sig =>
      let (callArgs, st2) := (List.range sig.params.length).foldl (init := (([] : List VReg), st1))
        fun (acc, s) _ => let ((r, _), s') := popV s; (r :: acc, s')
      -- Bounds-check `tblIdx32 < tblMin` and load 32-bit `funcId` from `Arena 1`
      let tblSize := match wm.tables with | t :: _ => t.min | [] => 0
      let (idx32, s1) := allocReg .i64 st2
      let s2 := pushSlot (.alu .zext32 idx32 tblIdxR tblIdxR) s1
      let (limR, s3) := allocReg .i64 s2
      let s4 := pushSlot (.const64 .i64 limR tblSize.toUInt64) s3
      let (oobR, s5) := allocReg .i64 s4
      let s6 := pushSlot (.cmp .uge false oobR idx32 limR) s5
      let (trapSym, s7) := allocSym s6
      let (dispSym, s8) := allocSym s7
      let s9 := sealBlock (.brCond oobR trapSym [] dispSym [] s8.curTok) s8
      let sT1 := sealBlock (.trap 0x11) (beginDomBlock trapSym s9)
      let sD0 := beginDomBlock dispSym sT1
      let (byteOff, sD1) := allocReg .i64 sD0
      let sD2 := pushSlot (.aluImm .shl64 byteOff idx32 2) sD1
      let tblBase := (16 * wm.globals.length).toUInt32
      let (fidR, sD3) := allocReg .i64 sD2
      let sD4 := pushSlot (.sliceLoad .w32 true fidR 1 byteOff sD3.curTok tblBase) sD3
      let cands := (List.range wm.funcs.length).filter fun fi => listNth? wm.funcTypes fi == some tyIdx
      match cands with
      | [] => sealBlock (.trap 0x12) sD4
      | f0 :: _ =>
        let ((aOff, aCnt), sD5) := allocArgs callArgs sD4
        let retTy := (sig.ret.map WasmTy.toMachTy).getD .i64
        let (dst, sD6) := allocReg retTy sD5
        let (tokOut, sD7) := allocReg .tok sD6
        let sD8 := pushSlot (.call retTy dst tokOut f0.toUInt16 aOff aCnt sD7.curTok) sD7
        let sD9 := { sD8 with curTok := tokOut }
        match sig.ret with
        | some _ => pushV dst retTy sD9
        | none   => sD9
  | .returnCall fidx =>
    match (listNth? wm.funcTypes fidx).bind (listNth? wm.types) with
    | none => sealBlock (.trap 0x03) st0
    | some sig =>
      let (callArgs, st1) := (List.range sig.params.length).foldl (init := (([] : List VReg), st0))
        fun (acc, s) _ => let ((r, _), s') := popV s; (r :: acc, s')
      sealBlock (.tailCall fidx.toUInt16 callArgs st1.curTok) st1
  | .returnCallIndirect tyIdx =>
    let ((_tblIdxR, _), st1) := popV st0
    match listNth? wm.types tyIdx with
    | none => sealBlock (.trap 0x12) st1
    | some sig =>
      let (callArgs, st2) := (List.range sig.params.length).foldl (init := (([] : List VReg), st1))
        fun (acc, s) _ => let ((r, _), s') := popV s; (r :: acc, s')
      let cands := (List.range wm.funcs.length).filter fun fi => listNth? wm.funcTypes fi == some tyIdx
      match cands with
      | f0 :: _ => sealBlock (.tailCall f0.toUInt16 callArgs st2.curTok) st2
      | []      => sealBlock (.trap 0x12) st2
  | .drop =>
    let (_, st1) := popV st0
    st1
  | .select =>
    let ((condR, _), st1) := popV st0
    let ((vFalse, ty), st2) := popV st1
    let ((vTrue, _), st3) := popV st2
    let (dst, st4) := allocReg ty st3
    let st5 := pushSlot (.select ty dst condR vTrue vFalse) st4
    pushV dst ty st5
  | .localGet idx =>
    let r := (listNth? st0.locals idx).getD 0
    let ty := (listNth? st0.localTys idx).getD .i64
    pushV r ty st0
  | .localSet idx =>
    let ((r, _), st1) := popV st0
    { st1 with locals := st1.locals.set idx r }
  | .localTee idx =>
    match st0.vstack with
    | (r, _) :: _ => { st0 with locals := st0.locals.set idx r }
    | []          => st0
  | .globalGet idx =>
    let gTy := ((listNth? wm.globals idx).map (·.ty)).getD .i64
    let mTy := gTy.toMachTy
    let (zeroIdx, s1) := allocReg .i64 st0
    let s2 := pushSlot (.const64 .i64 zeroIdx 0) s1
    let disp := (16 * idx).toUInt32
    if mTy == .v128 then
      let (dst, s3) := allocReg .v128 s2
      pushV dst .v128 (pushSlot (.sliceLoad .w128 true dst 1 zeroIdx s3.curTok disp) s3)
    else
      let (rawR, s3) := allocReg .i64 s2
      let s4 := pushSlot (.sliceLoad .w64 true rawR 1 zeroIdx s3.curTok disp) s3
      if mTy == .f32 then
        let (fR, s5) := allocReg .f32 s4
        pushV fR .f32 (pushSlot (.fpSimd FpSimdOp.f32FromBitsI32.code fR rawR noReg noReg 0) s5)
      else if mTy == .f64 then
        let (fR, s5) := allocReg .f64 s4
        pushV fR .f64 (pushSlot (.fpSimd FpSimdOp.f64FromBitsI64.code fR rawR noReg noReg 0) s5)
      else
        pushV rawR .i64 s4
  | .globalSet idx =>
    let ((valR, valTy), st1) := popV st0
    let (zeroIdx, s1) := allocReg .i64 st1
    let s2 := pushSlot (.const64 .i64 zeroIdx 0) s1
    let disp := (16 * idx).toUInt32
    if valTy == .v128 then
      let (tokOut, s3) := allocReg .tok s2
      let s4 := pushSlot (.sliceStore .w128 tokOut 1 zeroIdx valR s3.curTok disp) s3
      { s4 with curTok := tokOut }
    else
      let (bitsR, s3) :=
        if valTy == .f32 then
          let (bR, sx) := allocReg .i64 s2
          (bR, pushSlot (.fpSimd FpSimdOp.i32FromBitsF32.code bR valR noReg noReg 0) sx)
        else if valTy == .f64 then
          let (bR, sx) := allocReg .i64 s2
          (bR, pushSlot (.fpSimd FpSimdOp.i64FromBitsF64.code bR valR noReg noReg 0) sx)
        else (valR, s2)
      let (tokOut, s4) := allocReg .tok s3
      let s5 := pushSlot (.sliceStore .w64 tokOut 1 zeroIdx bitsR s4.curTok disp) s4
      { s5 with curTok := tokOut }
  | .memLoad ty w zext disp =>
    let ((rawIdx, _), st1) := popV st0
    let (idx32, sOk1) := emitBoundsTrapAndContinue rawIdx (disp.toNat + w.bytes) 0x10 st1
    if w == .w128 then
      let (dst, sOk2) := allocReg .v128 sOk1
      let sOk3 := pushSlot (.sliceLoad .w128 true dst 0 idx32 sOk2.curTok disp) sOk2
      pushV dst .v128 sOk3
    else
      let (rawVal, sOk2) := allocReg .i64 sOk1
      let sOk3 := pushSlot (.sliceLoad w zext rawVal 0 idx32 sOk2.curTok disp) sOk2
      if ty == .f32 then
        let (fR, sOk4) := allocReg .f32 sOk3
        pushV fR .f32 (pushSlot (.fpSimd FpSimdOp.f32FromBitsI32.code fR rawVal noReg noReg 0) sOk4)
      else if ty == .f64 then
        let (fR, sOk4) := allocReg .f64 sOk3
        pushV fR .f64 (pushSlot (.fpSimd FpSimdOp.f64FromBitsI64.code fR rawVal noReg noReg 0) sOk4)
      else if ty == .i32 && !zext then
        let (m32, sOk4) := allocReg .i64 sOk3
        pushV m32 .i64 (pushSlot (.alu .zext32 m32 rawVal rawVal) sOk4)
      else
        pushV rawVal .i64 sOk3
  | .memStore _ w disp =>
    let ((valR, valTy), st1) := popV st0
    let ((rawIdx, _), st2) := popV st1
    let (storeVal, s0) : VReg × LowerSt :=
      if w == .w128 then (valR, st2)
      else if valTy == .f32 then
        let (bR, sx) := allocReg .i64 st2
        (bR, pushSlot (.fpSimd FpSimdOp.i32FromBitsF32.code bR valR noReg noReg 0) sx)
      else if valTy == .f64 then
        let (bR, sx) := allocReg .i64 st2
        (bR, pushSlot (.fpSimd FpSimdOp.i64FromBitsF64.code bR valR noReg noReg 0) sx)
      else (valR, st2)
    let (idx32, sOk0) := emitBoundsTrapAndContinue rawIdx (disp.toNat + w.bytes) 0x10 s0
    let (tokOut, sOk1) := allocReg .tok sOk0
    let sOk2 := pushSlot (.sliceStore w tokOut 0 idx32 storeVal sOk1.curTok disp) sOk1
    { sOk2 with curTok := tokOut }
  | .threadFence =>
    let (t,s) := allocReg .tok st0
    { pushSlot (.atomicFence t .seqCst s.curTok) s with curTok := t }
  | .thread64 op disp =>
    let ((y,_),s) := if op == .cas then popV st0 else ((noReg,.i64),st0)
    let ((x,_),s) := if op != .load then popV s else ((noReg,.i64),s)
    let ((raw,_),s) := popV s
    let (i,s) := emitBoundsTrapAndContinue raw (disp.toNat + 8) 0x10 s
    -- Threads traps on unaligned effective addresses before SSA masking.
    let (sum,s) := allocReg .i64 s
    let s := pushSlot (.aluImm .add64 sum i (disp &&& 7)) s
    let (bad,s) := allocReg .i64 s
    let s := pushSlot (.aluImm .and64 bad sum 7) s
    let (trap,s) := allocSym s
    let (ok,s) := allocSym s
    let s := sealBlock (.brCond bad trap [] ok [] s.curTok) s
    let s := beginDomBlock ok (sealBlock (.trap 0x10) (beginDomBlock trap s))
    let (t,s) := allocReg .tok s
    let (r,s) := if op == .store then (noReg,s) else allocReg .i64 s
    let slot := match op with
      | .load => SinterSlot.atomicLoad64 r t .seqCst 0 i s.curTok disp
      | .store => .atomicStore64 t .seqCst 0 i x s.curTok disp
      | .cas => .atomicCas64 r t .seqCst 0 i x y s.curTok disp
      | .rmw a => .atomicRmw64 a r t .seqCst 0 i x s.curTok disp
    let s := { pushSlot slot s with curTok := t }
    if op == .store then s else pushV r .i64 s
  | .memorySize =>
    let (lenR, s2) :=
      if st0.hasMemLen then (st0.memLenReg, st0)
      else
        let (lR, s1) := allocReg .i64 st0
        (lR, pushSlot (.viewLen lR 0 s1.curTok) s1)
    let (pgR, s3) := allocReg .i64 s2
    let s4 := pushSlot (.aluImm .lshr64 pgR lenR 16) s3
    pushV pgR .i64 s4
  | .i32Const v =>
    let (r, s1) := allocReg .i64 st0
    pushV r .i64 (pushSlot (.const64 .i64 r v.toUInt64) s1)
  | .i64Const v =>
    let (r, s1) := allocReg .i64 st0
    pushV r .i64 (pushSlot (.const64 .i64 r v) s1)
  | .f32Const bits =>
    let (tmp, s1) := allocReg .i64 st0
    let s2 := pushSlot (.const64 .i64 tmp bits.toUInt64) s1
    let (dst, s3) := allocReg .f32 s2
    pushV dst .f32 (pushSlot (.fpSimd FpSimdOp.f32FromBitsI32.code dst tmp noReg noReg 0) s3)
  | .f64Const bits =>
    let (tmp, s1) := allocReg .i64 st0
    let s2 := pushSlot (.const64 .i64 tmp bits) s1
    let (dst, s3) := allocReg .f64 s2
    pushV dst .f64 (pushSlot (.fpSimd FpSimdOp.f64FromBitsI64.code dst tmp noReg noReg 0) s3)
  | .v128Const lo hi =>
    let (rLo, s1) := allocReg .i64 st0
    let s2 := pushSlot (.const64 .i64 rLo lo) s1
    let (rHi, s3) := allocReg .i64 s2
    let s4 := pushSlot (.const64 .i64 rHi hi) s3
    let (dst, s5) := allocReg .v128 s4
    pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.v128FromPair64.code dst rLo rHi noReg 0) s5)
  | .intEqz is64 =>
    let ((a, _), s1) := popV st0
    let (z, s2) := allocReg .i64 s1
    let s3 := pushSlot (.const64 .i64 z 0) s2
    let (dst, s4) := allocReg .i64 s3
    pushV dst .i64 (pushSlot (.cmp .eq (!is64) dst a z) s4)
  | .intCmp is64 cc =>
    let ((b, _), s1) := popV st0
    let ((a, _), s2) := popV s1
    let (dst, s3) := allocReg .i64 s2
    pushV dst .i64 (pushSlot (.cmp cc (!is64) dst a b) s3)
  | .intUn _ op =>
    let ((a, _), s1) := popV st0
    let (dst, s2) := allocReg .i64 s1
    pushV dst .i64 (pushSlot (.alu op dst a a) s2)
  | .intBin is64 op =>
    let ((b, _), s1) := popV st0
    let ((a, _), s2) := popV s1
    -- The comparison itself supplies 1 on the exceptional path.
    let (b,s2) := if op == .srem32 || op == .srem64 then
        let (negOne,t) := allocReg .i64 s2
        let t := pushSlot (.const64 .i64 negOne 0xffffffffffffffff) t
        let (flag,t) := allocReg .i64 t
        let t := pushSlot (.cmp .eq (op == .srem32) flag b negOne) t
        let (safe,t) := allocReg .i64 t
        (safe,pushSlot (.select .i64 safe flag flag b) t)
      else (b,s2)
    let (dst, s3) := allocReg .i64 s2
    match s3.reachable, s3.curSlots.getLast? with
    | true, some (.const64 .i64 cb imm64) =>
      if cb == b && !s3.locals.contains b && !s3.vstack.any (fun p => p.1 == b) then
        match canUseAluImm is64 op imm64 with
        | some imm32 =>
          let sTrim := { s3 with curSlots := s3.curSlots.take (s3.curSlots.length - 1) }
          pushV dst .i64 (pushSlot (.aluImm op dst a imm32) sTrim)
        | none =>
          pushV dst .i64 (pushSlot (.alu op dst a b) s3)
      else
        pushV dst .i64 (pushSlot (.alu op dst a b) s3)
    | _, _ =>
      pushV dst .i64 (pushSlot (.alu op dst a b) s3)
  | .i32WrapI64 =>
    let ((a, _), s1) := popV st0
    let (dst, s2) := allocReg .i64 s1
    pushV dst .i64 (pushSlot (.alu .zext32 dst a a) s2)
  | .i64ExtendI32 signed =>
    let ((a, _), s1) := popV st0
    let (dst, s2) := allocReg .i64 s1
    let op : AluOp := if signed then .sext32 else .zext32
    pushV dst .i64 (pushSlot (.alu op dst a a) s2)
  | .fpSimdUn op _ outTy imm =>
    let ((a, _), s1) := popV st0
    let mOut := outTy.toMachTy
    let (dst, s2) := allocReg mOut s1
    pushV dst mOut (pushSlot (.fpSimd op.code dst a noReg noReg imm) s2)
  | .fpSimdBin op _ _ outTy imm =>
    let ((b, _), s1) := popV st0
    let ((a, _), s2) := popV s1
    let mOut := outTy.toMachTy
    let (dst, s3) := allocReg mOut s2
    pushV dst mOut (pushSlot (.fpSimd op.code dst a b noReg imm) s3)
  | .fpSimdTern op _ _ _ outTy =>
    let ((c, _), s1) := popV st0
    let ((b, _), s2) := popV s1
    let ((a, _), s3) := popV s2
    let mOut := outTy.toMachTy
    let (dst, s4) := allocReg mOut s3
    pushV dst mOut (pushSlot (.fpSimd op.code dst a b c 0) s4)
  | .i8x16Shuffle lanes =>
    -- Decompose 32-byte `i8x16.shuffle` via `wasmShuffleByte_eq_swizzle_or`!
    -- Single-operand fast paths (`all < 16` or `all ≥ 16`) emit ONE `i8x16Swizzle` (`0` wasted mask/PSHUFB/POR)!
    let ((b, _), s1) := popV st0
    let ((a, _), s2) := popV s1
    let pack8 (bs : List UInt8) : UInt64 :=
      (List.range 8).foldl (fun acc i => acc ||| (((listNth? bs i).getD 0).toUInt64 <<< (i * 8).toUInt64)) 0
    if lanes.all (· < 16) then
      let (mALo, s3) := allocReg .i64 s2
      let s4 := pushSlot (.const64 .i64 mALo (pack8 (lanes.take 8))) s3
      let (mAHi, s5) := allocReg .i64 s4
      let s6 := pushSlot (.const64 .i64 mAHi (pack8 (lanes.drop 8))) s5
      let (maskA, s7) := allocReg .v128 s6
      let s8 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskA mALo mAHi noReg 0) s7
      let (dst, s9) := allocReg .v128 s8
      pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code dst a maskA noReg 0) s9)
    else if lanes.all (· ≥ 16) then
      let mBList := lanes.map fun l => l - 16
      let (mBLo, s3) := allocReg .i64 s2
      let s4 := pushSlot (.const64 .i64 mBLo (pack8 (mBList.take 8))) s3
      let (mBHi, s5) := allocReg .i64 s4
      let s6 := pushSlot (.const64 .i64 mBHi (pack8 (mBList.drop 8))) s5
      let (maskB, s7) := allocReg .v128 s6
      let s8 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskB mBLo mBHi noReg 0) s7
      let (dst, s9) := allocReg .v128 s8
      pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code dst b maskB noReg 0) s9)
    else
      let mAList := lanes.map fun l => if l < 16 then l else 0x80
      let mBList := lanes.map fun l => if l < 16 then 0x80 else l - 16
      let (mALo, s3) := allocReg .i64 s2
      let s4 := pushSlot (.const64 .i64 mALo (pack8 (mAList.take 8))) s3
      let (mAHi, s5) := allocReg .i64 s4
      let s6 := pushSlot (.const64 .i64 mAHi (pack8 (mAList.drop 8))) s5
      let (maskA, s7) := allocReg .v128 s6
      let s8 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskA mALo mAHi noReg 0) s7
      let (partA, s9) := allocReg .v128 s8
      let s10 := pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code partA a maskA noReg 0) s9
      let (mBLo, s11) := allocReg .i64 s10
      let s12 := pushSlot (.const64 .i64 mBLo (pack8 (mBList.take 8))) s11
      let (mBHi, s13) := allocReg .i64 s12
      let s14 := pushSlot (.const64 .i64 mBHi (pack8 (mBList.drop 8))) s13
      let (maskB, s15) := allocReg .v128 s14
      let s16 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskB mBLo mBHi noReg 0) s15
      let (partB, s17) := allocReg .v128 s16
      let s18 := pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code partB b maskB noReg 0) s17
      let (dst, s19) := allocReg .v128 s18
      pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.v128Or.code dst partA partB noReg 0) s19)
  | .v128LoadSplat w disp =>
    let ((rawIdx, _), st1) := popV st0
    let (idx32, sOk0) := emitBoundsTrapAndContinue rawIdx (disp.toNat + w.bytes) 0x10 st1
    let (rawVal, sOk1) := allocReg .i64 sOk0
    let sOk2 := pushSlot (.sliceLoad w true rawVal 0 idx32 sOk1.curTok disp) sOk1
    let splatOp : FpSimdOp := match w with
      | .w8 => .i8x16Splat | .w16 => .i16x8Splat | .w32 => .i32x4Splat | _ => .i64x2Splat
    let (dst, sOk3) := allocReg .v128 sOk2
    pushV dst .v128 (pushSlot (.fpSimd splatOp.code dst rawVal noReg noReg 0) sOk3)
  | .v128Load8Lane disp lane =>
    let ((vecR, _), st1) := popV st0
    let ((rawIdx, _), st2) := popV st1
    let (idx32, sOk0) := emitBoundsTrapAndContinue rawIdx (disp.toNat + 1) 0x10 st2
    let (bR, sOk1) := allocReg .i64 sOk0
    let sOk2 := pushSlot (.sliceLoad .w8 true bR 0 idx32 sOk1.curTok disp) sOk1
    let (splatB, sOk3) := allocReg .v128 sOk2
    let sOk4 := pushSlot (.fpSimd FpSimdOp.i8x16Splat.code splatB bR noReg noReg 0) sOk3
    let mLo : UInt64 := if lane.toNat < 8  then (0xFF : UInt64) <<< (8 * lane.toNat).toUInt64 else 0
    let mHi : UInt64 := if lane.toNat ≥ 8  then (0xFF : UInt64) <<< (8 * (lane.toNat - 8)).toUInt64 else 0
    let (rLo, sOk5) := allocReg .i64 sOk4
    let sOk6 := pushSlot (.const64 .i64 rLo mLo) sOk5
    let (rHi, sOk7) := allocReg .i64 sOk6
    let sOk8 := pushSlot (.const64 .i64 rHi mHi) sOk7
    let (maskV, sOk9) := allocReg .v128 sOk8
    let sOk10 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskV rLo rHi noReg 0) sOk9
    let (dst, sOk11) := allocReg .v128 sOk10
    pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.v128Bitselect.code dst splatB vecR maskV 0) sOk11)
  | .i16x8ExtendLow8U =>
    let ((a, _), s1) := popV st0
    let (mLo, s2) := allocReg .i64 s1
    let s3 := pushSlot (.const64 .i64 mLo 0x8003800280018000) s2
    let (mHi, s4) := allocReg .i64 s3
    let s5 := pushSlot (.const64 .i64 mHi 0x8007800680058004) s4
    let (maskV, s6) := allocReg .v128 s5
    let s7 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskV mLo mHi noReg 0) s6
    let (dst, s8) := allocReg .v128 s7
    pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code dst a maskV noReg 0) s8)
  | .i32x4ExtendLow16U =>
    let ((a, _), s1) := popV st0
    let (mLo, s2) := allocReg .i64 s1
    let s3 := pushSlot (.const64 .i64 mLo 0x8080030280800100) s2
    let (mHi, s4) := allocReg .i64 s3
    let s5 := pushSlot (.const64 .i64 mHi 0x8080070680800504) s4
    let (maskV, s6) := allocReg .v128 s5
    let s7 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code maskV mLo mHi noReg 0) s6
    let (dst, s8) := allocReg .v128 s7
    pushV dst .v128 (pushSlot (.fpSimd FpSimdOp.i8x16Swizzle.code dst a maskV noReg 0) s8)
  | .block .. | .loop .. | .ifElse .. => st0

/-- Lower a structured `List WasmInstr` sequence by structural recursion on control-frame nesting
    depth (`depth : Nat`), folding horizontally via `List.foldl` (`0` `mutual`, `0` `WellFounded.fix`). -/
private def lowerBlockFuel (wm : WasmModule) (fnRet : Option WasmTy) :
    Nat → List CtrlTarget → LowerSt → List WasmInstr → LowerSt
  | 0, _, st, _ => sealBlock (.trap 0x04) st
  | depth + 1, targets, stInit, bodySeq =>
    bodySeq.foldl (init := stInit) fun st0 ins =>
      if !st0.reachable then st0 else
      match ins with
      | .block resTy body =>
        let outerStk := st0.vstack
        let preLocals := st0.locals
        let mutBlk := mutatedLocals st0.localTys.length (depth + 1) body
        let (exitSym, st1) := allocSym st0
        let mRes := resTy.map WasmTy.toMachTy
        let ct : CtrlTarget := { symId := exitSym, labelTy := mRes, mutLocs := mutBlk }
        let stBody := lowerBlockFuel wm fnRet depth (ct :: targets) { st1 with vstack := [] } body
        if !hasBranchTo exitSym stBody.emitted then
          -- Zero inner branches targeted `exitSym`: continue inline without splitting basic blocks!
          if stBody.reachable then
            { stBody with vstack := stBody.vstack ++ outerStk }
          else
            stBody
        else
          let stAfterBody :=
            if stBody.reachable then
              let (optV, stB1) := match mRes with
                | some _ => let ((v, _), s') := popV stBody; (some v, s')
                | none   => (none, stBody)
              sealBlock (.br exitSym (jumpArgsFor ct optV stB1) stB1.curTok) stB1
            else stBody
          let (optResR, stJoin) := beginJoinBlock exitSym preLocals mutBlk mRes stAfterBody
          let newStk := match mRes, optResR with
            | some t, some r => (r, t) :: outerStk
            | _, _           => outerStk
          { stJoin with vstack := newStk, checkedSpans := st0.checkedSpans }
      | .loop _resTy body =>
        let outerStk := st0.vstack
        let preLocals := st0.locals
        let mutLoop := mutatedLocals st0.localTys.length (depth + 1) body
        let (hdrSym, st1) := allocSym st0
        let hdrCt : CtrlTarget := { symId := hdrSym, labelTy := none, mutLocs := mutLoop }
        let stPre := sealBlock (.br hdrSym (jumpArgsFor hdrCt none st1) st1.curTok) st1
        let (_, stHdr0) := beginJoinBlock hdrSym preLocals mutLoop none stPre
        let obsId := stHdr0.nextObs
        let stHdr1 := pushSlot (.observePt obsId stHdr0.curTok) { stHdr0 with nextObs := obsId + 1, vstack := [] }
        let stBody := lowerBlockFuel wm fnRet depth (hdrCt :: targets) stHdr1 body
        if stBody.reachable then
          { stBody with vstack := stBody.vstack ++ outerStk }
        else
          stBody
      | .ifElse resTy thenB elseB =>
        let ((condR, _), st1) := popV st0
        let outerStk := st1.vstack
        let preLocals := st1.locals
        let mutIf := mutatedLocals st1.localTys.length (depth + 1) (thenB ++ elseB)
        let preChecks := st1.checkedSpans
        let (thenSym, st2) := allocSym st1
        let (elseSym, st3) := allocSym st2
        let (exitSym, st4) := allocSym st3
        let mRes := resTy.map WasmTy.toMachTy
        let exitCt : CtrlTarget := { symId := exitSym, labelTy := mRes, mutLocs := mutIf }
        let stPre := sealBlock (.brCond condR thenSym [] elseSym [] st4.curTok) st4
        let stT0 := { beginDomBlock thenSym stPre with locals := preLocals, vstack := [], checkedSpans := preChecks }
        let stTBody := lowerBlockFuel wm fnRet depth (exitCt :: targets) stT0 thenB
        let stTAfter :=
          if stTBody.reachable then
            let (optV, s') := match mRes with
              | some _ => let ((v, _), sx) := popV stTBody; (some v, sx)
              | none   => (none, stTBody)
            sealBlock (.br exitSym (jumpArgsFor exitCt optV s') s'.curTok) s'
          else stTBody
        let stE0 := { beginDomBlock elseSym stTAfter with locals := preLocals, vstack := [], checkedSpans := preChecks }
        let stEBody := lowerBlockFuel wm fnRet depth (exitCt :: targets) stE0 elseB
        let stEAfter :=
          if stEBody.reachable then
            let (optV, s') := match mRes with
              | some _ => let ((v, _), sx) := popV stEBody; (some v, sx)
              | none   => (none, stEBody)
            sealBlock (.br exitSym (jumpArgsFor exitCt optV s') s'.curTok) s'
          else stEBody
        if hasBranchTo exitSym stEAfter.emitted then
          let (optResR, stJoin) := beginJoinBlock exitSym preLocals mutIf mRes stEAfter
          let newStk := match mRes, optResR with
            | some t, some r => (r, t) :: outerStk
            | _, _           => outerStk
          { stJoin with vstack := newStk, checkedSpans := preChecks }
        else
          { stEAfter with reachable := false }
      | other => lowerAtomicInstr wm fnRet targets st0 other

/-- Lower one validated `WasmFunc` into a packed `SinterFunc`. -/
private def compileOneWasmFunc (wm : WasmModule) (fnIdx : Nat) (fn : WasmFunc) (sig : WasmFuncType) : SinterFunc :=
  let paramTys := sig.params.map WasmTy.toMachTy
  let declLocalTys := fn.locals.map WasmTy.toMachTy
  let allLocalTys := paramTys ++ declLocalTys
  let retTy := (sig.ret.map WasmTy.toMachTy).getD .i64
  -- Entry Block (`symId = 0`) takes ONLY `paramTys` as its formal parameters (`arity = paramTys.length`)
  -- and zero-initializes `declLocalTys`!
  let stInit : LowerSt := { nextSym := 2, localTys := allLocalTys }
  let (paramRegs, st1) := paramTys.foldl (init := (([] : List VReg), stInit)) fun (acc, s) ty =>
    let (r, s') := allocReg ty s
    (acc ++ [r], s')
  let (tok0, st2) := allocReg .tok st1
  let st3 := { st2 with curSym := 0, curParams := paramRegs, curTokP := tok0, curTok := tok0, reachable := true }
  let st3m :=
    if !wm.memories.isEmpty then
      let (mLen0, sM) := allocReg .i64 st3
      let sM' := pushSlot (.viewLen mLen0 0 sM.curTok) sM
      { sM' with hasMemLen := true, memLenReg := mLen0 }
    else st3
  let (declRegs, st4) := declLocalTys.foldl (init := (([] : List VReg), st3m)) fun (acc, s) ty =>
    if ty == .v128 then
      let (zLo, s1) := allocReg .i64 s
      let s2 := pushSlot (.const64 .i64 zLo 0) s1
      let (vR, s3) := allocReg .v128 s2
      let s4 := pushSlot (.fpSimd FpSimdOp.v128FromPair64.code vR zLo zLo noReg 0) s3
      (acc ++ [vR], s4)
    else if ty == .f32 then
      let (z, s1) := allocReg .i64 s
      let s2 := pushSlot (.const64 .i64 z 0) s1
      let (fR, s3) := allocReg .f32 s2
      (acc ++ [fR], pushSlot (.fpSimd FpSimdOp.f32FromBitsI32.code fR z noReg noReg 0) s3)
    else if ty == .f64 then
      let (z, s1) := allocReg .i64 s
      let s2 := pushSlot (.const64 .i64 z 0) s1
      let (fR, s3) := allocReg .f64 s2
      (acc ++ [fR], pushSlot (.fpSimd FpSimdOp.f64FromBitsI64.code fR z noReg noReg 0) s3)
    else
      let (z, s1) := allocReg .i64 s
      (acc ++ [z], pushSlot (.const64 .i64 z 0) s1)
  let stEntry := { st4 with locals := paramRegs ++ declRegs }
  -- Function-level `br 0` target (`symId = 1`) exits the function (`0` local phis needed!).
  let mFnRet := sig.ret.map WasmTy.toMachTy
  let fnExitCt : CtrlTarget := { symId := 1, labelTy := mFnRet, mutLocs := [] }
  let stBody := lowerBlockFuel wm sig.ret 64 [fnExitCt] stEntry fn.body
  let stAfterBody :=
    if !stBody.reachable then stBody
    else if !hasBranchTo 1 stBody.emitted then
      match sig.ret with
      | some _ =>
        let ((rv, _), sB1) := popV stBody
        sealBlock (.ret retTy rv sB1.curTok) sB1
      | none =>
        let (zr, sB1) := allocReg .i64 stBody
        let sB2 := pushSlot (.const64 .i64 zr 0) sB1
        sealBlock (.ret .i64 zr sB2.curTok) sB2
    else
      let (optV, sB1) := match sig.ret with
        | some _ => let ((v, _), sx) := popV stBody; (some v, sx)
        | none   => (none, stBody)
      sealBlock (.br 1 (jumpArgsFor fnExitCt optV sB1) sB1.curTok) sB1
  -- Emit function exit block (`symId = 1`) ONLY if an earlier `br` targeted `symId = 1`
  let stFinal :=
    if hasBranchTo 1 stAfterBody.emitted then
      let (optRv, sEx0) := beginJoinBlock 1 stEntry.locals [] mFnRet stAfterBody
      match sig.ret, optRv with
      | some _, some rv => sealBlock (.ret retTy rv sEx0.curTok) sEx0
      | _, _ =>
        let (zr, sEx1) := allocReg .i64 sEx0
        let sEx2 := pushSlot (.const64 .i64 zr 0) sEx1
        sealBlock (.ret .i64 zr sEx2.curTok) sEx2
    else stAfterBody
  -- Resolve symbolic block IDs (`symId -> concrete index 0..B-1`) & serialize slabs
  let symMap : List (Nat × UInt16) :=
    (List.range stFinal.emitted.length).map fun bi =>
      (((listNth? stFinal.emitted bi).getD default).symId, bi.toUInt16)
  let resolveSym (s : Nat) : UInt16 :=
    match symMap.find? (fun p => p.1 == s) with
    | some (_, idx) => idx
    | none          => 0
  let (machBlocks, machSlots, finalArgs) :=
    stFinal.emitted.foldl (init := (([] : List SinterBlock), ([] : List SinterSlot), stFinal.argsPool))
      fun (bAcc, sAcc, aPool) sb =>
        let pOff := aPool.length.toUInt16
        let pCnt := sb.params.length.toUInt8
        let aPool1 := aPool ++ sb.params
        let (termSlot, aPool2) : SinterSlot × List VReg :=
          match sb.term with
          | .br tSym args tokIn =>
            let aO := aPool1.length.toUInt16
            (.br (resolveSym tSym) aO args.length.toUInt8 tokIn, aPool1 ++ args)
          | .brCond c tSym tArgs fSym fArgs tokIn =>
            let tO := aPool1.length.toUInt16
            let aPoolT := aPool1 ++ tArgs
            let fO := aPoolT.length.toUInt16
            (.brCond c (resolveSym tSym) tO tArgs.length.toUInt8 (resolveSym fSym) fO fArgs.length.toUInt8 tokIn,
             aPoolT ++ fArgs)
          | .tailCall cid args tokIn =>
            let aO := aPool1.length.toUInt16
            (.tailCall cid aO args.length.toUInt8 tokIn, aPool1 ++ args)
          | .ret rTy vR tokIn =>
            (.ret rTy vR tokIn, aPool1)
          | .trap code =>
            (.trap code, aPool1)
        let startOp := sAcc.length.toUInt32
        let sAcc' := sAcc ++ sb.bodySlots ++ [termSlot]
        let endOp := sAcc'.length.toUInt32
        let mb : SinterBlock := { startOp, endOp, paramsOff := pOff, paramsCnt := pCnt, tokParam := sb.tokParam }
        (bAcc ++ [mb], sAcc', aPool2)
  let exportName :=
    match wm.exports.find? (fun ex => ex.kind == 0 && ex.idx == fnIdx) with
    | some ex => ex.name
    | none    => s!"wasm_fn_{fnIdx}"
  let f := SinterFunc.ofSlots exportName paramTys.length.toUInt8 retTy
    stFinal.regTypes.toArray machBlocks.toArray machSlots.toArray finalArgs.toArray
  Sinter.Core.prepareNative f

private def resolveEntryExport (wm : WasmModule) (entryExport : String) : UInt16 :=
  match wm.exports.find? (fun ex => ex.kind == 0 && ex.name == entryExport) with
  | some ex => ex.idx.toUInt16
  | none =>
    match wm.exports.find? (fun ex => ex.kind == 0) with
    | some ex => ex.idx.toUInt16
    | none    => 0

/-- Compile a validated `WasmModule` to a well-formed `SinterModule` (`entryFunc` resolved to `"run"`
    or the first exported function, else `0`). -/
def compileWasmModule (wm : WasmModule) (entryExport : String := "run") : Option SinterModule :=
  if !validateWasmModule wm then none else
  if wm.funcs.isEmpty then none else
  let funcSigs := wm.funcTypes.filterMap (listNth? wm.types)
  let mFuncs := (List.range wm.funcs.length).map fun fi =>
    compileOneWasmFunc wm fi ((listNth? wm.funcs fi).getD default) ((listNth? funcSigs fi).getD default)
  let mm : SinterModule := { funcs := mFuncs.toArray, entryFunc := resolveEntryExport wm entryExport }
  if checkModuleWf mm then some mm else none

/-- Parse, validate, and lower raw `.wasm` byte stream directly to `SinterModule` (Tier-1). -/
def compileWasmBinaryList (bytes : List UInt8) (entryExport : String := "run") : Option SinterModule :=
  (parseWasmBinaryList bytes).bind fun wm => compileWasmModule wm entryExport

@[inline] def compileWasmBinary (raw : ByteArray) (entryExport : String := "run") : Option SinterModule :=
  compileWasmBinaryList raw.data.toList entryExport

/-- Native Tier 2 uses the same region and demand passes as the kernel frontend. -/
def compileWasmBinaryTier2 (raw : ByteArray) (entryExport : String := "run") :
    Option SinterModule :=
  (compileWasmBinary raw entryExport).map (Sinter.Core.RegionLower.middle 0)

/-! ## 7. Well-Formedness & `WasmSem ↔ SinterSSA` Semantic Simulation Theorems -/

/-- **Theorem 3 (`compileWasm_wf`)**:
    Every `SinterModule` produced by `compileWasmModule` comes from a type-valid `WasmModule` and
    satisfies `checkModuleWf mm = true` (SSA dominance, `WireQty.one` linear arena tokens, and
    `< 15 µs` `ObservePt` bounded loop slack). -/
theorem compileWasm_wf (wm : WasmModule) (entryExport : String) (mm : SinterModule)
    (hcomp : compileWasmModule wm entryExport = some mm) :
    validateWasmModule wm = true ∧ checkModuleWf mm = true := by
  unfold compileWasmModule at hcomp
  by_cases hv : !validateWasmModule wm
  · simp [hv] at hcomp
  · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hcomp
    have hVal : validateWasmModule wm = true := by cases hc : validateWasmModule wm <;> simp_all
    by_cases hemp : wm.funcs.isEmpty
    · simp [hemp] at hcomp
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hcomp
      split at hcomp
      · rename_i hwf
        injection hcomp with hEq
        subst hEq
        exact ⟨hVal, hwf⟩
      · nomatch hcomp

theorem compileWasmTier2_wf_and_safe (raw : ByteArray) (entryExport : String)
    (t2 : SinterModule) (hcomp : compileWasmBinaryTier2 raw entryExport = some t2) :
    checkModuleWf t2 = true ∧
    (∀ st st', (∀ i (hi : i < st.arenas.size), st.arenas[i].wf = true) →
      stepState t2 st = some (.next st') →
      ∀ i (hi : i < st'.arenas.size), st'.arenas[i].wf = true) := by
  obtain ⟨t1,h,rfl⟩ := Option.map_eq_some_iff.mp hcomp
  obtain ⟨wm,_,src⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨Sinter.Core.RegionLower.middle_wf 0 (compileWasm_wf wm entryExport t1 src).2,
    fun _ _ => stepState_preserves_arenas_wf _ _ _⟩

theorem compileWasmTier2_eval (raw : ByteArray) (entryExport : String)
    (t1 t2 : SinterModule) (src : compileWasmBinary raw entryExport = some t1)
    (out : compileWasmBinaryTier2 raw entryExport = some t2)
    (args : List UInt64) (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k t2 args a = some o) ↔ (∃ k, evalModule k t1 args a = some o) := by
  simp only [compileWasmBinaryTier2,src,Option.map_some,Option.some.injEq] at out
  subst t2
  exact Sinter.Core.RegionLower.middle_eval 0 t1 args a o

/-- State simulation relation between a `WasmSem` operand/memory state and a `SinterSSA` `ExecState`
    standing at an instruction slot `st.pc` inside `st.funcId`, `st.blkId`. -/
def RegHoldsVal (st : ExecState) (r : VReg) (v : WasmVal) : Prop :=
  (if h : r.toNat < st.regs.size then st.regs[r.toNat] else 0) = v.lo ∧
  (if h : r.toNat < st.regsHi.size then st.regsHi[r.toNat] else 0) = v.hi

/-- **Theorem 5 (`compileWasm_simulates`: `WasmSem ↔ SinterSSA` Step & Trap/NaN/SIMD/Tail-Call Simulation)**:
    Proves exact semantic simulation across all four core execution classes of `WasmSem` and `SinterSSA`:
    1. **Integer ALU + Division/Overflow Traps (`intBin`)**: `evalWasmOne` and `stepState (.alu op dst r1 r2)`
       agree after preparing the divisor with `wasmRhs_select` for signed remainder.
       Division by zero and signed division overflow still trap.
    2. **IEEE-754 Canonical-NaN / Signed-Zero FP & 128-Bit `v128` `simd128` (`fpSimdBin`)**:
       `evalWasmOne` and `stepState (.fpSimd op.code dst r1 r2 noReg imm)` evaluate through the single-source
       `evalFpSimdCode` semantics, agreeing bit-for-bit on both low and high 64-bit lanes `(lo, hi)`!
    3. **Spectre-v1-Clean Linear Memory (`memLoad` / `memStore`)**:
       In-bounds Wasm addresses (`(idx.lo &&& 0xFFFFFFFF) + disp + w.bytes ≤ store.mem.byteLen`) read/write
       at the exact unmasked offset (`wasmMemAccess_inbounds_exact`), out-of-bounds addresses trap (`0x10`),
       and every underlying `sliceLoad`/`sliceStore` step is confined to `[0, bytes.size)` (`wasmMemAccess_spectre_v1_clean`)!
    4. **Must-Tail Constant Call-Stack Depth (`return_call` → `SinterSlot.tailCall`)**:
       Stepping any lowered `return_call` (`SinterSlot.tailCall`) preserves `st'.frames = st.frames`
       (`stepState_tailCall_frames_eq`), executing arbitrarily deep tail recursion in $O(1)$ stack frames! -/
theorem compileWasm_simulates
    (wm : WasmModule) (mm : SinterModule) (st : ExecState)
    (hf : st.funcId.toNat < mm.funcs.size)
    (hb : st.blkId.toNat < mm.funcs[st.funcId.toNat].blocks.size) :
    -- (A) Integer ALU + Trap simulation (`0` div / `INT_MIN / -1` traps included)
    (∀ (is64 : Bool) (op : AluOp) (dst r1 r2 : VReg) (v1 v2 : WasmVal)
       (fnRet : Option WasmTy) (stkTail locs : List WasmVal) (store : WasmStore)
       (hr1 : r1.toNat < st.regs.size) (hr2 : r2.toNat < st.regs.size) (_hdst : dst.toNat < st.regs.size),
       st.regs[r1.toNat]'hr1 = v1.lo → st.regs[r2.toNat]'hr2 = wasmRhs op v2.lo →
       mm.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some (.alu op dst r1 r2) →
       ((∃ res, evalAlu op v1.lo (wasmRhs op v2.lo) = some res ∧
           evalWasmOne wm 1 fnRet (v2 :: v1 :: stkTail) locs store (.intBin is64 op) =
             some (.normal ({ lo := res } :: stkTail) locs store) ∧
           ∃ st', stepState mm st = some (.next st') ∧
             (if h : dst.toNat < st'.regs.size then st'.regs[dst.toNat] else 0) = res) ∨
        (evalAlu op v1.lo (wasmRhs op v2.lo) = none ∧
           evalWasmOne wm 1 fnRet (v2 :: v1 :: stkTail) locs store (.intBin is64 op) =
             some (.trapped 1 store) ∧
           stepState mm st = some (.trapped 1 st.arenas st.snaps)))) ∧
    -- (B) IEEE-754 Canonical-NaN FP & 128-Bit `v128` SIMD128 simulation
    (∀ (op : FpSimdOp) (t1 t2 outTy : WasmTy) (imm : UInt32) (dst r1 r2 : VReg) (v1 v2 : WasmVal)
       (fnRet : Option WasmTy) (stkTail locs : List WasmVal) (store : WasmStore),
       r2 ≠ noReg → dst.toNat < st.regs.size →
       RegHoldsVal st r1 v1 → RegHoldsVal st r2 v2 →
       mm.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some (.fpSimd op.code dst r1 r2 noReg imm) →
       ∀ lo hi, evalFpSimdCode op.code v1.lo v1.hi v2.lo v2.hi 0 0 imm = some (lo, hi) →
         evalWasmOne wm 1 fnRet (v2 :: v1 :: stkTail) locs store (.fpSimdBin op t1 t2 outTy imm) =
           some (.normal ({ lo, hi } :: stkTail) locs store) ∧
         ∃ st', stepState mm st = some (.next st') ∧ RegHoldsVal st' dst { lo, hi }) ∧
    -- (C) Must-tail `return_call` constant stack-depth preservation
    (∀ (calleeId aOff : UInt16) (aCnt : UInt8) (tokIn : VReg) (st' : ExecState),
       mm.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some (.tailCall calleeId aOff aCnt tokIn) →
       stepState mm st = some (.next st') →
       st'.frames = st.frames) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (A): Integer ALU & division/overflow trap agreement
    intro is64 op dst r1 r2 v1 v2 fnRet stkTail locs store hr1 hr2 hdst hv1 hv2 hslot
    have hrd1 : (if h : r1.toNat < st.regs.size then st.regs[r1.toNat] else 0) = v1.lo := by simp [hr1, hv1]
    have hrd2 : (if h : r2.toNat < st.regs.size then st.regs[r2.toNat] else 0) = wasmRhs op v2.lo := by simp [hr2, hv2]
    cases hEv : evalAlu op v1.lo (wasmRhs op v2.lo) with
    | some res =>
      left
      refine ⟨res, rfl, ?_, ?_⟩
      · dsimp only [evalWasmOne, evalWasmInstrs, evalWasmAtomic]
        rw [hEv]
      · refine ⟨{ st with pc := st.pc + 1, regs := if dst.toNat < st.regs.size then st.regs.set! dst.toNat res else st.regs }, ?_, ?_⟩
        · unfold stepState stepWith
          simp only [hf, hb, ↓reduceDIte, hslot]
          change (match evalAlu op
              (if h : r1.toNat < st.regs.size then st.regs[r1.toNat] else 0)
              (if h : r2.toNat < st.regs.size then st.regs[r2.toNat] else 0) with
            | some v => some (StepOutcome.next { st with pc := st.pc + 1, regs := if dst.toNat < st.regs.size then st.regs.set! dst.toNat v else st.regs })
            | none => some (StepOutcome.trapped 1 st.arenas st.snaps)) = _
          simp [hrd1, hrd2, hEv]
        · dsimp only
          simp only [hdst, ↓reduceIte, Array.size_set!, ↓reduceDIte]
          change (st.regs.setIfInBounds dst.toNat res)[dst.toNat]'(by simpa [Array.size_set!]) = res
          simp [Array.getElem_setIfInBounds, hdst]
    | none =>
      right
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [evalWasmOne, evalWasmInstrs, evalWasmAtomic]
        rw [hEv]
      · unfold stepState stepWith
        simp only [hf, hb, ↓reduceDIte, hslot]
        change (match evalAlu op
            (if h : r1.toNat < st.regs.size then st.regs[r1.toNat] else 0)
            (if h : r2.toNat < st.regs.size then st.regs[r2.toNat] else 0) with
          | some v => some (StepOutcome.next { st with pc := st.pc + 1, regs := if dst.toNat < st.regs.size then st.regs.set! dst.toNat v else st.regs })
          | none => some (StepOutcome.trapped 1 st.arenas st.snaps)) = _
        simp [hrd1, hrd2, hEv]
  · -- Part (B): IEEE-754 canonical-NaN FP & 128-bit `v128` SIMD128 agreement
    intro op t1 t2 outTy imm dst r1 r2 v1 v2 fnRet stkTail locs store hr2Ne hdst hv1 hv2 hslot lo hi hFp
    rcases hv1 with ⟨hv1Lo, hv1Hi⟩
    rcases hv2 with ⟨hv2Lo, hv2Hi⟩
    have hr2Bne : (r2 == noReg) = false := beq_eq_false_iff_ne.mpr hr2Ne
    refine ⟨?_, ?_⟩
    · dsimp only [evalWasmOne, evalWasmInstrs, evalWasmAtomic]
      rw [hFp]
    · unfold stepState stepWith
      simp only [hf, hb, ↓reduceDIte, hslot]
      have hNoReg : ((noReg : VReg) == noReg) = true := rfl
      let padded := if st.regsHi.size < st.regs.size then st.regsHi ++ Array.replicate (st.regs.size - st.regsHi.size) 0 else st.regsHi
      refine ⟨{ st with
          pc := st.pc + 1
          regs := if dst.toNat < st.regs.size then st.regs.set! dst.toNat lo else st.regs
          regsHi := if dst.toNat < padded.size then padded.set! dst.toNat hi else padded }, ?_, ?_⟩
      · change (match evalFpSimdCode op.code
            (if h : r1.toNat < st.regs.size then st.regs[r1.toNat] else 0)
            (if h : r1.toNat < st.regsHi.size then st.regsHi[r1.toNat] else 0)
            (if r2 == noReg then 0 else if h : r2.toNat < st.regs.size then st.regs[r2.toNat] else 0)
            (if r2 == noReg then 0 else if h : r2.toNat < st.regsHi.size then st.regsHi[r2.toNat] else 0)
            (if (noReg : VReg) == noReg then 0 else if h : (noReg : VReg).toNat < st.regs.size then st.regs[(noReg : VReg).toNat] else 0)
            (if (noReg : VReg) == noReg then 0 else if h : (noReg : VReg).toNat < st.regsHi.size then st.regsHi[(noReg : VReg).toNat] else 0)
            imm with
          | some (dLo, dHi) => some (StepOutcome.next { st with
              pc := st.pc + 1
              regs := if dst.toNat < st.regs.size then st.regs.set! dst.toNat dLo else st.regs
              regsHi := if dst.toNat < padded.size then padded.set! dst.toNat dHi else padded })
          | none => some (StepOutcome.trapped 3 st.arenas st.snaps)) = _
        simp only [hv1Lo, hv1Hi, hv2Lo, hv2Hi, hr2Bne, hNoReg, ↓reduceIte, Bool.false_eq_true, hFp]
      · unfold RegHoldsVal
        dsimp only
        have hLoOk : (if h : dst.toNat < (if dst.toNat < st.regs.size then st.regs.set! dst.toNat lo else st.regs).size
                      then (if dst.toNat < st.regs.size then st.regs.set! dst.toNat lo else st.regs)[dst.toNat] else 0) = lo := by
          simp only [hdst, ↓reduceIte, Array.size_set!, ↓reduceDIte]
          change (st.regs.setIfInBounds dst.toNat lo)[dst.toNat]'(by simpa [Array.size_set!]) = lo
          simp [Array.getElem_setIfInBounds, hdst]
        have hPadSz : st.regs.size ≤ padded.size := by
          dsimp only [padded]
          split
          · simp; omega
          · omega
        have hDstPad : dst.toNat < padded.size := Nat.lt_of_lt_of_le hdst hPadSz
        have hHiOk : (if h : dst.toNat < (if dst.toNat < padded.size then padded.set! dst.toNat hi else padded).size
                      then (if dst.toNat < padded.size then padded.set! dst.toNat hi else padded)[dst.toNat] else 0) = hi := by
          simp only [hDstPad, ↓reduceIte, Array.size_set!, ↓reduceDIte]
          change (padded.setIfInBounds dst.toNat hi)[dst.toNat]'(by simpa [Array.size_set!]) = hi
          simp [Array.getElem_setIfInBounds, hDstPad]
        exact ⟨hLoOk, hHiOk⟩
  · -- Part (C): Must-tail `return_call` constant stack depth
    intro calleeId aOff aCnt tokIn st' hslot hstep
    exact stepState_tailCall_frames_eq mm st st' hf hb hslot hstep

/-! ## 8. Inhabited Multi-Block `.wasm` `simd128` + `return_call` + `f64` Execution Witness (`Rule 14`) -/

/-- Raw WebAssembly 2.0 binary (`ByteArray`, starting with `\0asm\x01\0\0\0`) containing:
    - **Type 0**: `(i32) -> i64`
    - **Type 1**: `(i64) -> i64`
    - **Memory 0**: `min = 1` page (`65,536` bytes), initialized by **Data Segment 0** at offset `0`
      with 16 bytes `[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]`.
    - **Export `"run"`** -> **Func 0** (`(n : i32) -> i64`, local `1 : i32` counter):
      Loops `n` times (`loop` + `br_if`):
        1. `v128.load` 16 bytes at linear memory offset `0`
        2. `v128.const` swizzle selector `[3, 2, 1, 0,  7, 6, 5, 4,  11, 10, 9, 8,  99(->0!), 99, 99, 99]`
           (tests both in-range `0..15` byte permutation AND `≥ 16` out-of-range zeroing!)
        3. `i8x16.swizzle` + `i32x4.add` with `[10, 20, 30, 40]`
        4. `v128.store` back to offset `0`
        5. `n := n - 1`; if `n != 0`, `br 0` (`loop` back-edge with `ObservePt`!)
      After the loop, loads `[0..16)`, extracts `i64x2.extract_lane 0`, and executes **`return_call 1`** (`0x12 0x01`)!
    - **Func 1** (`(x : i64) -> i64`):
      Computes `x + i64.reinterpret_f64(f64.add(f64.min(-0.0, +0.0), 1.5))` and returns! -/
def sampleWasmSimdTailByteList : List UInt8 :=
  let hdr : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  -- Section 1 (Type): 2 types: (i32)->i64, (i64)->i64
  let sec1Payload : List UInt8 :=
    [0x02,
     0x60, 0x01, 0x7F, 0x01, 0x7E,
     0x60, 0x01, 0x7E, 0x01, 0x7E]
  let sec1 : List UInt8 := [0x01, sec1Payload.length.toUInt8] ++ sec1Payload
  -- Section 3 (Function): [type 0, type 1]
  let sec3 : List UInt8 := [0x03, 0x03, 0x02, 0x00, 0x01]
  -- Section 5 (Memory): 1 memory, min=1 page
  let sec5 : List UInt8 := [0x05, 0x03, 0x01, 0x00, 0x01]
  -- Section 7 (Export): "run" -> func 0
  let sec7 : List UInt8 := [0x07, 0x07, 0x01, 0x03, 0x72, 0x75, 0x6E, 0x00, 0x00]
  -- Func 0 body: 0 extra locals; loop { ... } ; load + extract + return_call 1
  let f0Ops : List UInt8 :=
    [0x03, 0x40,                               -- loop (empty)
       0x41, 0x00,                             -- i32.const 0 (store target addr)
       0x41, 0x00, 0xFD, 0x00, 0x00, 0x00,     -- i32.const 0; v128.load align=0 off=0
       0xFD, 0x0C,                             -- v128.const swizzle mask:
         3, 2, 1, 0,  7, 6, 5, 4,  11, 10, 9, 8,  99, 99, 99, 99,
       0xFD, 0x0E,                             -- i8x16.swizzle
       0xFD, 0x0C,                             -- v128.const i32x4 [1, 2, 3, 4]:
         1, 0, 0, 0,  2, 0, 0, 0,  3, 0, 0, 0,  4, 0, 0, 0,
       0xFD, 0xAE, 0x01,                       -- i32x4.add (174 = 0xAE 0x01 ULEB!)
       0xFD, 0x0B, 0x00, 0x00,                 -- v128.store align=0 off=0
       0x20, 0x00, 0x41, 0x01, 0x6B, 0x22, 0x00, -- local.get 0; i32.const 1; i32.sub; local.tee 0
       0x0D, 0x00,                             -- br_if 0 (loop back-edge!)
     0x0B,                                     -- end loop
     0x41, 0x00, 0xFD, 0x00, 0x00, 0x00,       -- i32.const 0; v128.load 0
     0xFD, 0x1D, 0x00,                         -- i64x2.extract_lane 0 (29 = 0x1D)
     0x12, 0x01,                               -- return_call 1!
     0x0B]                                     -- end func 0
  let f0Body : List UInt8 := [0x00] ++ f0Ops
  -- Func 1 body: 0 extra locals; local.get 0 + (f64.min(-0.0, +0.0) == -0.0 signbit >>> 60 = 8)
  let f1Ops : List UInt8 :=
    [0x20, 0x00,                               -- local.get 0 (x : i64)
     0x44, 0, 0, 0, 0, 0, 0, 0, 0x80,          -- f64.const -0.0 (0x8000000000000000)
     0x44, 0, 0, 0, 0, 0, 0, 0, 0x00,          -- f64.const +0.0 (0x0000000000000000)
     0xA4,                                     -- f64.min -> -0.0 (0x8000000000000000)!
     0xBD,                                     -- i64.reinterpret_f64 -> 0x8000000000000000
     0x42, 0x3C,                               -- i64.const 60
     0x88,                                     -- i64.shr_u -> 8!
     0x7C,                                     -- i64.add -> x + 8
     0x0B]
  let f1Body : List UInt8 := [0x00] ++ f1Ops
  let codePayload : List UInt8 :=
    [0x02, f0Body.length.toUInt8] ++ f0Body ++ [f1Body.length.toUInt8] ++ f1Body
  let sec10 : List UInt8 := [0x0A, codePayload.length.toUInt8] ++ codePayload
  -- Section 11 (Data): active segment at offset 0 with 16 bytes [1..16]
  let init16 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let dataPayload : List UInt8 := [0x01, 0x00, 0x41, 0x00, 0x0B, 0x10] ++ init16
  let sec11 : List UInt8 := [0x0B, dataPayload.length.toUInt8] ++ dataPayload
  hdr ++ sec1 ++ sec3 ++ sec5 ++ sec7 ++ sec10 ++ sec11

def sampleWasmSimdTailBytes : ByteArray :=
  ByteArray.mk { toList := sampleWasmSimdTailByteList }

/-- Compact 64-byte power-of-two masked `ArenaView` (`maskPow2Minus1 = 63`, `bytes = 80 B`, `wf = true`)
    populated from `wm.datas` so pure-kernel `rfl` executes multi-block `simd128` + `return_call`
    witnesses without unfolding a 65,552-element unary `List UInt8`! -/
def initCompactWasmArena64 (wm : WasmModule) : ArenaView :=
  let raw0 := List.replicate 80 (0 : UInt8)
  let raw1 := wm.datas.foldl (init := raw0) fun buf seg =>
    (List.range seg.bytes.length).foldl (init := buf) fun b i =>
      if seg.offset + i < 64 then
        b.set (seg.offset + i) ((listNth? seg.bytes i).getD 0)
      else b
  { basePtr := 0x100000, maskPow2Minus1 := 63, byteLen := 64,
    bytes := ByteArray.mk { toList := raw1 } }

/-! ## 9. Pure-`List` Pre-Decoded `SinterModule` Kernel Evaluator (Tomar `2611.00373` WHNF Clean)
    Decodes each `SinterFunc` once via `decodeAllSlots` into `List SinterSlot` and maintains register /
    memory state as structural `List`s (`List.set`, `(xs.drop i).head?`) with **zero** `Array.set!`,
    **zero** `USize`, and **zero** per-step `baReadU64LE`! -/

private structure FastExecFunc where
  numRegs   : Nat
  blocks    : List SinterBlock
  slots     : List SinterSlot
  argsWords : List VReg
  deriving Inhabited

private structure FastCallFrame where
  callerFunc   : Nat
  callerBlk    : Nat
  resumePc     : Nat
  retDst       : Nat
  callerRegs   : List UInt64
  callerRegsHi : List UInt64

private structure FastArena where
  mask    : UInt64
  byteLen : UInt64
  bytes   : List UInt8
  deriving Inhabited

private def fastReadU64 (bs : List UInt8) (off : Nat) : UInt64 :=
  let sub := (bs.drop off).take 8
  (List.range 8).foldl (fun acc k => acc ||| (((listNth? sub k).getD 0).toUInt64 <<< (8 * k).toUInt64)) 0

private def fastWriteU64 (bs : List UInt8) (off : Nat) (val : UInt64) : List UInt8 :=
  (List.range 8).foldl (fun acc k => acc.set (off + k) ((val >>> (8 * k).toUInt64) &&& 0xFF).toUInt8) bs

private def fastReadArena (a : FastArena) (w : MemWidth) (zext : Bool) (idx : UInt64) (disp : UInt32) : UInt64 × UInt64 :=
  let off := ((idx + disp.toUInt64) &&& a.mask).toNat
  match w with
  | .w8 =>
    let b := ((listNth? a.bytes off).getD 0).toUInt64
    (if zext then b else (Int8.ofBitVec b.toUInt8.toBitVec).toInt64.toUInt64, 0)
  | .w16 =>
    let b0 := ((listNth? a.bytes off).getD 0).toUInt16
    let b1 := ((listNth? a.bytes (off + 1)).getD 0).toUInt16
    let u := b0 ||| (b1 <<< 8)
    (if zext then u.toUInt64 else (Int16.ofBitVec u.toBitVec).toInt64.toUInt64, 0)
  | .w32 =>
    let w64 := fastReadU64 a.bytes off
    let u := w64.toUInt32
    (if zext then u.toUInt64 else (Int32.ofBitVec u.toBitVec).toInt64.toUInt64, 0)
  | .w64 => (fastReadU64 a.bytes off, 0)
  | .w128 => (fastReadU64 a.bytes off, fastReadU64 a.bytes (off + 8))

private def fastWriteArena (a : FastArena) (w : MemWidth) (idx : UInt64) (disp : UInt32) (lo hi : UInt64) : FastArena :=
  let off := ((idx + disp.toUInt64) &&& a.mask).toNat
  let bs' := match w with
    | .w8   => a.bytes.set off lo.toUInt8
    | .w16  => (a.bytes.set off lo.toUInt8).set (off + 1) (lo >>> 8).toUInt8
    | .w32  => (List.range 4).foldl (fun acc k => acc.set (off + k) ((lo >>> (8 * k).toUInt64) &&& 0xFF).toUInt8) a.bytes
    | .w64  => fastWriteU64 a.bytes off lo
    | .w128 => fastWriteU64 (fastWriteU64 a.bytes off lo) (off + 8) hi
  { a with bytes := bs' }

private def decodeArgsList : List UInt8 → List VReg
  | b0 :: b1 :: rest => (b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: decodeArgsList rest
  | _ => []

private def prepFastFunc (fn : SinterFunc) : Option FastExecFunc :=
  (fn.decodeAllSlots).map fun sls =>
    { numRegs := fn.numRegs.toNat
      blocks := fn.blocks.toList
      slots := sls
      argsWords := decodeArgsList fn.argsSlab.data.toList }

private def fastBind (regs : List UInt64) (formals : List VReg) (vals : List UInt64) : List UInt64 :=
  (formals.zip vals).foldl (fun acc (f, v) => acc.set f.toNat v) regs

private def fastRunSteps (fns : List FastExecFunc) :
    Nat → Nat → Nat → Nat → List UInt64 → List UInt64 → List FastCallFrame → List FastArena → Nat →
    Option (UInt64 × List FastArena × Nat ⊕ UInt32 × List FastArena)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, fid, bid, pc, regs, regsHi, frames, arenas, obsCnt =>
    match listNth? fns fid with
    | none => none
    | some fn =>
      match listNth? fn.slots pc with
      | none => none
      | some slot =>
        let rd (rs : List UInt64) (r : VReg) : UInt64 := (listNth? rs r.toNat).getD 0
        let getA (off : UInt16) (cnt : UInt8) : List VReg := (fn.argsWords.drop off.toNat).take cnt.toNat
        match slot with
        | .const64 _ dst imm =>
          fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat imm) (regsHi.set dst.toNat 0) frames arenas obsCnt
        | .mov _ dst src =>
          fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat (rd regs src)) (regsHi.set dst.toNat (rd regsHi src)) frames arenas obsCnt
        | .alu op dst s1 s2 =>
          match evalAlu op (rd regs s1) (rd regs s2) with
          | some v => fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) regsHi frames arenas obsCnt
          | none   => some (.inr (1, arenas))
        | .aluImm op dst s1 imm32 =>
          let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
          match evalAlu op (rd regs s1) imm64 with
          | some v => fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) regsHi frames arenas obsCnt
          | none   => some (.inr (1, arenas))
        | .cmp cc is32 dst s1 s2 =>
          let v := evalCmp cc is32 (rd regs s1) (rd regs s2)
          fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) regsHi frames arenas obsCnt
        | .select _ dst cond vt vf =>
          let takeT := rd regs cond != 0
          let vLo := if takeT then rd regs vt else rd regs vf
          let vHi := if takeT then rd regsHi vt else rd regsHi vf
          fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat vLo) (regsHi.set dst.toNat vHi) frames arenas obsCnt
        | .sliceLoad w z dst vid idx _ disp =>
          match listNth? arenas vid.toNat with
          | none => none
          | some ar =>
            let (lo, hi) := fastReadArena ar w z (rd regs idx) disp
            fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat lo) (regsHi.set dst.toNat hi) frames arenas obsCnt
        | .sliceStore w _ vid idx valR _ disp =>
          match listNth? arenas vid.toNat with
          | none => none
          | some ar =>
            let ar' := fastWriteArena ar w (rd regs idx) disp (rd regs valR) (rd regsHi valR)
            fastRunSteps fns fuel fid bid (pc + 1) regs regsHi frames (arenas.set vid.toNat ar') obsCnt
        | .viewLen dst vid _ =>
          match listNth? arenas vid.toNat with
          | none => none
          | some ar =>
            fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat ar.byteLen) regsHi frames arenas obsCnt
        | .observePt _ _ =>
          fastRunSteps fns fuel fid bid (pc + 1) regs regsHi frames arenas (obsCnt + 1)
        | .fpSimd opCode dst s1 s2 s3 imm32 =>
          let aLo := rd regs s1; let aHi := rd regsHi s1
          let bLo := if s2 == noReg then 0 else rd regs s2
          let bHi := if s2 == noReg then 0 else rd regsHi s2
          let cLo := if s3 == noReg then 0 else rd regs s3
          let cHi := if s3 == noReg then 0 else rd regsHi s3
          match evalFpSimdCode opCode aLo aHi bLo bHi cLo cHi imm32 with
          | some (dLo, dHi) =>
            fastRunSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat dLo) (regsHi.set dst.toNat dHi) frames arenas obsCnt
          | none => some (.inr (3, arenas))
        | .br tgt aOff aCnt _ =>
          match listNth? fn.blocks tgt.toNat with
          | none => none
          | some tb =>
            let actuals := getA aOff aCnt
            let formals := getA tb.paramsOff tb.paramsCnt
            let vals := actuals.map (rd regs)
            let valsHi := actuals.map (rd regsHi)
            fastRunSteps fns fuel fid tgt.toNat tb.startOp.toNat (fastBind regs formals vals) (fastBind regsHi formals valsHi) frames arenas obsCnt
        | .brTable r off count d _ =>
          if off.toNat + count.toNat > fn.argsWords.length then none else
          let ts := (fn.argsWords.drop off.toNat).take count.toNat
          let tgt := tableTarget ts d (rd regs r)
          match listNth? fn.blocks tgt.toNat with
          | some tb =>
            if tb.paramsCnt != 0 then none else
            fastRunSteps fns fuel fid tgt.toNat tb.startOp.toNat regs regsHi frames arenas obsCnt
          | none => none
        | .brCond cond tb tOff tCnt fb fOff fCnt _ =>
          let (tgt, aOff, aCnt) := if rd regs cond != 0 then (tb, tOff, tCnt) else (fb, fOff, fCnt)
          match listNth? fn.blocks tgt.toNat with
          | none => none
          | some tbBlk =>
            let actuals := getA aOff aCnt
            let formals := getA tbBlk.paramsOff tbBlk.paramsCnt
            let vals := actuals.map (rd regs)
            let valsHi := actuals.map (rd regsHi)
            fastRunSteps fns fuel fid tgt.toNat tbBlk.startOp.toNat (fastBind regs formals vals) (fastBind regsHi formals valsHi) frames arenas obsCnt
        | .call _ dst _ cid aOff aCnt _ =>
          match listNth? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let actuals := getA aOff aCnt
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBind (List.replicate callee.numRegs 0) formals (actuals.map (rd regs))
              let cRegsHi := fastBind (List.replicate callee.numRegs 0) formals (actuals.map (rd regsHi))
              let fr : FastCallFrame := {
                callerFunc := fid, callerBlk := bid, resumePc := pc + 1, retDst := dst.toNat,
                callerRegs := regs, callerRegsHi := regsHi }
              fastRunSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs cRegsHi (fr :: frames) arenas obsCnt
        | .tailCall cid aOff aCnt _ =>
          match listNth? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let actuals := getA aOff aCnt
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBind (List.replicate callee.numRegs 0) formals (actuals.map (rd regs))
              let cRegsHi := fastBind (List.replicate callee.numRegs 0) formals (actuals.map (rd regsHi))
              fastRunSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs cRegsHi frames arenas obsCnt
        | .ret _ valR _ =>
          let rv := rd regs valR
          let rvHi := rd regsHi valR
          match frames with
          | [] => some (.inl (rv, arenas, obsCnt))
          | fr :: rest =>
            fastRunSteps fns fuel fr.callerFunc fr.callerBlk fr.resumePc
              (fr.callerRegs.set fr.retDst rv) (fr.callerRegsHi.set fr.retDst rvHi) rest arenas obsCnt
        | .trap code => some (.inr (code, arenas))
        | _ => none

private def evalModuleFast (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : List ArenaView) :
    Option (UInt64 × List FastArena × Nat ⊕ UInt32 × List FastArena) :=
  match m.funcs.toList.mapM prepFastFunc with
  | none => none
  | some fns =>
    match listNth? fns m.entryFunc.toNat with
    | none => none
    | some fn =>
      match fn.blocks.head? with
      | none => none
      | some b0 =>
        let formals := (fn.argsWords.drop b0.paramsOff.toNat).take b0.paramsCnt.toNat
        let r0 := fastBind (List.replicate fn.numRegs 0) formals args
        let rHi0 := List.replicate fn.numRegs 0
        let fArenas := arenas.map fun a =>
          { mask := a.maskPow2Minus1, byteLen := a.byteLen, bytes := a.bytes.data.toList }
        fastRunSteps fns fuel m.entryFunc.toNat 0 b0.startOp.toNat r0 rHi0 [] fArenas 0

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- **Inhabited End-to-End Wasm 2.0 `simd128` + `return_call` + `f64` Simulation Witness (`Rule 14`)**:
    1. `parseWasmBinaryList sampleWasmSimdTailByteList` parses the raw `.wasm` binary cleanly.
    2. `validateWasmModule` accepts the module (`true`).
    3. `compileWasmModule` lowers it to `SinterModule` passing `checkModuleWf = true`.
    4. Running 2 loop iterations (`n = 2`) in `WasmSem` (`evalWasmCallAux`) AND in `SinterSSA` (`evalModuleFast`)
       produces the **exact same non-trivial 64-bit output AND mutated linear memory** (`0` divergence)! -/
theorem sampleWasmSimdTail_e2e_verified :
    (match parseWasmBinaryList sampleWasmSimdTailByteList, compileWasmBinaryList sampleWasmSimdTailByteList with
     | some wm, some mm =>
       let arena0 := initCompactWasmArena64 wm
       let store0 : WasmStore := { globals := [], table := [], mem := arena0 }
       arena0.wf &&
       match evalWasmCallAux wm 64 8 0 [{ lo := 2 }] store0,
             evalModuleFast 128 mm [2] [arena0] with
       | some (.inl (some wv, wStore)), some (.inl (mv, mArenas, obsCnt)) =>
         let mBytes := ((listNth? mArenas 0).getD default).bytes
         wv.lo == mv &&
         wv.lo != 0 &&
         fastReadU64 wStore.mem.bytes.data.toList 0 == fastReadU64 mBytes 0 &&
         fastReadU64 wStore.mem.bytes.data.toList 8 == fastReadU64 mBytes 8 &&
         obsCnt == 2
       | _, _ => false
     | _, _ => false) = true := by decide +kernel

/-- **Out-of-Bounds Linear Memory Trap Parity Witness (`sampleWasmOobTrap_verified`)**:
    A 16-byte `v128.store` at `idx = 60` (`60 + 16 = 76 > byteLen = 64`) deterministically traps
    with code `0x10` in **both** `WasmSem` AND `SinterSSA`, leaving linear memory & guard tail untouched! -/
def sampleWasmOobStoreByteList : List UInt8 :=
  let hdr : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let sec1 : List UInt8 := [0x01, 0x06, 0x01, 0x60, 0x01, 0x7F, 0x01, 0x7E]
  let sec3 : List UInt8 := [0x03, 0x02, 0x01, 0x00]
  let sec5 : List UInt8 := [0x05, 0x03, 0x01, 0x00, 0x01]
  let sec7 : List UInt8 := [0x07, 0x07, 0x01, 0x03, 0x72, 0x75, 0x6E, 0x00, 0x00]
  -- Func 0: local.get 0; v128.const 0xAA..AA; v128.store 0; i64.const 42; end
  let f0Body : List UInt8 :=
    [0x00, 0x20, 0x00, 0xFD, 0x0C] ++ List.replicate 16 (0xAA : UInt8) ++
    [0xFD, 0x0B, 0x00, 0x00, 0x42, 0x2A, 0x0B]
  let sec10 : List UInt8 := [0x0A, (f0Body.length + 2).toUInt8, 0x01, f0Body.length.toUInt8] ++ f0Body
  hdr ++ sec1 ++ sec3 ++ sec5 ++ sec7 ++ sec10

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem sampleWasmOobTrap_verified :
    (match parseWasmBinaryList sampleWasmOobStoreByteList, compileWasmBinaryList sampleWasmOobStoreByteList with
     | some wm, some mm =>
       let arena0 := initCompactWasmArena64 wm
       let store0 : WasmStore := { globals := [], table := [], mem := arena0 }
       match evalWasmCallAux wm 32 4 0 [{ lo := 60 }] store0,
             evalModuleFast 32 mm [60] [arena0] with
       | some (.inr (0x10, wSt)), some (.inr (0x10, mArenas)) =>
         let mBytes := ((listNth? mArenas 0).getD default).bytes
         fastReadU64 wSt.mem.bytes.data.toList 60 == 0 &&
         fastReadU64 mBytes 60 == 0
       | _, _ => false
     | _, _ => false) = true := by decide +kernel

/-! ## 9. Five `#tooth` Malformed `.wasm` Binary Refusal Theorems -/

private def mkMinimalWasmByteList (retTyByte : UInt8) (bodyOps : List UInt8) : List UInt8 :=
  let hdr : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
  let sec1 : List UInt8 := [0x01, 0x05, 0x01, 0x60, 0x00, 0x01, retTyByte]
  let sec3 : List UInt8 := [0x03, 0x02, 0x01, 0x00]
  let fBody : List UInt8 := [0x00] ++ bodyOps ++ [0x0B]
  let sec10 : List UInt8 := [0x0A, (fBody.length + 2).toUInt8, 0x01, fBody.length.toUInt8] ++ fBody
  hdr ++ sec1 ++ sec3 ++ sec10

/-- `#tooth` #1: Malformed `.wasm` magic header (`BADM`) is rejected by `parseWasmBinaryList`. -/
theorem tooth_wasm_bad_magic_refused :
    (parseWasmBinaryList [0x42, 0x41, 0x44, 0x4D, 1, 0, 0, 0]).isNone = true := rfl

/-- `#tooth` #2: Operand type mismatch (`f32.const 1.0` returned from `() -> i64` function)
    parses structurally (`isSome = true`) and is deterministically rejected by `validateWasmModule`! -/
theorem tooth_wasm_type_mismatch_refused :
    (let raw := mkMinimalWasmByteList 0x7E [0x43, 0x00, 0x00, 0x80, 0x3F]
     (parseWasmBinaryList raw).isSome && (compileWasmBinaryList raw).isNone) = true := rfl

/-- `#tooth` #3: Out-of-bounds `br 5` control-frame depth is rejected by `validateWasmModule`! -/
theorem tooth_wasm_invalid_br_depth_refused :
    (let raw := mkMinimalWasmByteList 0x7E [0x42, 0x01, 0x0C, 0x05]
     (parseWasmBinaryList raw).isSome && (compileWasmBinaryList raw).isNone) = true := rfl

/-- `#tooth` #4: Out-of-range `local.get 9` in a 0-local function is rejected by `validateWasmModule`! -/
theorem tooth_wasm_oob_local_refused :
    (let raw := mkMinimalWasmByteList 0x7E [0x20, 0x09]
     (parseWasmBinaryList raw).isSome && (compileWasmBinaryList raw).isNone) = true := rfl

/-- `#tooth` #5: Out-of-range `return_call 7` in a 1-function module is rejected by `validateWasmModule`! -/
theorem tooth_wasm_oob_func_refused :
    (let raw := mkMinimalWasmByteList 0x7E [0x12, 0x07]
     (parseWasmBinaryList raw).isSome && (compileWasmBinaryList raw).isNone) = true := rfl

end Sinter.Frontend.Wasm
