/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Wasm

/-! WebAssembly binary output for the import-free, single-result frontend.
Lengths and indices are unsigned, constants and active offsets are signed.
Code, local runs and each section are framed separately. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Sinter.Object.WasmBinary
open Sinter.Frontend.Wasm Sinter.Ir Sinter.Isa.FloatSimd

abbrev Bytes := List UInt8

def unsigned : Nat → Nat → Bytes
  | 0, _ => []
  | k+1, n =>
    if n < 128 then [n.toUInt8]
    else (128 + n % 128).toUInt8 :: unsigned k (n / 128)

def signed : Nat → Int → Bytes
  | 0, _ => []
  | k+1, i =>
    if -64 ≤ i ∧ i < 64 then [(i % 128).toNat.toUInt8]
    else (128 + (i % 128).toNat).toUInt8 :: signed k (i / 128)

def u32 (n : Nat) := unsigned 5 n
def s32 (v : UInt32) := signed 5 v.toInt32.toInt
def s64 (v : UInt64) := signed 10 v.toInt64.toInt

theorem unsigned_spec (k n : Nat) (rest : Bytes) (h : n < 128^k) (hk : 0 < k) :
    parseUlebAux k (unsigned k n ++ rest) = some (n, rest) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [unsigned]
    split
    · simp [parseUlebAux, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show n < 256 by omega), *]
    · have hk' : 0 < k := by
        cases k with
        | zero => simp at h; omega
        | succ => omega
      have hi := ih (n/128) (by omega) hk'
      have hb : (128 + n % 128).toUInt8.toNat = 128 + n % 128 := by
        simp [Nat.mod_eq_of_lt (by omega : 128 + n % 128 < 256)]
      simp only [List.cons_append, parseUlebAux, hb, show ¬128 + n % 128 < 128 by omega,
        ↓reduceIte, hi, Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩

theorem signed_spec (k : Nat) (i : Int) (rest : Bytes)
    (lo : -(128^k) ≤ 2*i) (hi : 2*i < 128^k) (hk : 0 < k) :
    parseSlebAux k (signed k i ++ rest) = some (i, rest) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [Int.pow_succ] at lo hi
    have hm : 0 ≤ i % 128 ∧ i % 128 < 128 := by omega
    rw [signed]
    split
    · have hb : (i % 128).toNat.toUInt8.toNat = (i % 128).toNat := by
        simp [Nat.mod_eq_of_lt (by omega : (i % 128).toNat < 256)]
      simp only [List.cons_append, List.nil_append, parseSlebAux, hb,
        show (i % 128).toNat < 128 by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨by split <;> omega, trivial⟩
    · have hk' : 0 < k := by
        cases k with
        | zero => simp at lo hi; omega
        | succ => omega
      have heven : ∃ x : Int, 128^k = 2*x := by
        cases k with
        | zero => omega
        | succ k => exact ⟨128^k * 64, by rw [Int.pow_succ]; omega⟩
      obtain ⟨x,hx⟩ := heven
      have hr := ih (i/128) (by omega) (by omega) hk'
      have hb : (128 + (i % 128).toNat).toUInt8.toNat = 128 + (i % 128).toNat := by
        simp [Nat.mod_eq_of_lt (by omega : 128 + (i % 128).toNat < 256)]
      simp only [List.cons_append, parseSlebAux, hb,
        show ¬128 + (i % 128).toNat < 128 by omega, ↓reduceIte, hr, Option.map_some,
        Option.some.injEq, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩

theorem parse_u32 (n : Nat) (rest : Bytes) (h : n < 4294967296) :
    parseUleb32 (u32 n ++ rest) = some (n, rest) := by
  simp [parseUleb32, u32, unsigned_spec 5 n rest (by omega) (by decide), guard, h]

theorem parse_s32 (v : UInt32) (rest : Bytes) :
    parseSleb32 (s32 v ++ rest) = some (v, rest) := by
  have h : -2147483648 ≤ v.toInt32.toInt ∧ v.toInt32.toInt < 2147483648 := by
    change -2147483648 ≤ v.toBitVec.toInt ∧ v.toBitVec.toInt < 2147483648
    unfold BitVec.toInt
    split <;> omega
  simp [parseSleb32, s32, signed_spec 5 v.toInt32.toInt rest (by omega) (by omega) (by decide),
    guard, h, h.1, h.2]

theorem parse_s64 (v : UInt64) (rest : Bytes) :
    parseSleb64 (s64 v ++ rest) = some (v, rest) := by
  have h : -9223372036854775808 ≤ v.toInt64.toInt ∧ v.toInt64.toInt < 9223372036854775808 := by
    change -9223372036854775808 ≤ v.toBitVec.toInt ∧ v.toBitVec.toInt < 9223372036854775808
    unfold BitVec.toInt
    split <;> omega
  simp [parseSleb64, s64, signed_spec 10 v.toInt64.toInt rest (by omega) (by omega) (by decide),
    guard, h, h.1, h.2]

theorem tooth_leb_overflow :
    parseUleb32 [128,128,128,128,16] = none ∧
    parseSleb32 [128,128,128,128,8] = none ∧
    parseSleb64 [128,128,128,128,128,128,128,128,128,1] = none ∧
    parseUleb32 [128,128,128,128,128,0] = none := by decide +kernel

theorem tooth_short_section :
    parseWasmBinaryList [0,97,115,109,1,0,0,0,1,4,1,96,0] = none := rfl

def le32 (v : UInt32) : Bytes :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

def le64 (v : UInt64) : Bytes := le32 v.toUInt32 ++ le32 (v >>> 32).toUInt32

def vec {α : Type} (f : α → Bytes) (xs : List α) : Bytes := u32 xs.length ++ xs.flatMap f

def frame (xs : Bytes) := u32 xs.length ++ xs

def val : WasmTy → UInt8
  | .i32 => 0x7f | .i64 => 0x7e | .f32 => 0x7d | .f64 => 0x7c | .v128 => 0x7b

def blockType (t : Option WasmTy) := (t.map val).getD 0x40

def signature (s : WasmFuncType) : Bytes :=
  0x60 :: (vec (fun t => [val t]) s.params ++ vec (fun t => [val t]) s.ret.toList)

def limits (l : WasmLimits) : Bytes :=
  match l.max with
  | none => 0 :: u32 l.min
  | some n => (if l.shared then 3 else 1) :: (u32 l.min ++ u32 n)

def global (g : WasmGlobal) : Bytes :=
  let v := g.init
  let expr : Bytes := match g.ty with
    | .i32 => 0x41 :: s32 v.lo.toUInt32
    | .i64 => 0x42 :: s64 v.lo
    | .f32 => 0x43 :: le32 v.lo.toUInt32
    | .f64 => 0x44 :: le64 v.lo
    | .v128 => 0xfd :: 12 :: (le64 v.lo ++ le64 v.hi)
  val g.ty :: (if g.mutable then 1 else 0) :: (expr ++ [11])

def external (e : WasmExport) : Bytes :=
  frame e.name.toUTF8.data.toList ++ (e.kind :: u32 e.idx)

def active (offset : Nat) : Bytes := 0 :: 0x41 :: (s32 offset.toUInt32 ++ [11])

def elemSeg (e : WasmElemSeg) := active e.offset ++ vec u32 e.funcIndices
def dataSeg (d : WasmDataSeg) := active d.offset ++ frame d.bytes

def cmpCode : CmpCond → UInt8
  | .eq => 0 | .ne => 1 | .slt => 2 | .ult => 3 | .sgt => 4
  | .ugt => 5 | .sle => 6 | .ule => 7 | .sge => 8 | .uge => 9

/-- Only ALU operators with a direct opcode occur in the binary grammar. -/
def aluCode : AluOp → UInt8
  | .clz32 => 0x67
  | .ctz32 => 0x68
  | .popcnt32 => 0x69
  | .add32 => 0x6A
  | .sub32 => 0x6B
  | .mul32 => 0x6C
  | .sdiv32 => 0x6D
  | .udiv32 => 0x6E
  | .srem32 => 0x6F
  | .urem32 => 0x70
  | .and32 => 0x71
  | .or32 => 0x72
  | .xor32 => 0x73
  | .shl32 => 0x74
  | .ashr32 => 0x75
  | .lshr32 => 0x76
  | .clz64 => 0x79
  | .ctz64 => 0x7A
  | .blsr64 => 0xff  -- Composite operation expanded before encoding.
  | .popcnt64 => 0x7B
  | .add64 => 0x7C
  | .sub64 => 0x7D
  | .mul64 => 0x7E
  | .sdiv64 => 0x7F
  | .udiv64 => 0x80
  | .srem64 => 0x81
  | .urem64 => 0x82
  | .and64 => 0x83
  | .or64 => 0x84
  | .xor64 => 0x85
  | .shl64 => 0x86
  | .ashr64 => 0x87
  | .lshr64 => 0x88
  | _ => 0xff

/-- Canonical operand widths and wire opcode for a scalar or SIMD operation.
    Pair construction is expanded to two ordinary SIMD instructions by the backend. -/
def fpEncoding (imm : UInt32) : FpSimdOp → Option (WasmInstr × Bytes)
  | .i8x16Swizzle => some (.fpSimdBin .i8x16Swizzle .v128 .v128 .v128 0, (0xfd :: u32 14))
  | .i8x16Splat => some (.fpSimdUn .i8x16Splat .i32 .v128 0, (0xfd :: u32 15))
  | .i16x8Splat => some (.fpSimdUn .i16x8Splat .i32 .v128 0, (0xfd :: u32 16))
  | .i32x4Splat => some (.fpSimdUn .i32x4Splat .i32 .v128 0, (0xfd :: u32 17))
  | .i64x2Splat => some (.fpSimdUn .i64x2Splat .i64 .v128 0, (0xfd :: u32 18))
  | .f32x4Splat => some (.fpSimdUn .f32x4Splat .f32 .v128 0, (0xfd :: u32 19))
  | .f64x2Splat => some (.fpSimdUn .f64x2Splat .f64 .v128 0, (0xfd :: u32 20))
  | .v128Extract8U => some (.fpSimdUn .v128Extract8U .v128 .i32 imm, (0xfd :: u32 22) ++ [imm.toUInt8])
  | .v128Extract32 => some (.fpSimdUn .v128Extract32 .v128 .i32 imm, (0xfd :: u32 27) ++ [imm.toUInt8])
  | .v128Replace32 => some (.fpSimdBin .v128Replace32 .v128 .i32 .v128 imm, (0xfd :: u32 28) ++ [imm.toUInt8])
  | .v128Extract64 => some (.fpSimdUn .v128Extract64 .v128 .i64 imm, (0xfd :: u32 29) ++ [imm.toUInt8])
  | .v128Replace64 => some (.fpSimdBin .v128Replace64 .v128 .i64 .v128 imm, (0xfd :: u32 30) ++ [imm.toUInt8])
  | .f32x4ExtractLane => some (.fpSimdUn .f32x4ExtractLane .v128 .f32 imm, (0xfd :: u32 31) ++ [imm.toUInt8])
  | .f32x4ReplaceLane => some (.fpSimdBin .f32x4ReplaceLane .v128 .f32 .v128 imm, (0xfd :: u32 32) ++ [imm.toUInt8])
  | .f64x2ExtractLane => some (.fpSimdUn .f64x2ExtractLane .v128 .f64 imm, (0xfd :: u32 33) ++ [imm.toUInt8])
  | .f64x2ReplaceLane => some (.fpSimdBin .f64x2ReplaceLane .v128 .f64 .v128 imm, (0xfd :: u32 34) ++ [imm.toUInt8])
  | .i8x16Eq => some (.fpSimdBin .i8x16Eq .v128 .v128 .v128 0, (0xfd :: u32 35))
  | .i32x4Eq => some (.fpSimdBin .i32x4Eq .v128 .v128 .v128 0, (0xfd :: u32 55))
  | .v128Not => some (.fpSimdUn .v128Not .v128 .v128 0, (0xfd :: u32 77))
  | .v128And => some (.fpSimdBin .v128And .v128 .v128 .v128 0, (0xfd :: u32 78))
  | .v128AndNot => some (.fpSimdBin .v128AndNot .v128 .v128 .v128 0, (0xfd :: u32 79))
  | .v128Or => some (.fpSimdBin .v128Or .v128 .v128 .v128 0, (0xfd :: u32 80))
  | .v128Xor => some (.fpSimdBin .v128Xor .v128 .v128 .v128 0, (0xfd :: u32 81))
  | .v128Bitselect => some (.fpSimdTern .v128Bitselect .v128 .v128 .v128 .v128, (0xfd :: u32 82))
  | .v128AnyTrue => some (.fpSimdUn .v128AnyTrue .v128 .i32 0, (0xfd :: u32 83))
  | .i8x16Bitmask => some (.fpSimdUn .i8x16Bitmask .v128 .i32 0, (0xfd :: u32 100))
  | .i8x16Add => some (.fpSimdBin .i8x16Add .v128 .v128 .v128 0, (0xfd :: u32 110))
  | .i8x16Sub => some (.fpSimdBin .i8x16Sub .v128 .v128 .v128 0, (0xfd :: u32 113))
  | .i16x8Add => some (.fpSimdBin .i16x8Add .v128 .v128 .v128 0, (0xfd :: u32 142))
  | .i16x8Sub => some (.fpSimdBin .i16x8Sub .v128 .v128 .v128 0, (0xfd :: u32 145))
  | .i16x8Mul => some (.fpSimdBin .i16x8Mul .v128 .v128 .v128 0, (0xfd :: u32 149))
  | .i32x4Shl => some (.fpSimdBin .i32x4Shl .v128 .i32 .v128 0, (0xfd :: u32 171))
  | .i32x4ShrS => some (.fpSimdBin .i32x4ShrS .v128 .i32 .v128 0, (0xfd :: u32 172))
  | .i32x4ShrU => some (.fpSimdBin .i32x4ShrU .v128 .i32 .v128 0, (0xfd :: u32 173))
  | .i32x4Add => some (.fpSimdBin .i32x4Add .v128 .v128 .v128 0, (0xfd :: u32 174))
  | .i32x4Sub => some (.fpSimdBin .i32x4Sub .v128 .v128 .v128 0, (0xfd :: u32 177))
  | .i32x4Mul => some (.fpSimdBin .i32x4Mul .v128 .v128 .v128 0, (0xfd :: u32 181))
  | .i64x2Shl => some (.fpSimdBin .i64x2Shl .v128 .i32 .v128 0, (0xfd :: u32 203))
  | .i64x2ShrU => some (.fpSimdBin .i64x2ShrU .v128 .i32 .v128 0, (0xfd :: u32 205))
  | .i64x2Add => some (.fpSimdBin .i64x2Add .v128 .v128 .v128 0, (0xfd :: u32 206))
  | .i64x2Sub => some (.fpSimdBin .i64x2Sub .v128 .v128 .v128 0, (0xfd :: u32 209))
  | .i64x2Mul => some (.fpSimdBin .i64x2Mul .v128 .v128 .v128 0, (0xfd :: u32 213))
  | .f32x4Add => some (.fpSimdBin .f32x4Add .v128 .v128 .v128 0, (0xfd :: u32 228))
  | .f32x4Sub => some (.fpSimdBin .f32x4Sub .v128 .v128 .v128 0, (0xfd :: u32 229))
  | .f32x4Mul => some (.fpSimdBin .f32x4Mul .v128 .v128 .v128 0, (0xfd :: u32 230))
  | .f32x4Div => some (.fpSimdBin .f32x4Div .v128 .v128 .v128 0, (0xfd :: u32 231))
  | .f32x4Min => some (.fpSimdBin .f32x4Min .v128 .v128 .v128 0, (0xfd :: u32 232))
  | .f32x4Max => some (.fpSimdBin .f32x4Max .v128 .v128 .v128 0, (0xfd :: u32 233))
  | .f64x2Add => some (.fpSimdBin .f64x2Add .v128 .v128 .v128 0, (0xfd :: u32 240))
  | .f64x2Sub => some (.fpSimdBin .f64x2Sub .v128 .v128 .v128 0, (0xfd :: u32 241))
  | .f64x2Mul => some (.fpSimdBin .f64x2Mul .v128 .v128 .v128 0, (0xfd :: u32 242))
  | .f64x2Div => some (.fpSimdBin .f64x2Div .v128 .v128 .v128 0, (0xfd :: u32 243))
  | .f64x2Min => some (.fpSimdBin .f64x2Min .v128 .v128 .v128 0, (0xfd :: u32 244))
  | .f64x2Max => some (.fpSimdBin .f64x2Max .v128 .v128 .v128 0, (0xfd :: u32 245))
  | .f32Eq => some (.fpSimdBin .f32Eq .f32 .f32 .i32 0, [0x5B])
  | .f32Ne => some (.fpSimdBin .f32Ne .f32 .f32 .i32 0, [0x5C])
  | .f32Lt => some (.fpSimdBin .f32Lt .f32 .f32 .i32 0, [0x5D])
  | .f32Gt => some (.fpSimdBin .f32Gt .f32 .f32 .i32 0, [0x5E])
  | .f32Le => some (.fpSimdBin .f32Le .f32 .f32 .i32 0, [0x5F])
  | .f32Ge => some (.fpSimdBin .f32Ge .f32 .f32 .i32 0, [0x60])
  | .f64Eq => some (.fpSimdBin .f64Eq .f64 .f64 .i32 0, [0x61])
  | .f64Ne => some (.fpSimdBin .f64Ne .f64 .f64 .i32 0, [0x62])
  | .f64Lt => some (.fpSimdBin .f64Lt .f64 .f64 .i32 0, [0x63])
  | .f64Gt => some (.fpSimdBin .f64Gt .f64 .f64 .i32 0, [0x64])
  | .f64Le => some (.fpSimdBin .f64Le .f64 .f64 .i32 0, [0x65])
  | .f64Ge => some (.fpSimdBin .f64Ge .f64 .f64 .i32 0, [0x66])
  | .f32Abs => some (.fpSimdUn .f32Abs .f32 .f32 0, [0x8B])
  | .f32Neg => some (.fpSimdUn .f32Neg .f32 .f32 0, [0x8C])
  | .f32Sqrt => some (.fpSimdUn .f32Sqrt .f32 .f32 0, [0x91])
  | .f32Add => some (.fpSimdBin .f32Add .f32 .f32 .f32 0, [0x92])
  | .f32Sub => some (.fpSimdBin .f32Sub .f32 .f32 .f32 0, [0x93])
  | .f32Mul => some (.fpSimdBin .f32Mul .f32 .f32 .f32 0, [0x94])
  | .f32Div => some (.fpSimdBin .f32Div .f32 .f32 .f32 0, [0x95])
  | .f32Min => some (.fpSimdBin .f32Min .f32 .f32 .f32 0, [0x96])
  | .f32Max => some (.fpSimdBin .f32Max .f32 .f32 .f32 0, [0x97])
  | .f32Copysign => some (.fpSimdBin .f32Copysign .f32 .f32 .f32 0, [0x98])
  | .f64Abs => some (.fpSimdUn .f64Abs .f64 .f64 0, [0x99])
  | .f64Neg => some (.fpSimdUn .f64Neg .f64 .f64 0, [0x9A])
  | .f64Sqrt => some (.fpSimdUn .f64Sqrt .f64 .f64 0, [0x9F])
  | .f64Add => some (.fpSimdBin .f64Add .f64 .f64 .f64 0, [0xA0])
  | .f64Sub => some (.fpSimdBin .f64Sub .f64 .f64 .f64 0, [0xA1])
  | .f64Mul => some (.fpSimdBin .f64Mul .f64 .f64 .f64 0, [0xA2])
  | .f64Div => some (.fpSimdBin .f64Div .f64 .f64 .f64 0, [0xA3])
  | .f64Min => some (.fpSimdBin .f64Min .f64 .f64 .f64 0, [0xA4])
  | .f64Max => some (.fpSimdBin .f64Max .f64 .f64 .f64 0, [0xA5])
  | .f64Copysign => some (.fpSimdBin .f64Copysign .f64 .f64 .f64 0, [0xA6])
  | .f32ConvertSI32 => some (.fpSimdUn .f32ConvertSI32 .i32 .f32 0, [0xB2])
  | .f32ConvertUI32 => some (.fpSimdUn .f32ConvertUI32 .i32 .f32 0, [0xB3])
  | .f32DemoteF64 => some (.fpSimdUn .f32DemoteF64 .f64 .f32 0, [0xB6])
  | .f64ConvertSI32 => some (.fpSimdUn .f64ConvertSI32 .i32 .f64 0, [0xB7])
  | .f64ConvertUI32 => some (.fpSimdUn .f64ConvertUI32 .i32 .f64 0, [0xB8])
  | .f64ConvertSI64 => some (.fpSimdUn .f64ConvertSI64 .i64 .f64 0, [0xB9])
  | .f64ConvertUI64 => some (.fpSimdUn .f64ConvertUI64 .i64 .f64 0, [0xBA])
  | .f64PromoteF32 => some (.fpSimdUn .f64PromoteF32 .f32 .f64 0, [0xBB])
  | .i32FromBitsF32 => some (.fpSimdUn .i32FromBitsF32 .f32 .i32 0, [0xBC])
  | .i64FromBitsF64 => some (.fpSimdUn .i64FromBitsF64 .f64 .i64 0, [0xBD])
  | .f32FromBitsI32 => some (.fpSimdUn .f32FromBitsI32 .i32 .f32 0, [0xBE])
  | .f64FromBitsI64 => some (.fpSimdUn .f64FromBitsI64 .i64 .f64 0, [0xBF])
  | .f32FmaRaw | .f64FmaRaw | .f32AddRaw | .f32SubRaw | .f32MulRaw | .f32DivRaw
  | .f32SqrtRaw | .f32PromoteRaw | .f64DemoteRaw
  | .v128FromPair64 | .f64AddRaw | .f64SubRaw | .f64MulRaw | .f64DivRaw | .f64SqrtRaw | .f64NegRaw => none

def loadCode : WasmTy → MemWidth → Bool → Bytes
  | .i32, .w32, _ => [0x28] | .i64, .w64, _ => [0x29]
  | .f32, .w32, _ => [0x2a] | .f64, .w64, _ => [0x2b]
  | .i32, .w8, z => [if z then 0x2d else 0x2c]
  | .i32, .w16, z => [if z then 0x2f else 0x2e]
  | .i64, .w8, z => [if z then 0x31 else 0x30]
  | .i64, .w16, z => [if z then 0x33 else 0x32]
  | .i64, .w32, z => [if z then 0x35 else 0x34]
  | .v128, .w128, _ => [0xfd, 0]
  | _, _, _ => [0xff]

def storeCode : WasmTy → MemWidth → Bytes
  | .i32, .w32 => [0x36] | .i64, .w64 => [0x37]
  | .f32, .w32 => [0x38] | .f64, .w64 => [0x39]
  | .i32, .w8 => [0x3a] | .i32, .w16 => [0x3b]
  | .i64, .w8 => [0x3c] | .i64, .w16 => [0x3d] | .i64, .w32 => [0x3e]
  | .v128, .w128 => [0xfd, 11]
  | _, _ => [0xff]

def memArg (d : UInt32) : Bytes := 0 :: u32 d.toNat

def fpBytes (op : FpSimdOp) (imm : UInt32) :=
  ((fpEncoding imm op).map Prod.snd).getD [0xff]

mutual
def instruction : WasmInstr → Bytes
  | .unreachable => [0]
  | .nop => [1]
  | .block t b => 2 :: blockType t :: (instructions b ++ [11])
  | .loop t b => 3 :: blockType t :: (instructions b ++ [11])
  | .ifElse t y n => 4 :: blockType t :: (instructions y ++ [5] ++ instructions n ++ [11])
  | .br d => 12 :: u32 d
  | .brIf d => 13 :: u32 d
  | .brTable ds d => 14 :: (vec u32 ds ++ u32 d)
  | .ret => [15]
  | .call f => 16 :: u32 f
  | .callIndirect t => 17 :: (u32 t ++ [0])
  | .returnCall f => 18 :: u32 f
  | .returnCallIndirect t => 19 :: (u32 t ++ [0])
  | .drop => [26]
  | .select => [27]
  | .localGet i => 32 :: u32 i
  | .localSet i => 33 :: u32 i
  | .localTee i => 34 :: u32 i
  | .globalGet i => 35 :: u32 i
  | .globalSet i => 36 :: u32 i
  | .memLoad t w z d => loadCode t w z ++ memArg d
  | .memStore t w d => storeCode t w ++ memArg d
  | .threadFence => [0xfe,3,0]
  | .thread64 op d => 0xfe :: op.code :: 3 :: u32 d.toNat
  | .memorySize => [63,0]
  | .i32Const v => 65 :: s32 v
  | .i64Const v => 66 :: s64 v
  | .f32Const v => 67 :: le32 v
  | .f64Const v => 68 :: le64 v
  | .v128Const lo hi => 0xfd :: 12 :: (le64 lo ++ le64 hi)
  | .intEqz b => [if b then 0x50 else 0x45]
  | .intCmp b cc => [(if b then 0x51 else 0x46) + cmpCode cc]
  | .intUn _ op | .intBin _ op => [aluCode op]
  | .i32WrapI64 => [0xa7]
  | .i64ExtendI32 s => [if s then 0xac else 0xad]
  | .fpSimdUn op _ _ i | .fpSimdBin op _ _ _ i => fpBytes op i
  | .fpSimdTern op .. => fpBytes op 0
  | .i8x16Shuffle ls => 0xfd :: 13 :: ls
  | .v128LoadSplat w d => 0xfd :: (7 + w.code) :: memArg d
  | .v128Load8Lane d l => 0xfd :: 84 :: (memArg d ++ [l])
  | .i16x8ExtendLow8U => 0xfd :: u32 137
  | .i32x4ExtendLow16U => 0xfd :: u32 169

def instructions : List WasmInstr → Bytes
  | [] => []
  | i :: is => instruction i ++ instructions is
end

def localRun (t : WasmTy) : Bytes := [1, val t]

def codeBody (fn : WasmFunc) : Bytes :=
  frame (vec localRun fn.locals ++ instructions fn.body ++ [11])

def put (out : ByteArray) (bs : Bytes) : ByteArray := bs.foldl ByteArray.push out

def putSection {α : Type} (out : ByteArray) (id : UInt8) (f : α → Bytes) (xs : List α) : ByteArray :=
  let payload := xs.foldl (fun a x => put a (f x)) (put ByteArray.empty (u32 xs.length))
  put (out.push id) (u32 payload.size) ++ payload

def magic : Bytes := [0,97,115,109,1,0,0,0]

/-- Binary output for the shared import-free AST. Reserved opcode 0xff
    denotes an impossible opcode/type combination outside the wire grammar. -/
def encodeWasmBinary (m : WasmModule) : ByteArray :=
  let a := put ByteArray.empty magic
  let a := putSection a 1 signature m.types
  let a := putSection a 3 u32 m.funcTypes
  let a := putSection a 4 (fun l => 0x70 :: limits l) m.tables
  let a := putSection a 5 limits m.memories
  let a := putSection a 6 global m.globals
  let a := putSection a 7 external m.exports
  let a := putSection a 9 elemSeg m.elems
  let a := putSection a 10 codeBody m.funcs
  putSection a 11 dataSeg m.datas

@[simp] theorem put_spec (out : ByteArray) (bs : Bytes) :
    (put out bs).data.toList = out.data.toList ++ bs := by
  induction bs generalizing out with
  | nil => simp [put]
  | cons b bs ih =>
    change (put (out.push b) bs).data.toList = _
    simp [ih, ByteArray.push]

theorem putVec_spec {α : Type} (f : α → Bytes) (xs : List α) (out : ByteArray) :
    (xs.foldl (fun a x => put a (f x)) out).data.toList =
    out.data.toList ++ xs.flatMap f := by
  induction xs generalizing out <;> simp [*]

theorem putSection_spec {α : Type} (a : ByteArray) (tag : UInt8) (f : α → Bytes) (xs : List α) :
    (putSection a tag f xs).data.toList = a.data.toList ++ (tag :: frame (vec f xs)) := by
  have len (x : ByteArray) : x.size = x.data.toList.length := (Array.length_toList).symm
  simp only [putSection, len, ByteArray.data_append, Array.toList_append, put_spec, putVec_spec]
  simp [vec, frame, ByteArray.push]

theorem parse_frame (bs rest : Bytes) (h : bs.length < 4294967296) :
    parseBytesVec (frame bs ++ rest) = some (bs, rest) := by
  simp [parseBytesVec, frame, List.append_assoc, parse_u32 _ _ h]

theorem parse_vec {α : Type} (p : Bytes → Option (α × Bytes)) (f : α → Bytes)
    (xs : List α) (rest : Bytes) (h : xs.length < 4294967296)
    (he : ∀ x ∈ xs, ∀ r, p (f x ++ r) = some (x,r)) :
    parseVec p (vec f xs ++ rest) = some (xs, rest) := by
  have aux (acc : List α) : parseMany p xs.length acc (xs.flatMap f ++ rest) =
      some (acc.reverse ++ xs, rest) := by
    clear h
    induction xs generalizing acc with
    | nil => simp [parseMany]
    | cons x xs ih =>
      simp only [List.length_cons, parseMany, List.flatMap_cons, List.append_assoc, he x (by simp)]
      simpa using ih (fun a ha => he a (by simp [ha])) (x :: acc)
  simp [parseVec, vec, List.append_assoc, parse_u32 _ _ h, aux]

theorem parse_le32 (w : UInt32) (r : Bytes) :
    parseFixed32 (le32 w ++ r) = some (w,r) := by
  simp only [le32, List.cons_append, List.nil_append, parseFixed32, Option.some.injEq, Prod.mk.injEq]
  refine ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => ?_), trivial⟩
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases a : i < 8
  · simp (disch := omega) [a,hi,show i < 16 by omega,show i < 24 by omega]
  by_cases b : i < 16
  · simp (disch := omega) [a,b,hi,show i < 24 by omega]
  by_cases c : i < 24 <;> simp (disch := omega) [a,b,c,hi]

theorem parse_le64 (w : UInt64) (r : Bytes) :
    parseFixed64 (le64 w ++ r) = some (w,r) := by
  simp only [le64, List.append_assoc, parseFixed64, parse_le32, Option.some.injEq, Prod.mk.injEq]
  refine ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => ?_), trivial⟩
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases a : i < 32 <;> simp (disch := omega) [a,hi]

theorem parse_val (t : WasmTy) (r : Bytes) : parseValTy (val t :: r) = some (t,r) := by
  cases t <;> rfl

theorem parse_bt (ts : List WasmFuncType) (t : Option WasmTy) (r : Bytes) :
    parseBlockType ts (blockType t :: r) = some (t,r) := by
  cases t with
  | none => rfl
  | some t => cases t <;> rfl

def Fits (n : Nat) := n < 4294967296

theorem parse_signature (s : WasmFuncType) (h : Fits s.params.length) (r : Bytes) :
    parseFuncType (signature s ++ r) = some (s,r) := by
  have hv (xs : List WasmTy) (hx : Fits xs.length) (rest : Bytes) :=
    parse_vec parseValTy (fun t => [val t]) xs rest hx (fun t _ => parse_val t)
  have hr : Fits s.ret.toList.length := by cases s.ret <;> simp [Fits]
  simp only [signature, List.cons_append, List.append_assoc, parseFuncType, hv _ h, hv _ hr]
  cases s with
  | mk ps t => cases t <;> rfl

def LimitsFit (l : WasmLimits) := Fits l.min ∧ (∀ n ∈ l.max, Fits n ∧ l.min ≤ n) ∧ (l.shared → l.max.isSome)

theorem parse_limits (l : WasmLimits) (h : LimitsFit l) (r : Bytes) :
    parseLimits (limits l ++ r) = some (l,r) := by
  cases l with
  | mk m mx sh =>
    cases mx with
    | none => cases sh <;> simp [limits, parseLimits, parse_u32 _ _ h.1, LimitsFit] at *
    | some n =>
      obtain ⟨hn,hm⟩ := h.2.1 n rfl
      cases sh <;> simp [limits, List.cons_append, List.append_assoc, parseLimits, parse_u32 _ _ h.1,
        parse_u32 _ _ hn, hm, ↓reduceIte]

def GlobalFits (g : WasmGlobal) : Prop :=
  match g.ty with
  | .i32 | .f32 => g.init.hi = 0 ∧ g.init.lo.toUInt32.toUInt64 = g.init.lo
  | .i64 | .f64 => g.init.hi = 0
  | .v128 => True

theorem parse_global (g : WasmGlobal) (h : GlobalFits g) (r : Bytes) :
    parseGlobal (global g ++ r) = some (g,r) := by
  have p12 (rest : Bytes) : parseUleb32 (12 :: rest) = some (12,rest) := rfl
  rcases g with ⟨t,m,x,y⟩
  cases t <;> cases m <;> simp [GlobalFits] at h <;>
    simp [global,parseGlobal,parse_val,parseConstExpr,parse_s32,parse_s64,parse_le32,parse_le64,
      p12, List.append_assoc, *]

def ExportFits (e : WasmExport) : Prop :=
  Fits e.name.toUTF8.data.toList.length ∧ e.kind ≤ 3 ∧ Fits e.idx ∧
  decodeUtf8Chars e.name.toUTF8.data.toList = some e.name.toList

theorem parse_external (e : WasmExport) (h : ExportFits e) (r : Bytes) :
    parseExport (external e ++ r) = some (e,r) := by
  obtain ⟨hl,hk,hi,hn⟩ := h
  simp only [external,parseExport,parseName,List.append_assoc,parse_frame _ _ hl,hn,
    Option.map_some,Option.bind_some,hk,↓reduceIte,parse_u32 _ _ hi]
  simp [hk,parse_u32 _ _ hi]

def ElemFits (e : WasmElemSeg) : Prop :=
  Fits e.offset ∧ Fits e.funcIndices.length ∧ ∀ i ∈ e.funcIndices, Fits i

theorem parse_element (e : WasmElemSeg) (h : ElemFits e) (r : Bytes) :
    parseElemSeg (elemSeg e ++ r) = some (e,r) := by
  obtain ⟨ho,hl,hi⟩ := h
  have he := parse_vec parseUleb32 u32 e.funcIndices r hl (fun i h r => parse_u32 i r (hi i h))
  simp [elemSeg,active,parseElemSeg,parseConstExpr,List.append_assoc,parse_s32,he,Nat.mod_eq_of_lt ho]

theorem parse_data (e : WasmDataSeg) (h : Fits e.offset ∧ Fits e.bytes.length) (r : Bytes) :
    parseDataSeg (dataSeg e ++ r) = some (e,r) := by
  simp [dataSeg,active,parseDataSeg,parseConstExpr,List.append_assoc,parse_s32,
    parse_frame _ _ h.2,Nat.mod_eq_of_lt h.1]

/-- The parser normalizes redundant width flags, immediates and type
    annotations. This grammar describes their canonical representatives. -/
inductive Atomic : WasmInstr → Prop where
  | threadFence : Atomic .threadFence
  | thread64 (op : ThreadOp) (d : UInt32) : Atomic (.thread64 op d)
  | unreachable : Atomic .unreachable
  | nop : Atomic .nop
  | ret : Atomic .ret
  | drop : Atomic .drop
  | select : Atomic .select
  | memorySize : Atomic .memorySize
  | wrap : Atomic .i32WrapI64
  | extend (b : Bool) : Atomic (.i64ExtendI32 b)
  | eqz (b : Bool) : Atomic (.intEqz b)
  | cmp (b : Bool) (cc : CmpCond) : Atomic (.intCmp b cc)
  | low8 : Atomic .i16x8ExtendLow8U
  | low16 : Atomic .i32x4ExtendLow16U
  | i32 (n : UInt32) : Atomic (.i32Const n)
  | i64 (n : UInt64) : Atomic (.i64Const n)
  | f32 (n : UInt32) : Atomic (.f32Const n)
  | f64 (n : UInt64) : Atomic (.f64Const n)
  | v128 (x y : UInt64) : Atomic (.v128Const x y)
  | table (ds : List Nat) (d : Nat) (hl : Fits ds.length) (hs : ∀ i ∈ ds, Fits i)
      (hd : Fits d) : Atomic (.brTable ds d)
  | shuffle (ls : Bytes) (h : ls.length = 16) : Atomic (.i8x16Shuffle ls)
  | lane (d : UInt32) (i : UInt8) (h : i < 16) : Atomic (.v128Load8Lane d i)
  | br (n : Nat) (h : Fits n) : Atomic (.br n)
  | brIf (n : Nat) (h : Fits n) : Atomic (.brIf n)
  | call (n : Nat) (h : Fits n) : Atomic (.call n)
  | callIndirect (n : Nat) (h : Fits n) : Atomic (.callIndirect n)
  | returnCall (n : Nat) (h : Fits n) : Atomic (.returnCall n)
  | returnCallIndirect (n : Nat) (h : Fits n) : Atomic (.returnCallIndirect n)
  | localGet (n : Nat) (h : Fits n) : Atomic (.localGet n)
  | localSet (n : Nat) (h : Fits n) : Atomic (.localSet n)
  | localTee (n : Nat) (h : Fits n) : Atomic (.localTee n)
  | globalGet (n : Nat) (h : Fits n) : Atomic (.globalGet n)
  | globalSet (n : Nat) (h : Fits n) : Atomic (.globalSet n)
  | clz32 : Atomic (.intUn false .clz32)
  | ctz32 : Atomic (.intUn false .ctz32)
  | popcnt32 : Atomic (.intUn false .popcnt32)
  | add32 : Atomic (.intBin false .add32)
  | sub32 : Atomic (.intBin false .sub32)
  | mul32 : Atomic (.intBin false .mul32)
  | sdiv32 : Atomic (.intBin false .sdiv32)
  | udiv32 : Atomic (.intBin false .udiv32)
  | srem32 : Atomic (.intBin false .srem32)
  | urem32 : Atomic (.intBin false .urem32)
  | and32 : Atomic (.intBin false .and32)
  | or32 : Atomic (.intBin false .or32)
  | xor32 : Atomic (.intBin false .xor32)
  | shl32 : Atomic (.intBin false .shl32)
  | ashr32 : Atomic (.intBin false .ashr32)
  | lshr32 : Atomic (.intBin false .lshr32)
  | clz64 : Atomic (.intUn true .clz64)
  | ctz64 : Atomic (.intUn true .ctz64)
  | popcnt64 : Atomic (.intUn true .popcnt64)
  | add64 : Atomic (.intBin true .add64)
  | sub64 : Atomic (.intBin true .sub64)
  | mul64 : Atomic (.intBin true .mul64)
  | sdiv64 : Atomic (.intBin true .sdiv64)
  | udiv64 : Atomic (.intBin true .udiv64)
  | srem64 : Atomic (.intBin true .srem64)
  | urem64 : Atomic (.intBin true .urem64)
  | and64 : Atomic (.intBin true .and64)
  | or64 : Atomic (.intBin true .or64)
  | xor64 : Atomic (.intBin true .xor64)
  | shl64 : Atomic (.intBin true .shl64)
  | ashr64 : Atomic (.intBin true .ashr64)
  | lshr64 : Atomic (.intBin true .lshr64)
  | memLoadi32w32true (d : UInt32) : Atomic (.memLoad .i32 .w32 true d)
  | memLoadi64w64true (d : UInt32) : Atomic (.memLoad .i64 .w64 true d)
  | memLoadf32w32true (d : UInt32) : Atomic (.memLoad .f32 .w32 true d)
  | memLoadf64w64true (d : UInt32) : Atomic (.memLoad .f64 .w64 true d)
  | memLoadi32w8false (d : UInt32) : Atomic (.memLoad .i32 .w8 false d)
  | memLoadi32w8true (d : UInt32) : Atomic (.memLoad .i32 .w8 true d)
  | memLoadi32w16false (d : UInt32) : Atomic (.memLoad .i32 .w16 false d)
  | memLoadi32w16true (d : UInt32) : Atomic (.memLoad .i32 .w16 true d)
  | memLoadi64w8false (d : UInt32) : Atomic (.memLoad .i64 .w8 false d)
  | memLoadi64w8true (d : UInt32) : Atomic (.memLoad .i64 .w8 true d)
  | memLoadi64w16false (d : UInt32) : Atomic (.memLoad .i64 .w16 false d)
  | memLoadi64w16true (d : UInt32) : Atomic (.memLoad .i64 .w16 true d)
  | memLoadi64w32false (d : UInt32) : Atomic (.memLoad .i64 .w32 false d)
  | memLoadi64w32true (d : UInt32) : Atomic (.memLoad .i64 .w32 true d)
  | memStorei32w32 (d : UInt32) : Atomic (.memStore .i32 .w32 d)
  | memStorei64w64 (d : UInt32) : Atomic (.memStore .i64 .w64 d)
  | memStoref32w32 (d : UInt32) : Atomic (.memStore .f32 .w32 d)
  | memStoref64w64 (d : UInt32) : Atomic (.memStore .f64 .w64 d)
  | memStorei32w8 (d : UInt32) : Atomic (.memStore .i32 .w8 d)
  | memStorei32w16 (d : UInt32) : Atomic (.memStore .i32 .w16 d)
  | memStorei64w8 (d : UInt32) : Atomic (.memStore .i64 .w8 d)
  | memStorei64w16 (d : UInt32) : Atomic (.memStore .i64 .w16 d)
  | memStorei64w32 (d : UInt32) : Atomic (.memStore .i64 .w32 d)
  | memLoadv128w128true (d : UInt32) : Atomic (.memLoad .v128 .w128 true d)
  | memStorev128w128 (d : UInt32) : Atomic (.memStore .v128 .w128 d)
  | v128LoadSplatw8 (d : UInt32) : Atomic (.v128LoadSplat .w8 d)
  | v128LoadSplatw16 (d : UInt32) : Atomic (.v128LoadSplat .w16 d)
  | v128LoadSplatw32 (d : UInt32) : Atomic (.v128LoadSplat .w32 d)
  | v128LoadSplatw64 (d : UInt32) : Atomic (.v128LoadSplat .w64 d)
  | fp (op : FpSimdOp) (i : WasmInstr) (bs : Bytes)
      (h : fpEncoding 0 op = some (i,bs)) : Atomic i
  | v128Extract8U (l : UInt8) (h : l < 16) : Atomic (.fpSimdUn .v128Extract8U .v128 .i32 l.toUInt32)
  | v128Extract32 (l : UInt8) (h : l < 4) : Atomic (.fpSimdUn .v128Extract32 .v128 .i32 l.toUInt32)
  | v128Replace32 (l : UInt8) (h : l < 4) : Atomic (.fpSimdBin .v128Replace32 .v128 .i32 .v128 l.toUInt32)
  | v128Extract64 (l : UInt8) (h : l < 2) : Atomic (.fpSimdUn .v128Extract64 .v128 .i64 l.toUInt32)
  | v128Replace64 (l : UInt8) (h : l < 2) : Atomic (.fpSimdBin .v128Replace64 .v128 .i64 .v128 l.toUInt32)
  | f32x4ExtractLane (l : UInt8) (h : l < 4) : Atomic (.fpSimdUn .f32x4ExtractLane .v128 .f32 l.toUInt32)
  | f32x4ReplaceLane (l : UInt8) (h : l < 4) : Atomic (.fpSimdBin .f32x4ReplaceLane .v128 .f32 .v128 l.toUInt32)
  | f64x2ExtractLane (l : UInt8) (h : l < 2) : Atomic (.fpSimdUn .f64x2ExtractLane .v128 .f64 l.toUInt32)
  | f64x2ReplaceLane (l : UInt8) (h : l < 2) : Atomic (.fpSimdBin .f64x2ReplaceLane .v128 .f64 .v128 l.toUInt32)

theorem memArg_spec (d : UInt32) (r : Bytes) :
    parseMemArg (memArg d ++ r) = some (d,r) := by
  have z (s : Bytes) : parseUleb32 (0 :: s) = some (0,s) := rfl
  simp [memArg, parseMemArg, z, parse_u32 _ _ d.toNat_lt]

def ParsesOne (i : WasmInstr) : Prop :=
  instruction i ≠ [] ∧ ∀ ts k acc r, parseInstrSeq ts (k+1) acc (instruction i ++ r) =
    parseInstrSeq ts k (acc ++ [i]) r

set_option maxHeartbeats 7000000 in
theorem fp_spec (op : FpSimdOp) (i : WasmInstr) (bs : Bytes)
    (h : fpEncoding 0 op = some (i,bs)) : ParsesOne i := by
  cases op <;> simp only [fpEncoding, Option.some.injEq, Prod.mk.injEq] at h
  all_goals first | contradiction | (obtain ⟨rfl,rfl⟩ := h; exact ⟨by decide, fun _ _ _ _ => rfl⟩)

set_option maxHeartbeats 7000000 in
theorem atomic_spec (i : WasmInstr) (h : Atomic i) : ParsesOne i := by
  cases h
  case fp op bs he => exact fp_spec op i bs he
  case cmp b cc => cases b <;> cases cc <;> exact ⟨by decide, fun _ _ _ _ => rfl⟩
  case eqz b => cases b <;> exact ⟨by decide, fun _ _ _ _ => rfl⟩
  case extend b => cases b <;> exact ⟨by decide, fun _ _ _ _ => rfl⟩
  all_goals try exact ⟨by decide, fun _ _ _ _ => rfl⟩
  all_goals
    refine ⟨?_, fun ts k acc r => ?_⟩
    · simp [instruction, loadCode, storeCode, fpBytes, fpEncoding, u32, unsigned]
  case thread64 op d =>
    cases op
    case rmw op => cases op <;> simp [instruction, parseInstrSeq, ThreadOp.code, ThreadOp.ofCode?, parse_u32 _ _ d.toNat_lt]
    all_goals simp [instruction, parseInstrSeq, ThreadOp.code, ThreadOp.ofCode?, parse_u32 _ _ d.toNat_lt]
  case table ds d hl hs hd =>
    have hv (s : Bytes) := parse_vec parseUleb32 u32 ds s hl (fun x hx r => parse_u32 x r (hs x hx))
    simp only [instruction,List.cons_append,List.append_assoc,parseInstrSeq,hv,parse_u32 _ _ hd]
  case shuffle ls h =>
    have he : ∀ r, parseUleb32 (13 :: r) = some (13, r) := fun _ => rfl
    have ht : (ls ++ r).take 16 = ls := by rw [← h, List.take_left]
    have hd : (ls ++ r).drop 16 = r := by rw [← h, List.drop_left]
    simp [instruction,parseInstrSeq,parseSimdInstr,he,h,ht,hd,show ¬16+r.length < 16 by omega]
  all_goals
    have short (x : UInt8) (s : Bytes) (h : x.toNat < 128) :
        parseUleb32 (x :: s) = some (x.toNat, s) := by
      simp [parseUleb32,parseUlebAux,h,guard,show x.toNat < 4294967296 by omega]
    first
    | (rename_i n hn; have hn' : n < 4294967296 := hn
       simp [instruction,List.append_assoc,parseInstrSeq,parse_u32 _ _ hn',
         show ∀ r, parseUleb32 (0 :: r) = some (0,r) from fun _ => rfl])
    | (simp (disch := decide) [instruction, loadCode, storeCode, fpBytes, fpEncoding, List.append_assoc,
         parseInstrSeq, memArg_spec, parse_s32, parse_s64, parse_le32, parse_le64,
         parseSimdInstr, MemWidth.code, short, parse_u32, *])

inductive WireSeq : List WasmInstr → Prop where
  | nil : WireSeq []
  | atom {i xs} : Atomic i → WireSeq xs → WireSeq (i :: xs)
  | block (t) {b xs} : WireSeq b → WireSeq xs → WireSeq (.block t b :: xs)
  | loop (t) {b xs} : WireSeq b → WireSeq xs → WireSeq (.loop t b :: xs)
  | cond (t) {y n xs} : WireSeq y → WireSeq n → WireSeq xs → WireSeq (.ifElse t y n :: xs)

def endByte (e : Bool) : UInt8 := if e then 5 else 11

theorem parse_sequence (ts : List WasmFuncType) (xs : List WasmInstr) (h : WireSeq xs)
    (k : Nat) (hk : (instructions xs).length < k)
    (acc : List WasmInstr) (e : Bool) (r : Bytes) :
    parseInstrSeq ts k acc (instructions xs ++ (endByte e :: r)) = some (acc ++ xs,e,r) := by
  induction h generalizing k acc e r with
  | nil =>
    cases k with
    | zero => omega
    | succ => cases e <;> rw [List.append_nil] <;> rfl
  | @atom i xs hi _ ih =>
    obtain ⟨hn, step⟩ := atomic_spec i hi
    have hp : 0 < (instruction i).length := by simp [List.length_pos_iff,hn]
    cases k with
    | zero => omega
    | succ k =>
      simp only [instructions, List.length_append] at hk
      rw [instructions, List.append_assoc, step, ih k (by omega)]
      simp
  | @block t b xs _ _ ib ix | @loop t b xs _ _ ib ix =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [instructions, instruction, List.length_append, List.length_cons] at hk
      have inner (rest : Bytes) :
          parseInstrSeq ts k [] (instructions b ++ (11 :: rest)) = some (b,false,rest) :=
        ib k (by omega) [] false rest
      simp only [instructions,instruction,List.append_assoc,List.cons_append,List.nil_append,
        parseInstrSeq,parse_bt,inner]
      rw [ix k (by omega)]; simp
  | @cond t y n xs _ _ _ iy ino ix =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [instructions, instruction, List.length_append, List.length_cons] at hk
      have yes (rest : Bytes) :
          parseInstrSeq ts k [] (instructions y ++ (5 :: rest)) = some (y,true,rest) :=
        iy k (by omega) [] true rest
      have neg (rest : Bytes) :
          parseInstrSeq ts k [] (instructions n ++ (11 :: rest)) = some (n,false,rest) :=
        ino k (by omega) [] false rest
      simp only [instructions,instruction,List.append_assoc,List.cons_append,List.nil_append,
        parseInstrSeq,parse_bt,yes,neg]
      rw [ix k (by omega)]; simp

theorem parse_locals (xs : List WasmTy) (h : xs.length ≤ maxFunctionLocals) (r : Bytes) :
    parseVec parseLocalRun (vec localRun xs ++ r) = some (xs.map (fun x => (1,x)),r) := by
  let f (a : Nat × WasmTy) := localRun a.2
  have he : vec localRun xs = vec f (xs.map (fun x => (1,x))) := by
    simp [vec,List.flatMap_map,Function.comp_def,f]
  rw [he]
  apply parse_vec _ _ _ _ (by unfold maxFunctionLocals at h; simp; omega)
  intro x hx rest
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  cases t <;> rfl

def BodyFits (fn : WasmFunc) :=
  fn.locals.length ≤ maxFunctionLocals ∧ WireSeq fn.body ∧
  Fits (vec localRun fn.locals ++ instructions fn.body ++ [11]).length

theorem parse_body (ts : List WasmFuncType) (fn : WasmFunc) (h : BodyFits fn) (r : Bytes) :
    parseCodeBody ts fn.typeIdx (codeBody fn ++ r) = some (fn,r) := by
  obtain ⟨hl,hb,hsize⟩ := h
  have hc (l : List WasmTy) (n : Nat) :
      (l.map (fun t => (1,t))).foldl (fun s (c,_) => s + c) n = n + l.length := by
    induction l generalizing n with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.foldl_cons,ih,List.length_cons]; omega
  have he (l : List WasmTy) :
      (l.map (fun t => (1,t))).flatMap (fun (c,t) => List.replicate c t) = l := by
    induction l <;> simp [*,List.replicate_succ]
  have hi : parseInstrSeq ts ((instructions fn.body ++ [11]).length + 1) []
      (instructions fn.body ++ [11]) = some (fn.body,false,[]) :=
    parse_sequence ts _ hb _ (by simp; omega) [] false []
  rw [codeBody,parseCodeBody,parse_frame _ _ hsize,List.append_assoc]
  simp only [parse_locals _ hl, hc, Nat.zero_add, show ¬fn.locals.length > maxFunctionLocals by omega,
    ↓reduceIte, he, hi]

theorem parse_bodies (ts : List WasmFuncType) (fs : List WasmFunc) (acc : List WasmFunc)
    (h : ∀ f ∈ fs, BodyFits f) :
    parseBodies ts (fs.map WasmFunc.typeIdx) acc (fs.flatMap codeBody) =
      some (acc.reverse ++ fs,[]) := by
  induction fs generalizing acc with
  | nil => simp [parseBodies]
  | cons f fs ih =>
    simp only [List.map_cons, List.flatMap_cons, parseBodies, parse_body _ _ (h f (by simp))]
    simpa using ih (f :: acc) (fun g hg => h g (by simp [hg]))

/-- Bounds apply both to the vector count and to its byte length. -/
def SectionFits {α : Type} (f : α → Bytes) (p : α → Prop) (xs : List α) :=
  Fits (vec f xs).length ∧ Fits xs.length ∧ ∀ x ∈ xs, p x

def tableEntry (l : WasmLimits) : Bytes := 0x70 :: limits l

/-- Representability in the frontend's wire format. In particular, a
    function cannot carry a second independent type index in its body. -/
structure Encodable (m : WasmModule) : Prop where
  imports : m.numImports = 0
  indices : m.funcTypes = m.funcs.map WasmFunc.typeIdx
  types : SectionFits signature (fun s => Fits s.params.length) m.types
  functions : SectionFits u32 Fits m.funcTypes
  tables : SectionFits tableEntry LimitsFit m.tables
  memories : SectionFits limits LimitsFit m.memories
  globals : SectionFits global GlobalFits m.globals
  exports : SectionFits external ExportFits m.exports
  elems : SectionFits elemSeg ElemFits m.elems
  code : SectionFits codeBody BodyFits m.funcs
  datas : SectionFits dataSeg (fun d => Fits d.offset ∧ Fits d.bytes.length) m.datas

def recordBytes {α : Type} (k : UInt8) (f : α → Bytes) (xs : List α) :=
  k :: frame (vec f xs)

def sections (m : WasmModule) : Bytes :=
  recordBytes 1 signature m.types ++ recordBytes 3 u32 m.funcTypes ++
  recordBytes 4 tableEntry m.tables ++ recordBytes 5 limits m.memories ++
  recordBytes 6 global m.globals ++ recordBytes 7 external m.exports ++
  recordBytes 9 elemSeg m.elems ++ recordBytes 10 codeBody m.funcs ++
  recordBytes 11 dataSeg m.datas

theorem encode_bytes (m : WasmModule) :
    (encodeWasmBinary m).data.toList = magic ++ sections m := by
  simp only [encodeWasmBinary,putSection_spec,put_spec,sections,recordBytes,
    tableEntry,List.append_assoc]
  rfl

theorem parse_records (m : WasmModule) (h : Encodable m) (k : Nat) :
    parseSections (k+9) {} (sections m) = some m := by
  have ht := parse_vec parseFuncType signature m.types [] h.types.2.1
    (fun x hx => parse_signature x (h.types.2.2 x hx))
  have hf := parse_vec parseUleb32 u32 m.funcTypes [] h.functions.2.1
    (fun x hx r => parse_u32 x r (h.functions.2.2 x hx))
  have htb := parse_vec parseTable tableEntry m.tables [] h.tables.2.1
    (fun x hx => parse_limits x (h.tables.2.2 x hx))
  have hm := parse_vec parseLimits limits m.memories [] h.memories.2.1
    (fun x hx => parse_limits x (h.memories.2.2 x hx))
  have hg := parse_vec parseGlobal global m.globals [] h.globals.2.1
    (fun x hx => parse_global x (h.globals.2.2 x hx))
  have he := parse_vec parseExport external m.exports [] h.exports.2.1
    (fun x hx => parse_external x (h.exports.2.2 x hx))
  have hel := parse_vec parseElemSeg elemSeg m.elems [] h.elems.2.1
    (fun x hx => parse_element x (h.elems.2.2 x hx))
  have hd := parse_vec parseDataSeg dataSeg m.datas [] h.datas.2.1
    (fun x hx => parse_data x (h.datas.2.2 x hx))
  simp only [List.append_nil] at ht hf htb hm hg he hel hd
  have hcount : m.funcTypes.length = m.funcs.length := by rw [h.indices,List.length_map]
  have hcode : parseUleb32 (vec codeBody m.funcs) = some (m.funcs.length,m.funcs.flatMap codeBody) :=
    parse_u32 _ _ h.code.2.1
  have hb : parseBodies m.types m.funcTypes [] (m.funcs.flatMap codeBody) = some (m.funcs,[]) := by
    rw [h.indices]
    simpa using parse_bodies m.types m.funcs [] h.code.2.2
  have last : parseBytesVec (frame (vec dataSeg m.datas)) = some (vec dataSeg m.datas,[]) := by
    simpa using parse_frame _ [] h.datas.1
  simp only [sections,recordBytes,List.append_assoc,List.cons_append,parseSections,
    parse_frame _ _ h.types.1,parse_frame _ _ h.functions.1,parse_frame _ _ h.tables.1,
    parse_frame _ _ h.memories.1,parse_frame _ _ h.globals.1,parse_frame _ _ h.exports.1,
    parse_frame _ _ h.elems.1,parse_frame _ _ h.code.1,last,ht,hf,htb,hm,hg,he,hel,hcode,hb,hd,
    hcount,bne_self_eq_false,beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
  have h0 := h.imports
  cases m
  simp_all only

theorem parseWasmBinary_encodeWasmBinary (m : WasmModule) (h : Encodable m) :
    parseWasmBinary (encodeWasmBinary m) = some m := by
  unfold parseWasmBinary
  rw [encode_bytes]
  change parseSections ((sections m).length + 1) {} (sections m) = some m
  have enough : 9 ≤ (sections m).length + 1 := by
    simp only [sections,recordBytes,List.length_append,List.length_cons]
    omega
  simpa only [Nat.sub_add_cancel enough] using parse_records m h ((sections m).length + 1 - 9)
