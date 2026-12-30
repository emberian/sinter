/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Slab

/-!
# `SinterSSA`: Flat 16-Byte Slab CFG + Block-Parameter SSA IR (`Sinter.Ir.SinterSsa`)

Core register/word SSA intermediate representation for `Mach`:
1. **Flat `16 B`-per-op `ByteArray` slab**: Instructions have a fixed core of
   two little-endian 64-bit words `(w0, w1 : UInt64)` inside `opsSlab : ByteArray`
   (`decodeSlot_encodeSlot` proved in pure kernel logic).
2. **Linear memory/arena state tokens (`WireQty.one`)**: Every block enters with a unique live
   linear token `tokParam : VReg`. Reads (`sliceLoad`, `viewLen`, `observePt`, `shapeGuard`,
   `shapeLoad`) borrow the current live token; mutations and calls (`sliceStore`, `call`,
   `shapeStore`) consume `tok → tok'`; terminators consume the live token into the successor
   block or exit. Reusing a stale token after mutation is statically rejected (`#tooth` witness).
3. **Coarse bounded-slack `ObservePt`s**: Placed only at loop back-edges and call/yield sites
   (never per-instruction), verified by `checkObserveBounded` so every CFG cycle traverses an
   `ObservePt` within `maxSlackOps` (`< 15 µs` roll-forward slack).
-/

set_option autoImplicit false

namespace Sinter.Ir

open Sinter.Ir.Slab

/-- Virtual SSA register identifier (`0xFFFF` denotes no register). -/
abbrev VReg := UInt16

def noReg : VReg := 0xFFFF

/-- Resource quantity discipline (`WireQty.one` for linear heap/arena tokens). -/
inductive WireQty where
  | many
  | one
  deriving DecidableEq, Repr, Inhabited

/-- Value types carried by `SinterSSA` virtual registers across Steps 1–4. -/
inductive ValTy where
  | i8
  | i16
  | i32
  | i64
  | f32
  | f64
  | v128
  | tok
  | shapeGuard
  deriving DecidableEq, Repr, Inhabited

namespace ValTy

@[inline] def qty : ValTy → WireQty
  | .tok => .one
  | _    => .many

@[inline] def code : ValTy → UInt8
  | .i8         => 0
  | .i16        => 1
  | .i32        => 2
  | .i64        => 3
  | .f32        => 4
  | .f64        => 5
  | .v128       => 6
  | .tok        => 7
  | .shapeGuard => 8

@[inline] def ofCode? : UInt8 → Option ValTy
  | 0 => some .i8
  | 1 => some .i16
  | 2 => some .i32
  | 3 => some .i64
  | 4 => some .f32
  | 5 => some .f64
  | 6 => some .v128
  | 7 => some .tok
  | 8 => some .shapeGuard
  | _ => none

theorem ofCode_code (t : ValTy) : ofCode? t.code = some t := by
  cases t <;> rfl

end ValTy

/-- Scalar integer & bit-manipulation ALU operations (`i8`/`i16`/`i32`/`i64`). -/
inductive AluOp where
  | add64 | sub64 | and64 | or64 | xor64 | mul64 | shl64 | lshr64 | ashr64
  | add32 | sub32 | and32 | or32 | xor32 | mul32 | shl32 | lshr32 | ashr32
  | udiv64 | urem64 | sdiv64 | srem64
  | udiv32 | urem32 | sdiv32 | srem32
  | clz64 | ctz64 | popcnt64 | clz32 | ctz32 | popcnt32
  | bswap64 | bswap32 | bswap16
  | blsr64
  | zext8 | zext16 | zext32 | sext8 | sext16 | sext32
  deriving DecidableEq, Repr, Inhabited

namespace AluOp

@[inline] def code : AluOp → UInt8
  | .add64 => 0   | .sub64 => 1   | .and64 => 2   | .or64 => 3    | .xor64 => 4
  | .mul64 => 5   | .shl64 => 6   | .lshr64 => 7  | .ashr64 => 8
  | .add32 => 9   | .sub32 => 10  | .and32 => 11  | .or32 => 12   | .xor32 => 13
  | .mul32 => 14  | .shl32 => 15  | .lshr32 => 16 | .ashr32 => 17
  | .udiv64 => 18 | .urem64 => 19 | .sdiv64 => 20 | .srem64 => 21
  | .udiv32 => 22 | .urem32 => 23 | .sdiv32 => 24 | .srem32 => 25
  | .clz64 => 26  | .ctz64 => 27  | .popcnt64 => 28
  | .clz32 => 29  | .ctz32 => 30  | .popcnt32 => 31
  | .bswap64 => 32 | .bswap32 => 33 | .bswap16 => 34
  | .zext8 => 35  | .zext16 => 36 | .zext32 => 37
  | .blsr64 => 41
  | .sext8 => 38  | .sext16 => 39 | .sext32 => 40

@[inline] def ofCode? : UInt8 → Option AluOp
  | 0 => some .add64   | 1 => some .sub64   | 2 => some .and64   | 3 => some .or64    | 4 => some .xor64
  | 5 => some .mul64   | 6 => some .shl64   | 7 => some .lshr64  | 8 => some .ashr64
  | 9 => some .add32   | 10 => some .sub32  | 11 => some .and32  | 12 => some .or32   | 13 => some .xor32
  | 14 => some .mul32  | 15 => some .shl32  | 16 => some .lshr32 | 17 => some .ashr32
  | 18 => some .udiv64 | 19 => some .urem64 | 20 => some .sdiv64 | 21 => some .srem64
  | 22 => some .udiv32 | 23 => some .urem32 | 24 => some .sdiv32 | 25 => some .srem32
  | 26 => some .clz64  | 27 => some .ctz64  | 28 => some .popcnt64
  | 29 => some .clz32  | 30 => some .ctz32  | 31 => some .popcnt32
  | 32 => some .bswap64 | 33 => some .bswap32 | 34 => some .bswap16
  | 35 => some .zext8  | 36 => some .zext16 | 37 => some .zext32
  | 41 => some .blsr64
  | 38 => some .sext8  | 39 => some .sext16 | 40 => some .sext32
  | _ => none

theorem ofCode_code (op : AluOp) : ofCode? op.code = some op := by
  cases op <;> rfl

end AluOp

/-- 128-bit wide carry / borrow / double-width multiply operations producing `(dstLo, dstHi)`. -/
inductive WideOp where
  | addCarry64
  | subBorrow64
  | umulWide64
  | smulWide64
  deriving DecidableEq, Repr, Inhabited

namespace WideOp

@[inline] def code : WideOp → UInt8
  | .addCarry64  => 0
  | .subBorrow64 => 1
  | .umulWide64  => 2
  | .smulWide64  => 3

@[inline] def ofCode? : UInt8 → Option WideOp
  | 0 => some .addCarry64
  | 1 => some .subBorrow64
  | 2 => some .umulWide64
  | 3 => some .smulWide64
  | _ => none

theorem ofCode_code (op : WideOp) : ofCode? op.code = some op := by
  cases op <;> rfl

end WideOp

/-- Integer comparison predicates. -/
inductive CmpCond where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr, Inhabited

namespace CmpCond

@[inline] def code : CmpCond → UInt8
  | .eq => 0 | .ne => 1 | .ult => 2 | .ule => 3 | .ugt => 4
  | .uge => 5 | .slt => 6 | .sle => 7 | .sgt => 8 | .sge => 9

@[inline] def ofCode? : UInt8 → Option CmpCond
  | 0 => some .eq  | 1 => some .ne  | 2 => some .ult | 3 => some .ule | 4 => some .ugt
  | 5 => some .uge | 6 => some .slt | 7 => some .sle | 8 => some .sgt | 9 => some .sge
  | _ => none

theorem ofCode_code (c : CmpCond) : ofCode? c.code = some c := by
  cases c <;> rfl

end CmpCond

/-- Memory access byte width (`1, 2, 4, 8, 16` bytes). -/
inductive MemWidth where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr, Inhabited

namespace MemWidth

@[inline] def bytes : MemWidth → Nat
  | .w8   => 1
  | .w16  => 2
  | .w32  => 4
  | .w64  => 8
  | .w128 => 16

theorem bytes_le_16 (w : MemWidth) : w.bytes ≤ 16 := by
  cases w <;> decide

@[inline] def code : MemWidth → UInt8
  | .w8   => 0
  | .w16  => 1
  | .w32  => 2
  | .w64  => 3
  | .w128 => 4

@[inline] def ofCode? : UInt8 → Option MemWidth
  | 0 => some .w8
  | 1 => some .w16
  | 2 => some .w32
  | 3 => some .w64
  | 4 => some .w128
  | _ => none

theorem ofCode_code (w : MemWidth) : ofCode? w.code = some w := by
  cases w <;> rfl

end MemWidth

inductive MemOrder where
  | relaxed | acquire | release | acqRel | seqCst
  deriving DecidableEq, Repr, Inhabited

namespace MemOrder

def code : MemOrder → UInt8
  | .relaxed => 0
  | .acquire => 1
  | .release => 2
  | .acqRel => 3
  | .seqCst => 4

def ofCode? : UInt8 → Option MemOrder
  | 0 => some .relaxed
  | 1 => some .acquire
  | 2 => some .release
  | 3 => some .acqRel
  | 4 => some .seqCst
  | _ => none

@[simp] theorem ofCode_code (v : MemOrder) : ofCode? v.code = some v := by cases v <;> rfl

end MemOrder

inductive AtomicRmwOp where
  | add64 | sub64 | and64 | or64 | xor64 | xchg64
  deriving DecidableEq, Repr, Inhabited

namespace AtomicRmwOp

def code : AtomicRmwOp → UInt8
  | .add64 => 0
  | .sub64 => 1
  | .and64 => 2
  | .or64 => 3
  | .xor64 => 4
  | .xchg64 => 5

def ofCode? : UInt8 → Option AtomicRmwOp
  | 0 => some .add64
  | 1 => some .sub64
  | 2 => some .and64
  | 3 => some .or64
  | 4 => some .xor64
  | 5 => some .xchg64
  | _ => none

@[simp] theorem ofCode_code (v : AtomicRmwOp) : ofCode? v.code = some v := by cases v <;> rfl

end AtomicRmwOp

def AtomicRmwOp.apply (op : AtomicRmwOp) (x y : UInt64) : UInt64 :=
  match op with
  | .add64 => x + y
  | .sub64 => x - y
  | .and64 => x &&& y
  | .or64 => x ||| y
  | .xor64 => x ^^^ y
  | .xchg64 => y

/-- One 16-byte operation or block terminator slot in `SinterSSA`. -/
inductive SinterSlot where
  | const64    (ty : ValTy) (dst : VReg) (imm : UInt64)
  | mov        (ty : ValTy) (dst src : VReg)
  | alu        (op : AluOp) (dst src1 src2 : VReg)
  | aluImm     (op : AluOp) (dst src1 : VReg) (imm32 : UInt32)
  | wide       (op : WideOp) (dstLo dstHi src1 src2 src3 : VReg)
  | cmp        (cc : CmpCond) (is32 : Bool) (dst src1 src2 : VReg)
  | select     (ty : ValTy) (dst cond vTrue vFalse : VReg)
  | sliceLoad  (w : MemWidth) (zext : Bool) (dst : VReg) (viewId : UInt16) (idx tok : VReg) (disp : UInt32)
  | sliceStore (w : MemWidth) (tokOut : VReg) (viewId : UInt16) (idx valReg tokIn : VReg) (disp : UInt32)
  /-- Atomic read-modify-write on the naturally aligned first word of a view. -/
  | atomicOr64 (tokOut : VReg) (viewId : UInt16) (valReg tokIn : VReg)
  | atomicLoad64 (dst tokOut : VReg) (order : MemOrder) (viewId : UInt16) (idxReg tokIn : VReg) (disp : UInt32)
  | atomicStore64 (tokOut : VReg) (order : MemOrder) (viewId : UInt16) (idxReg valReg tokIn : VReg) (disp : UInt32)
  | atomicCas64 (oldDst tokOut : VReg) (order : MemOrder) (viewId : UInt16) (idxReg expectedReg desiredReg tokIn : VReg) (disp : UInt32)
  | atomicRmw64 (op : AtomicRmwOp) (oldDst tokOut : VReg) (order : MemOrder) (viewId : UInt16) (idxReg valReg tokIn : VReg) (disp : UInt32)
  | atomicFence (tokOut : VReg) (order : MemOrder) (tokIn : VReg)
  | viewLen    (dst : VReg) (viewId : UInt16) (tok : VReg)
  | observePt  (obsId : UInt32) (tok : VReg)
  | call       (retTy : ValTy) (dst tokOut calleeId argsOff : UInt16) (argsCnt : UInt8) (tokIn : VReg)
  | fpSimd     (opCode : UInt8) (dst src1 src2 src3 : VReg) (imm32 : UInt32)
  | shapeGuard (dstGuard obj tok : VReg) (shapeId : UInt32)
  | shapeLoad  (dst obj guardReg tok : VReg) (slotIdx : UInt32)
  | shapeStore (tokOut obj valReg guardReg tokIn : VReg) (slotIdx : UInt32)
  | br         (targetBlk argsOff : UInt16) (argsCnt : UInt8) (tokIn : VReg)
  | brCond     (cond trueBlk tArgsOff : UInt16) (tArgsCnt : UInt8) (falseBlk fArgsOff : UInt16) (fArgsCnt : UInt8) (tokIn : VReg)
  /-- Unsigned word index into a slab of block IDs. All edges carry only the token. -/
  | brTable    (index : VReg) (off count fallback : UInt16) (tokIn : VReg)
  | tailCall   (calleeId argsOff : UInt16) (argsCnt : UInt8) (tokIn : VReg)
  | ret        (retTy : ValTy) (valReg tokIn : VReg)
  | trap       (trapCode : UInt32)
  deriving DecidableEq, Repr, Inhabited

namespace SinterSlot

@[inline] def isTerminator : SinterSlot → Bool
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => true
  | _ => false

/-! ## 16-Byte Little-Endian Word Packing (`(w0, w1) : UInt64 × UInt64`) -/

@[inline] def packW0 (tag sub : UInt8) (a b c : UInt16) : UInt64 :=
  tag.toUInt64 |||
  (sub.toUInt64 <<< 8) |||
  (a.toUInt64 <<< 16) |||
  (b.toUInt64 <<< 32) |||
  (c.toUInt64 <<< 48)

@[inline] def packW1 (d e : UInt16) (imm32 : UInt32) : UInt64 :=
  d.toUInt64 |||
  (e.toUInt64 <<< 16) |||
  (imm32.toUInt64 <<< 32)

@[inline] def unpackTag (w0 : UInt64) : UInt8 := (w0 &&& 0xFF).toUInt8
@[inline] def unpackSub (w0 : UInt64) : UInt8 := ((w0 >>> 8) &&& 0xFF).toUInt8
@[inline] def unpackA   (w0 : UInt64) : UInt16 := ((w0 >>> 16) &&& 0xFFFF).toUInt16
@[inline] def unpackB   (w0 : UInt64) : UInt16 := ((w0 >>> 32) &&& 0xFFFF).toUInt16
@[inline] def unpackC   (w0 : UInt64) : UInt16 := ((w0 >>> 48) &&& 0xFFFF).toUInt16

@[inline] def unpackD     (w1 : UInt64) : UInt16 := (w1 &&& 0xFFFF).toUInt16
@[inline] def unpackE     (w1 : UInt64) : UInt16 := ((w1 >>> 16) &&& 0xFFFF).toUInt16
@[inline] def unpackImm32 (w1 : UInt64) : UInt32 := (w1 >>> 32).toUInt32

private theorem unpack_packW0 (tag sub : UInt8) (a b c : UInt16) :
    unpackTag (packW0 tag sub a b c) = tag ∧
    unpackSub (packW0 tag sub a b c) = sub ∧
    unpackA (packW0 tag sub a b c) = a ∧
    unpackB (packW0 tag sub a b c) = b ∧
    unpackC (packW0 tag sub a b c) = c := by
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have ht := tag.toNat_lt
  have hs := sub.toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hw0 : (packW0 tag sub a b c).toNat =
      tag.toNat + sub.toNat * 256 + a.toNat * 65536 + b.toNat * 4294967296 + c.toNat * 281474976710656 := by
    unfold packW0
    simp only [UInt64.toNat_or, hshl, UInt8.toNat_toUInt64, UInt16.toNat_toUInt64]
    rw [show (8 : UInt64).toNat % 64 = 8 from rfl,
        show (16 : UInt64).toNat % 64 = 16 from rfl,
        show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (48 : UInt64).toNat % 64 = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : sub.toNat * 2 ^ 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.toNat * 2 ^ 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 48 < 2 ^ 64)]
    have h1 : tag.toNat ||| sub.toNat * 2 ^ 8 = tag.toNat + sub.toNat * 2 ^ 8 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (tag.toNat + sub.toNat * 2 ^ 8) ||| a.toNat * 2 ^ 16 =
        tag.toNat + sub.toNat * 2 ^ 8 + a.toNat * 2 ^ 16 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h3 : (tag.toNat + sub.toNat * 2 ^ 8 + a.toNat * 2 ^ 16) ||| b.toNat * 2 ^ 32 =
        tag.toNat + sub.toNat * 2 ^ 8 + a.toNat * 2 ^ 16 + b.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h4 : (tag.toNat + sub.toNat * 2 ^ 8 + a.toNat * 2 ^ 16 + b.toNat * 2 ^ 32) ||| c.toNat * 2 ^ 48 =
        tag.toNat + sub.toNat * 2 ^ 8 + a.toNat * 2 ^ 16 + b.toNat * 2 ^ 32 + c.toNat * 2 ^ 48 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2, h3, h4]
  have hmask8 (x : Nat) : x &&& 255 = x % 256 := by
    change x &&& (2 ^ 8 - 1) = x % 2 ^ 8
    exact Nat.and_two_pow_sub_one_eq_mod x 8
  have hmask16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod x 16
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    unfold unpackTag
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, hw0, show (0xFF : UInt64).toNat = 255 from rfl, hmask8]
    omega
  · apply UInt8.toNat_inj.mp
    unfold unpackSub
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, hshr, show (8 : UInt64).toNat % 64 = 8 from rfl, hw0,
        show (0xFF : UInt64).toNat = 255 from rfl, hmask8]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackA
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (16 : UInt64).toNat % 64 = 16 from rfl, hw0,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackB
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hw0,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackC
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (48 : UInt64).toNat % 64 = 48 from rfl, hw0,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega

private theorem unpack_packW1 (d e : UInt16) (imm32 : UInt32) :
    unpackD (packW1 d e imm32) = d ∧
    unpackE (packW1 d e imm32) = e ∧
    unpackImm32 (packW1 d e imm32) = imm32 := by
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hd := d.toNat_lt
  have he := e.toNat_lt
  have hi := imm32.toNat_lt
  have hw1 : (packW1 d e imm32).toNat = d.toNat + e.toNat * 65536 + imm32.toNat * 4294967296 := by
    unfold packW1
    simp only [UInt64.toNat_or, hshl, UInt16.toNat_toUInt64, UInt32.toNat_toUInt64]
    rw [show (16 : UInt64).toNat % 64 = 16 from rfl,
        show (32 : UInt64).toNat % 64 = 32 from rfl,
        Nat.mod_eq_of_lt (by omega : e.toNat * 2 ^ 16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : imm32.toNat * 2 ^ 32 < 2 ^ 64)]
    have h1 : d.toNat ||| e.toNat * 2 ^ 16 = d.toNat + e.toNat * 2 ^ 16 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (d.toNat + e.toNat * 2 ^ 16) ||| imm32.toNat * 2 ^ 32 =
        d.toNat + e.toNat * 2 ^ 16 + imm32.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2]
  have hmask16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod x 16
  refine ⟨?_, ?_, ?_⟩
  · apply UInt16.toNat_inj.mp
    unfold unpackD
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hw1, show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackE
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (16 : UInt64).toNat % 64 = 16 from rfl, hw1,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega
  · apply UInt32.toNat_inj.mp
    unfold unpackImm32
    rw [UInt64.toNat_toUInt32, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hw1]
    omega

/-- CAS and returning RMW need more than five 16-bit operands. Their extra
    fields live at the same PC in a table omitted for ordinary functions. -/
def encodeExt : SinterSlot → UInt64
  | .atomicCas64 _ _ _ _ _ _ y t _ => packW1 y t 0
  | .atomicRmw64 op _ _ _ _ _ _ t _ => packW0 op.code 0 t 0 0
  | .brTable .. => 0
  | _ => 0

def extensions (slots : Array SinterSlot) : Array UInt64 :=
  if slots.toList.any (fun s => match s with | .atomicCas64 .. | .atomicRmw64 .. => true | _ => false)
  then ⟨slots.toList.map encodeExt⟩ else #[]

/-- Encode the fixed 16-byte core of a slot. -/
def encodeSlot : SinterSlot → UInt64 × UInt64
  | .const64 ty dst imm =>
    (packW0 1 ty.code dst 0 0, imm)
  | .mov ty dst src =>
    (packW0 2 ty.code dst src 0, 0)
  | .alu op dst src1 src2 =>
    (packW0 3 op.code dst src1 src2, 0)
  | .aluImm op dst src1 imm32 =>
    (packW0 4 op.code dst src1 0, packW1 0 0 imm32)
  | .wide op dstLo dstHi src1 src2 src3 =>
    (packW0 5 op.code dstLo dstHi src1, packW1 src2 src3 0)
  | .cmp cc is32 dst src1 src2 =>
    (packW0 6 (cc.code + if is32 then 16 else 0) dst src1 src2, 0)
  | .select ty dst cond vTrue vFalse =>
    (packW0 7 ty.code dst cond vTrue, packW1 vFalse 0 0)
  | .sliceLoad w zext dst viewId idx tok disp =>
    (packW0 8 (w.code + if zext then 16 else 0) dst viewId idx, packW1 tok 0 disp)
  | .sliceStore w tokOut viewId idx valReg tokIn disp =>
    (packW0 9 w.code tokOut viewId idx, packW1 valReg tokIn disp)
  | .atomicOr64 tokOut vid val tokIn =>
    (packW0 17 0 tokOut vid val, packW1 tokIn 0 0)
  | .atomicLoad64 r t o v i k d => (packW0 25 o.code r t v, packW1 i k d)
  | .atomicStore64 t o v i x k d => (packW0 26 o.code t v i, packW1 x k d)
  | .atomicCas64 r t o v i x _ _ d => (packW0 27 o.code r t v, packW1 i x d)
  | .atomicRmw64 _ r t o v i x _ d => (packW0 28 o.code r t v, packW1 i x d)
  | .atomicFence t o k => (packW0 29 o.code t k 0, 0)
  | .viewLen dst viewId tok =>
    (packW0 10 0 dst viewId tok, 0)
  | .observePt obsId tok =>
    (packW0 11 0 tok 0 0, packW1 0 0 obsId)
  | .call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
    (packW0 12 retTy.code dst tokOut calleeId, packW1 argsOff tokIn argsCnt.toUInt32)
  | .fpSimd opCode dst src1 src2 src3 imm32 =>
    (packW0 13 opCode dst src1 src2, packW1 src3 0 imm32)
  | .shapeGuard dstGuard obj tok shapeId =>
    (packW0 14 0 dstGuard obj tok, packW1 0 0 shapeId)
  | .shapeLoad dst obj guardReg tok slotIdx =>
    (packW0 15 0 dst obj guardReg, packW1 tok 0 slotIdx)
  | .shapeStore tokOut obj valReg guardReg tokIn slotIdx =>
    (packW0 16 0 tokOut obj valReg, packW1 guardReg tokIn slotIdx)
  | .br targetBlk argsOff argsCnt tokIn =>
    (packW0 20 argsCnt targetBlk argsOff tokIn, 0)
  | .brCond cond trueBlk tArgsOff tArgsCnt falseBlk fArgsOff fArgsCnt tokIn =>
    (packW0 21 tArgsCnt cond trueBlk tArgsOff,
     packW1 falseBlk fArgsOff (fArgsCnt.toUInt32 + tokIn.toUInt32 * 65536))
  | .brTable index off count fallback tok =>
    (packW0 30 0 index off count, packW1 fallback tok 0)
  | .tailCall calleeId argsOff argsCnt tokIn =>
    (packW0 22 argsCnt calleeId argsOff tokIn, 0)
  | .ret retTy valReg tokIn =>
    (packW0 23 retTy.code valReg tokIn 0, 0)
  | .trap trapCode =>
    (packW0 24 0 0 0 0, packW1 0 0 trapCode)

/-- Decode a 16-byte `(w0, w1 : UInt64)` pair from `opsSlab` into a `SinterSlot`. -/
def decodeSlot (w0 w1 : UInt64) (ext : UInt64 := 0) : Option SinterSlot :=
  let tag := unpackTag w0
  let sub := unpackSub w0
  let a   := unpackA w0
  let b   := unpackB w0
  let c   := unpackC w0
  let d   := unpackD w1
  let e   := unpackE w1
  let imm := unpackImm32 w1
  match tag with
  | 1 => (ValTy.ofCode? sub).map fun ty => .const64 ty a w1
  | 2 => (ValTy.ofCode? sub).map fun ty => .mov ty a b
  | 3 => (AluOp.ofCode? sub).map fun op => .alu op a b c
  | 4 => (AluOp.ofCode? sub).map fun op => .aluImm op a b imm
  | 5 => (WideOp.ofCode? sub).map fun op => .wide op a b c d e
  | 6 =>
    let is32 := decide (16 ≤ sub)
    let base := if is32 then sub - 16 else sub
    (CmpCond.ofCode? base).map fun cc => .cmp cc is32 a b c
  | 7 => (ValTy.ofCode? sub).map fun ty => .select ty a b c d
  | 8 =>
    let zext := decide (16 ≤ sub)
    let base := if zext then sub - 16 else sub
    (MemWidth.ofCode? base).map fun w => .sliceLoad w zext a b c d imm
  | 9 => (MemWidth.ofCode? sub).map fun w => .sliceStore w a b c d e imm
  | 10 => some (.viewLen a b c)
  | 11 => some (.observePt imm a)
  | 12 =>
    if imm < 256 then
      (ValTy.ofCode? sub).map fun ty => .call ty a b c d imm.toUInt8 e
    else none
  | 13 => some (.fpSimd sub a b c d imm)
  | 14 => some (.shapeGuard a b c imm)
  | 15 => some (.shapeLoad a b c d imm)
  | 16 => some (.shapeStore a b c d e imm)
  | 17 => some (.atomicOr64 a b c d)
  | 20 => some (.br a b sub c)
  | 21 =>
    let fCnt := imm &&& 0xFFFF
    let tok  := (imm >>> 16).toUInt16
    if fCnt < 256 then
      some (.brCond a b c sub d e fCnt.toUInt8 tok)
    else none
  | 22 => some (.tailCall a b sub c)
  | 23 => (ValTy.ofCode? sub).map fun ty => .ret ty a b
  | 24 => some (.trap imm)
  | 25 => (MemOrder.ofCode? sub).map fun o => .atomicLoad64 a b o c d e imm
  | 26 => (MemOrder.ofCode? sub).map fun o => .atomicStore64 a o b c d e imm
  | 27 => (MemOrder.ofCode? sub).map fun o => .atomicCas64 a b o c d e (unpackD ext) (unpackE ext) imm
  | 28 => do
    let op ← AtomicRmwOp.ofCode? (unpackTag ext)
    return .atomicRmw64 op a b (← MemOrder.ofCode? sub) c d e (unpackA ext) imm
  | 29 => (MemOrder.ofCode? sub).map fun o => .atomicFence a o b
  | 30 => some (.brTable a b c d e)
  | _  => none

/-- Exact round-trip bijection for the `SinterSSA` slab codec. -/
theorem decodeSlot_encodeSlot (s : SinterSlot) :
    decodeSlot (encodeSlot s).1 (encodeSlot s).2 (encodeExt s) = some s := by
  cases s with
  | const64 ty dst imm =>
    obtain ⟨h1, h2, h3, _, _⟩ := unpack_packW0 1 ty.code dst 0 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, ValTy.ofCode_code]
  | mov ty dst src =>
    obtain ⟨h1, h2, h3, h4, _⟩ := unpack_packW0 2 ty.code dst src 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, ValTy.ofCode_code]
  | alu op dst s1 s2 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 3 op.code dst s1 s2
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, AluOp.ofCode_code]
  | aluImm op dst s1 imm32 =>
    obtain ⟨h1, h2, h3, h4, _⟩ := unpack_packW0 4 op.code dst s1 0
    obtain ⟨_, _, hi⟩ := unpack_packW1 0 0 imm32
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, hi, AluOp.ofCode_code]
  | wide op dLo dHi s1 s2 s3 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 5 op.code dLo dHi s1
    obtain ⟨hd, he, _⟩ := unpack_packW1 s2 s3 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, he, WideOp.ofCode_code]
  | cmp cc is32 dst s1 s2 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 6 (cc.code + if is32 then 16 else 0) dst s1 s2
    simp only [encodeSlot, decodeSlot, h1, h2, h3, h4, h5]
    cases cc <;> cases is32 <;> rfl
  | select ty dst cond vt vf =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 7 ty.code dst cond vt
    obtain ⟨hd, _, _⟩ := unpack_packW1 vf 0 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, ValTy.ofCode_code]
  | sliceLoad w zext dst vid idx tok disp =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 8 (w.code + if zext then 16 else 0) dst vid idx
    obtain ⟨hd, _, hi⟩ := unpack_packW1 tok 0 disp
    simp only [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, hi]
    cases w <;> cases zext <;> rfl
  | sliceStore w tokOut vid idx valReg tokIn disp =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 9 w.code tokOut vid idx
    obtain ⟨hd, he, hi⟩ := unpack_packW1 valReg tokIn disp
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi, MemWidth.ofCode_code]
  | atomicOr64 tokOut vid val tokIn =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 17 0 tokOut vid val
    obtain ⟨hd, _, _⟩ := unpack_packW1 tokIn 0 0
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5, hd]
  | atomicLoad64 r t o v i k d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 25 o.code r t v
    obtain ⟨hd, he, hi⟩ := unpack_packW1 i k d
    simp [encodeSlot, encodeExt, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi]
  | atomicStore64 t o v i x k d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 26 o.code t v i
    obtain ⟨hd, he, hi⟩ := unpack_packW1 x k d
    simp [encodeSlot, encodeExt, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi]
  | atomicCas64 r t o v i x y k d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 27 o.code r t v
    obtain ⟨hd, he, hi⟩ := unpack_packW1 i x d
    obtain ⟨hy, hk, _⟩ := unpack_packW1 y k 0
    simp [encodeSlot, encodeExt, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi, hy, hk]
  | atomicRmw64 op r t o v i x k d =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 28 o.code r t v
    obtain ⟨hd, he, hi⟩ := unpack_packW1 i x d
    obtain ⟨hy, _, hk, _, _⟩ := unpack_packW0 op.code 0 k 0 0
    simp [encodeSlot, encodeExt, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi, hy, hk]
  | atomicFence t o k =>
    obtain ⟨h1, h2, h3, h4, _⟩ := unpack_packW0 29 o.code t k 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4]
  | viewLen dst vid tok =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 10 0 dst vid tok
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5]
  | observePt obsId tok =>
    obtain ⟨h1, _, h3, _, _⟩ := unpack_packW0 11 0 tok 0 0
    obtain ⟨_, _, hi⟩ := unpack_packW1 0 0 obsId
    simp [encodeSlot, decodeSlot, h1, h3, hi]
  | call retTy dst tokOut callee argsOff argsCnt tokIn =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 12 retTy.code dst tokOut callee
    obtain ⟨hd, he, hi⟩ := unpack_packW1 argsOff tokIn argsCnt.toUInt32
    have hlt : argsCnt.toUInt32 < 256 := by
      rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]
      exact argsCnt.toNat_lt
    have hcast : argsCnt.toUInt32.toUInt8 = argsCnt := by
      apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt argsCnt.toNat_lt]
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi, hlt, hcast, ValTy.ofCode_code]
  | fpSimd opCode dst s1 s2 s3 imm32 =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 13 opCode dst s1 s2
    obtain ⟨hd, _, hi⟩ := unpack_packW1 s3 0 imm32
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, hi]
  | shapeGuard dg obj tok sid =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 14 0 dg obj tok
    obtain ⟨_, _, hi⟩ := unpack_packW1 0 0 sid
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5, hi]
  | shapeLoad dst obj gr tok sidx =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 15 0 dst obj gr
    obtain ⟨hd, _, hi⟩ := unpack_packW1 tok 0 sidx
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5, hd, hi]
  | shapeStore tokOut obj vr gr tokIn sidx =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 16 0 tokOut obj vr
    obtain ⟨hd, he, hi⟩ := unpack_packW1 gr tokIn sidx
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5, hd, he, hi]
  | br tgt aOff aCnt tokIn =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 20 aCnt tgt aOff tokIn
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5]
  | brCond cond tb tOff tCnt fb fOff fCnt tokIn =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 21 tCnt cond tb tOff
    obtain ⟨hd, he, hi⟩ := unpack_packW1 fb fOff (fCnt.toUInt32 + tokIn.toUInt32 * 65536)
    have hf := fCnt.toNat_lt
    have ht := tokIn.toNat_lt
    have himmNat : (fCnt.toUInt32 + tokIn.toUInt32 * 65536).toNat = fCnt.toNat + tokIn.toNat * 65536 := by
      rw [UInt32.toNat_add, UInt32.toNat_mul, UInt8.toNat_toUInt32, UInt16.toNat_toUInt32,
          show (65536 : UInt32).toNat = 65536 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmask16 : ((fCnt.toUInt32 + tokIn.toUInt32 * 65536) &&& 0xFFFF) = fCnt.toUInt32 := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, himmNat, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toUInt32]
      omega
    have hshr16 : ((fCnt.toUInt32 + tokIn.toUInt32 * 65536) >>> 16).toUInt16 = tokIn := by
      apply UInt16.toNat_inj.mp
      rw [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl,
          Nat.shiftRight_eq_div_pow, himmNat]
      omega
    have hlt : fCnt.toUInt32 < 256 := by
      rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; exact hf
    have hcast : fCnt.toUInt32.toUInt8 = fCnt := by
      apply UInt8.toNat_inj.mp
      rw [UInt32.toNat_toUInt8, UInt8.toNat_toUInt32, Nat.mod_eq_of_lt hf]
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5, hd, he, hi, hmask16, hshr16, hlt, hcast]
  | brTable index off count fallback tok =>
    obtain ⟨h1, _, h3, h4, h5⟩ := unpack_packW0 30 0 index off count
    obtain ⟨hd, he, _⟩ := unpack_packW1 fallback tok 0
    simp [encodeSlot, decodeSlot, h1, h3, h4, h5, hd, he]
  | tailCall callee aOff aCnt tokIn =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := unpack_packW0 22 aCnt callee aOff tokIn
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, h5]
  | ret retTy valReg tokIn =>
    obtain ⟨h1, h2, h3, h4, _⟩ := unpack_packW0 23 retTy.code valReg tokIn 0
    simp [encodeSlot, decodeSlot, h1, h2, h3, h4, ValTy.ofCode_code]
  | trap code =>
    obtain ⟨h1, _, _, _, _⟩ := unpack_packW0 24 0 0 0 0
    obtain ⟨_, _, hi⟩ := unpack_packW1 0 0 code
    simp [encodeSlot, decodeSlot, h1, hi]

end SinterSlot

/-! ## Basic Blocks, Procedures, and Flat `ByteArray` Slab Modules -/

/-- Basic-block header over a `SinterFunc`'s flat `opsSlab` and `argsSlab`.
    Every block carries its value parameters `paramsOff..paramsOff+paramsCnt` plus its explicit
    `WireQty.one` linear arena/heap state token parameter `tokParam`. -/
structure SinterBlock where
  startOp   : UInt32
  endOp     : UInt32
  paramsOff : UInt16
  paramsCnt : UInt8
  tokParam  : VReg
  deriving DecidableEq, Repr, Inhabited

/-- Side-table location of a canonical `SinterSSA` virtual register at an `ObservePt`. -/
inductive PhysLoc where
  | gpr       (regIdx : UInt8)
  | simd      (regIdx : UInt8)
  | stackSlot (frameDisp : Int32)
  | constVal  (bits : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Coarse bounded-slack observation descriptor (`< 15 µs` roll-forward slack). -/
structure ObserveEntry where
  obsId     : UInt32
  blockId   : UInt16
  opIdx     : UInt32
  nativeOff : UInt32
  liveMap   : Array (VReg × PhysLoc)
  deriving DecidableEq, Repr, Inhabited

namespace SinterFunc

/-- Linear $O(N)$ streaming decoder over `opsSlab` (`16 B` per `SinterSlot`, zero random `ByteArray.get!` walks). -/
def decodeSlotsStream (ext : Array UInt64) : Nat → List UInt8 → Nat → Option (List SinterSlot)
  | 0, [], _ => some []
  | 0, _ :: _, _ => none
  | n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
           c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest, pc =>
    let w0 : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    let w1 : UInt64 :=
      c0.toUInt64 ||| (c1.toUInt64 <<< 8) ||| (c2.toUInt64 <<< 16) ||| (c3.toUInt64 <<< 24) |||
      (c4.toUInt64 <<< 32) ||| (c5.toUInt64 <<< 40) ||| (c6.toUInt64 <<< 48) ||| (c7.toUInt64 <<< 56)
    match SinterSlot.decodeSlot w0 w1 (ext[pc]?.getD 0), decodeSlotsStream ext n rest (pc+1) with
    | some sl, some tail => some (sl :: tail)
    | _, _ => none
  | _ + 1, _, _ => none

def prependWord (w : UInt64) (tail : List UInt8) : List UInt8 :=
  w.toUInt8 ::
   (w >>> 8).toUInt8 ::
   (w >>> 16).toUInt8 ::
   (w >>> 24).toUInt8 ::
   (w >>> 32).toUInt8 ::
   (w >>> 40).toUInt8 ::
   (w >>> 48).toUInt8 ::
   (w >>> 56).toUInt8 :: tail

def encodeOps (slots : List SinterSlot) : ByteArray :=
  ⟨⟨slots.foldr (init := []) fun s tail =>
    let (w0, w1) := SinterSlot.encodeSlot s
    prependWord w0 (prependWord w1 tail)⟩⟩

/-- A successful decode need not use canonical padding. Relocation
    may rebuild a whole body only when the *bytes* also round-trip. -/
private def inspectSlots (n : UInt32) (b : ByteArray) (ext : Array UInt64) :=
  (decodeSlotsStream ext n.toNat b.data.toList 0).map fun xs => (xs, encodeOps xs == b)

/-- A suspended computation with a unique possible answer. A builder
    can supply its input slots together with a round-trip proof. Updating
    any of the three inputs invalidates the witness at the type level. -/
structure Decode (n : UInt32) (bytes : ByteArray) (ext : Array UInt64) where
  read : Unit → Option (List SinterSlot × Bool)
  exact_read : read () = inspectSlots n bytes ext

def Decode.raw {n : UInt32} {b : ByteArray} {ext : Array UInt64} : Decode n b ext :=
  ⟨fun _ => inspectSlots n b ext, rfl⟩

instance {n : UInt32} {b : ByteArray} {ext : Array UInt64} : Inhabited (Decode n b ext) := ⟨.raw⟩

instance {n : UInt32} {b : ByteArray} {ext : Array UInt64} : Subsingleton (Decode n b ext) where
  allEq := by
    rintro ⟨f,h⟩ ⟨g,k⟩
    have e : f = g := funext fun () => h.trans k.symm
    subst g
    rfl

end SinterFunc

inductive TailIndex (α : Type) where
  | leaf (xs : List α)
  | fork (pivot : Nat) (l r : TailIndex α)
  deriving Inhabited

namespace TailIndex
variable {α : Type}

/-- The second projection threads the unconsumed suffix through the
    construction. Each leaf shares its tail with the input. -/
private def build : Nat → Nat → List α → TailIndex α × List α
  | 0, n, xs => (.leaf xs, xs.drop n)
  | k+1, n, xs =>
    if n ≤ 1 then (.leaf xs, xs.drop n) else
    let mid := n / 2
    let (l, ys) := build k mid xs
    let (r, zs) := build k (n - mid) ys
    (.fork mid l r, zs)

def ofList (xs : List α) := (build xs.length xs.length xs).1

def suffix : TailIndex α → Nat → List α
  | .leaf xs, i => xs.drop i
  | .fork mid l r, i => if i < mid then l.suffix i else r.suffix (i-mid)

def get? (t : TailIndex α) (i : Nat) := (t.suffix i).head?

private theorem build_spec (k n : Nat) (xs : List α) :
    (build k n xs).2 = xs.drop n ∧ ∀ i, (build k n xs).1.suffix i = xs.drop i := by
  induction k generalizing n xs with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ k ih =>
    rw [build]
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · simp only [(ih _ _).1, List.drop_drop, Nat.add_sub_of_le (Nat.div_le_self n 2),
        true_and, suffix, (ih _ _).2]
      intro i
      split
      · rfl
      · rw [Nat.add_sub_of_le (by omega)]

@[simp] theorem suffix_ofList (xs : List α) (i : Nat) :
    (ofList xs).suffix i = xs.drop i := (build_spec _ _ _).2 i

@[simp] theorem get?_ofList (xs : List α) (i : Nat) :
    (ofList xs).get? i = xs[i]? := by simp [get?]

end TailIndex

/-- A callable `SinterSSA` procedure (`λ`) backed by flat `16 B`-per-op `opsSlab : ByteArray`
    and `2 B`-per-reg `argsSlab : ByteArray`. -/
structure SinterFunc where
  name      : String
  numRegs   : UInt16
  arity     : UInt8
  retTy     : ValTy
  numOps    : UInt32
  opsSlab   : ByteArray
  opExt     : Array UInt64 := #[]
  argsSlab  : ByteArray
  blocks    : Array SinterBlock
  regTypes  : Array ValTy
  decoded   : SinterFunc.Decode numOps opsSlab opExt := .raw
  deriving Inhabited

namespace SinterFunc

/-- Read the 16-byte `SinterSlot` at index `i` directly from `opsSlab`. -/
@[inline] def getSlot? (fn : SinterFunc) (i : Nat) : Option SinterSlot :=
  if i < fn.numOps.toNat ∧ 16 * (i + 1) ≤ fn.opsSlab.size then
    SinterSlot.decodeSlot (baReadU64LE fn.opsSlab (16 * i)) (baReadU64LE fn.opsSlab (16 * i + 8)) (fn.opExt[i]?.getD 0)
  else
    none

/-- Read only the requested argument window. The stream decoder below
    still handles malformed input, including an odd trailing byte. -/
def decodeArgsStream : Nat → List UInt8 → Option (List VReg)
  | 0, _ => some []
  | n + 1, b0 :: b1 :: rest =>
    match decodeArgsStream n rest with
    | some tail => some ((b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: tail)
    | none => none
  | _ + 1, _ => none

/-- Read `cnt` `VReg` arguments starting at index `off` in `argsSlab` (`2 B` per `VReg`). -/
def getArgsList (fn : SinterFunc) (off : UInt16) (cnt : UInt8) : Option (List VReg) :=
  let start := off.toNat
  let n := cnt.toNat
  if 2 * (start + n) ≤ fn.argsSlab.size then
    decodeArgsStream n (fn.argsSlab.data.toList.drop (2 * start))
  else
    none

private theorem decodeArgs_take (n : Nat) (bs : List UInt8) :
    decodeArgsStream n (bs.take (2*n)) = decodeArgsStream n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    match bs with
    | [] | [_] => rfl
    | a :: b :: rest =>
      simp only [List.take_succ_cons, decodeArgsStream, ih]

/-- Extraction is proportional to the arity at runtime. The kernel can
    keep reducing the simple list specification for concrete witnesses. -/
def getArgsWindow (fn : SinterFunc) (off : UInt16) (cnt : UInt8) : Option (List VReg) :=
  let start := off.toNat
  let n := cnt.toNat
  if 2 * (start + n) ≤ fn.argsSlab.size then
    decodeArgsStream n (fn.argsSlab.extract (2 * start) (2 * (start + n))).data.toList
  else
    none

theorem getArgsList_eq_window : @getArgsList = @getArgsWindow := by
  funext fn off cnt
  unfold getArgsWindow getArgsList
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.mul_add,
    Nat.add_sub_cancel_left, decodeArgs_take]

/-- For short argument slabs a bounded list walk avoids the intermediate
    array allocation. Large slabs only copy the requested window. -/
def getArgs (fn : SinterFunc) (off : UInt16) (cnt : UInt8) : Option (List VReg) :=
  if fn.argsSlab.size ≤ 128 then fn.getArgsList off cnt else fn.getArgsWindow off cnt

theorem getArgs_eq_window : @getArgs = @getArgsWindow := by
  funext fn off cnt
  simp only [getArgs,getArgsList_eq_window,ite_self]

/-- The count is independent of the eight-bit call arity. Reject truncated windows
    even when the dynamic index would have selected the default. -/
def getTable (fn : SinterFunc) (off count : UInt16) : Option (List UInt16) :=
  let start := 2 * off.toNat
  let stop := start + 2 * count.toNat
  if stop ≤ fn.argsSlab.size then
    decodeArgsStream count.toNat (fn.argsSlab.data.toList.drop start)
  else none

def getTableWindow (fn : SinterFunc) (off count : UInt16) : Option (List UInt16) :=
  let start := 2 * off.toNat
  let stop := start + 2 * count.toNat
  if stop ≤ fn.argsSlab.size then
    decodeArgsStream count.toNat (fn.argsSlab.extract start stop).data.toList
  else none

@[csimp] theorem getTable_eq_window : @getTable = @getTableWindow := by
  funext fn off count
  simp [getTable, getTableWindow, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_take_drop, decodeArgs_take]

def tableEdges (fn : SinterFunc) (off count fallback : UInt16) : List Nat :=
  (fallback :: (fn.getTable off count).getD []).map UInt16.toNat

def validTable (fn : SinterFunc) (off count fallback : UInt16) : Bool :=
  (fn.getTable off count).any fun targets =>
    (fallback :: targets).all fun t =>
      (fn.blocks[t.toNat]?).any fun b => b.paramsCnt == 0

def decodeAllSlots (fn : SinterFunc) : Option (List SinterSlot) :=
  (fn.decoded.read ()).map Prod.fst

theorem decode_spec (fn : SinterFunc) :
    fn.decodeAllSlots = decodeSlotsStream fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 := by
  rw [decodeAllSlots, fn.decoded.exact_read, inspectSlots]
  cases decodeSlotsStream fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 <;> rfl

private def wordAt (b : @& ByteArray) (i : Nat) (h : i + 8 ≤ b.size) : UInt64 :=
  b[i].toUInt64 |||
  (b[i+1].toUInt64 <<< 8) |||
  (b[i+2].toUInt64 <<< 16) |||
  (b[i+3].toUInt64 <<< 24) |||
  (b[i+4].toUInt64 <<< 32) |||
  (b[i+5].toUInt64 <<< 40) |||
  (b[i+6].toUInt64 <<< 48) |||
  (b[i+7].toUInt64 <<< 56)

private def readSlots (b : @& ByteArray) (ext : @& Array UInt64) : Nat → Nat → Nat → Option (List SinterSlot)
  | 0, i, _ => if i == b.size then some [] else none
  | n+1, i, pc =>
    if h : i + 16 ≤ b.size then
      match SinterSlot.decodeSlot (wordAt b i (by omega)) (wordAt b (i+8) (by omega)) (ext[pc]?.getD 0),
            readSlots b ext n (i+16) (pc+1) with
      | some sl, some tail => some (sl :: tail)
      | _, _ => none
    else none

private def decodeAllSlotsExec (fn : SinterFunc) :=
  if fn.opsSlab.size == 16 * fn.numOps.toNat then readSlots fn.opsSlab fn.opExt fn.numOps.toNat 0 0 else none

theorem decoded_length {ext : Array UInt64} {pc : Nat} (n : Nat) (xs : List UInt8) (sl : List SinterSlot)
    (h : decodeSlotsStream ext n xs pc = some sl) : xs.length = 16 * n := by
  induction n generalizing xs sl pc with
  | zero => cases xs <;> simp_all [decodeSlotsStream]
  | succ n ih =>
    unfold decodeSlotsStream at h
    split at h <;> try contradiction
    · rename_i xs eq
      cases Nat.succ.inj eq
      dsimp only at h
      split at h
      · rename_i _ tail _ he
        have := ih (pc := _) _ _ he
        simp only [List.length_cons]
        omega
      · contradiction

@[csimp] theorem decodeAllSlots_eq : decodeAllSlots = decodeAllSlotsExec := by
  have aux (b : ByteArray) (ext : Array UInt64) (n i pc : Nat) (h : i + 16*n = b.size) :
      decodeSlotsStream ext n (b.data.toList.drop i) pc = readSlots b ext n i pc := by
    induction n generalizing i pc with
    | zero =>
      have e : i = b.size := by omega
      rw [List.drop_eq_nil_of_le (show b.data.toList.length ≤ i from Nat.le_of_eq e.symm),
        readSlots, ite_eq_left (beq_iff_eq.mpr e)]
      rfl
    | succ n ih =>
      have sz : b.data.toList.length = b.size := rfl
      rw [List.drop_eq_getElem_cons (show i < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+1 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+2 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+3 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+4 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+5 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+6 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+7 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+8 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+9 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+10 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+11 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+12 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+13 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+14 < b.data.toList.length from by omega),
        List.drop_eq_getElem_cons (show i+15 < b.data.toList.length from by omega),
        decodeSlotsStream, readSlots, dite_eq_left (by omega), ih (i+16) (pc+1) (by omega)]
      rfl
  funext fn
  rw [decode_spec]
  unfold decodeAllSlotsExec
  split
  · rename_i e
    exact aux _ _ _ 0 0 (by simpa using (beq_iff_eq.mp e).symm)
  · rename_i e
    cases h : decodeSlotsStream fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 with
    | none => rfl
    | some sl => exact (e (beq_iff_eq.mpr (decoded_length _ _ _ h))).elim

def slicesList (fn : SinterFunc) (decoded : Option (List SinterSlot)) : Option (Array (List SinterSlot)) :=
  match decoded with
  | none => none
  | some allSlots =>
    (List.range fn.blocks.size).foldlM (init := Array.empty) fun acc bi =>
      let blk := fn.blocks[bi]!
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      if start < stop && stop ≤ fn.numOps.toNat then
        let slice := (allSlots.drop start).take (stop - start)
        if slice.length == stop - start then some (acc.push slice) else none
      else none

/-- Index decoded slots once per procedure, including for layouts whose
    block ranges overlap or appear out of order. -/
private def windowsFrom (fn : SinterFunc) (decoded : Option (List SinterSlot)) : Option (Array (List SinterSlot)) :=
  match decoded with
  | none => none
  | some allSlots =>
    let slots := allSlots.toArray
    (List.range fn.blocks.size).foldlM (init := Array.empty) fun acc bi =>
      let blk := fn.blocks[bi]!
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      if start < stop && stop ≤ fn.numOps.toNat then
        let slice := (slots.extract start stop).toList
        if slice.length == stop - start then some (acc.push slice) else none
      else none

theorem slicesList_eq_windows : @slicesList = @windowsFrom := by
  funext fn decoded
  unfold slicesList windowsFrom
  cases decoded <;>
    simp only [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray]

/-- Share the decode across block indexing and replay. Only convert to an
    array when the list is too long for a bounded scan. -/
def slicesFrom (fn : SinterFunc) (decoded : Option (List SinterSlot)) :=
  if fn.numOps.toNat ≤ 256 then fn.slicesList decoded else windowsFrom fn decoded

def blockSlicesList (fn : SinterFunc) := fn.slicesList fn.decodeAllSlots
def blockSlices (fn : SinterFunc) := fn.slicesFrom fn.decodeAllSlots

theorem blockSlices_eq_windows : @blockSlicesList = @blockSlices := by
  funext fn
  simp only [blockSlicesList,blockSlices,slicesFrom,slicesList_eq_windows,ite_self]

private def u16LeBytes (w : UInt16) : List UInt8 :=
  [(w &&& 0xFF).toUInt8, ((w >>> 8) &&& 0xFF).toUInt8]

private theorem word_roundtrip (w : UInt64) :
    w.toUInt8.toUInt64 |||
    ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨
      32 ≤ i ∧ i < 40 ∨ 40 ≤ i ∧ i < 48 ∨ 48 ≤ i ∧ i < 56 ∨ 56 ≤ i := by omega
  rcases this with h|h|h|h|h|h|h|h <;>
    simp (disch := omega) [Nat.sub_sub, decide_eq_true, decide_eq_false, hi]

private theorem decode_encode (xs : List SinterSlot) (ext : Array UInt64) (pc : Nat)
    (ok : ∀ i (hi : i < xs.length), ext[pc+i]?.getD 0 = xs[i].encodeExt) :
    decodeSlotsStream ext xs.length (encodeOps xs).data.toList pc = some xs := by
  induction xs generalizing pc with
  | nil => rfl
  | cons s xs ih =>
    have hd : ext[pc]?.getD 0 = s.encodeExt := ok 0 (by simp)
    have tl := ih (pc+1) (by
      intro i hi
      rw [show pc + 1 + i = pc + (i+1) by omega]
      exact ok (i+1) (by simpa))
    simp only [List.length_cons, encodeOps, List.foldr_cons, prependWord, decodeSlotsStream,
      word_roundtrip, hd, SinterSlot.decodeSlot_encodeSlot] at tl ⊢
    rw [tl]

theorem ext_correct (xs : Array SinterSlot) (i : Nat) (hi : i < xs.toList.length) :
    (SinterSlot.extensions xs)[0+i]?.getD 0 = xs.toList[i].encodeExt := by
  unfold SinterSlot.extensions
  split
  · simp [← Array.length_toList, hi, show i < xs.size from hi]
  next h =>
    rw [List.any_eq_true] at h
    have no := fun he => h ⟨xs.toList[i]'hi, List.getElem_mem hi, he⟩
    generalize xs.toList[i] = s at no ⊢
    cases s <;> simp [SinterSlot.encodeExt] at no ⊢

def fromSlots (ss : Array SinterSlot) (b : ByteArray) (ext : Array UInt64)
    (hb : encodeOps ss.toList = b) (he : SinterSlot.extensions ss = ext) :
    Decode ss.size.toUInt32 b ext :=
  if h : ss.size.toUInt32.toNat = ss.size then
    ⟨fun _ => some (ss.toList, true), by
      subst b ext
      unfold inspectSlots
      rw [h, ← Array.length_toList (xs := ss), decode_encode ss.toList _ 0 (ext_correct ss)]
      simp⟩
  else .raw

/-- Native readers use the slab directly. Pass the already encoded
    arguments explicitly so the fallback closure shares the same bytes. -/
private def fromBytes (ss : Array SinterSlot) (b : ByteArray) (ext : Array UInt64)
    (_ : encodeOps ss.toList = b) (_ : SinterSlot.extensions ss = ext) :
    Decode ss.size.toUInt32 b ext := .raw

@[csimp] private theorem fromSlots_eq : @fromSlots = @fromBytes := by
  funext ss b ext hb he
  exact Subsingleton.elim _ _

/-- Build a `SinterFunc` from structured `Array SinterSlot` into packed slabs in $O(N)$ structural `List`
    concatenation (Tomar `2611.00373` kernel-WHNF discipline: zero quadratic `ByteArray.push`/`set!`
    chains, zero `Std.Range`/`USize`/`WellFounded.fix`). -/
def ofSlots (name : String) (arity : UInt8) (retTy : ValTy)
    (regTypes : Array ValTy) (blocks : Array SinterBlock)
    (slots : Array SinterSlot) (args : Array VReg) : SinterFunc :=
  let argsList := args.toList.flatMap u16LeBytes
  let ops := encodeOps slots.toList
  let ext := SinterSlot.extensions slots
  { name
    numRegs  := regTypes.size.toUInt16
    arity
    retTy
    numOps   := slots.size.toUInt32
    opExt    := ext
    opsSlab  := ops
    decoded  := fromSlots slots ops ext rfl rfl
    argsSlab := ByteArray.mk { toList := argsList }
    blocks
    regTypes }

end SinterFunc

/-- Module of mutually-callable `SinterSSA` procedures (`call` & stack-neutral `tailCall`). -/
structure SinterModule where
  funcs     : Array SinterFunc
  entryFunc : UInt16
  rodata    : ByteArray := ByteArray.empty
  deriving Inhabited

/-! ## Linear State-Token (`WireQty.one`), Shape-Guard, & Coarse `ObservePt` Typechecker -/

/-- Tracked active `ShapeGuard(obj, shapeId, tok)` fact in a basic block. -/
structure GuardFact where
  guardReg : VReg
  objReg   : VReg
  tokReg   : VReg
  shapeId  : UInt32
  deriving DecidableEq, Repr

def regTy? (fn : SinterFunc) (r : VReg) : Option ValTy :=
  if h : r.toNat < fn.regTypes.size then some fn.regTypes[r.toNat] else none

def isDefinedNonTok (fn : SinterFunc) (defined : List VReg) (r : VReg) : Bool :=
  defined.contains r &&
  match regTy? fn r with
  | some ty => ty != .tok && ty != .shapeGuard
  | none    => false

def isDefinedTy (fn : SinterFunc) (defined : List VReg) (r : VReg) (expected : ValTy) : Bool :=
  defined.contains r && (regTy? fn r == some expected)

def checkDefineNonTok (fn : SinterFunc) (defined : List VReg) (dst : VReg) (expected : ValTy) :
    Option (List VReg) :=
  if expected != .tok && !defined.contains dst && (regTy? fn dst == some expected) then
    some (dst :: defined)
  else
    none

def checkDefineFreshTok (fn : SinterFunc) (defined : List VReg) (tokOut : VReg) :
    Option (List VReg) :=
  if !defined.contains tokOut && (regTy? fn tokOut == some .tok) then
    some (tokOut :: defined)
  else
    none

/-- Verify a linear sequence of non-terminator ops `[pc, lastOp)` under current live token `curTok`,
    defined registers `defined`, and active `ShapeGuard` facts `guards`.
    Notice: EVERY `tok → tok'` transition (`sliceStore`, `call`, `shapeStore`) advances `curTok := tok'`
    and leaves `guards` referring to the old `tok` unusable whenever `shapeLoad`/`shapeStore` checks
    `gf.tokReg == curTok`! -/
def checkBlockOps (mods : Array SinterFunc) (fn : SinterFunc) :
    List SinterSlot → VReg → List VReg → List GuardFact → Option (VReg × List VReg × List GuardFact)
  | [], curTok, defined, guards => some (curTok, defined, guards)
  | s :: rest, curTok, defined, guards =>
    if s.isTerminator then none else
    match s with
    | .const64 ty dst _ =>
      match checkDefineNonTok fn defined dst ty with
      | some def' => checkBlockOps mods fn rest curTok def' guards
      | none => none
    | .mov ty dst src =>
      if isDefinedTy fn defined src ty then
        match checkDefineNonTok fn defined dst ty with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .alu _ dst s1 s2 =>
      if isDefinedNonTok fn defined s1 && isDefinedNonTok fn defined s2 then
        match regTy? fn dst with
        | some ty =>
          match checkDefineNonTok fn defined dst ty with
          | some def' => checkBlockOps mods fn rest curTok def' guards
          | none => none
        | none => none
      else none
    | .aluImm _ dst s1 _ =>
      if isDefinedNonTok fn defined s1 then
        match regTy? fn dst with
        | some ty =>
          match checkDefineNonTok fn defined dst ty with
          | some def' => checkBlockOps mods fn rest curTok def' guards
          | none => none
        | none => none
      else none
    | .wide _ dLo dHi s1 s2 s3 =>
      if dLo != dHi && isDefinedTy fn defined s1 .i64 && isDefinedTy fn defined s2 .i64 &&
         (s3 == noReg || isDefinedTy fn defined s3 .i64) then
        match checkDefineNonTok fn defined dLo .i64 with
        | some def1 =>
          match checkDefineNonTok fn def1 dHi .i64 with
          | some def2 => checkBlockOps mods fn rest curTok def2 guards
          | none => none
        | none => none
      else none
    | .cmp _ _ dst s1 s2 =>
      if isDefinedNonTok fn defined s1 && isDefinedNonTok fn defined s2 then
        match checkDefineNonTok fn defined dst .i64 with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .select ty dst cond vt vf =>
      if isDefinedNonTok fn defined cond && isDefinedTy fn defined vt ty && isDefinedTy fn defined vf ty then
        match checkDefineNonTok fn defined dst ty with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .sliceLoad w _ dst _ idx tok _ =>
      let resTy : ValTy := if w == .w128 then .v128 else .i64
      if tok == curTok && isDefinedTy fn defined idx .i64 then
        match checkDefineNonTok fn defined dst resTy with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .sliceStore w tokOut _ idx valReg tokIn _ =>
      let okVal := if w == .w128 then isDefinedTy fn defined valReg .v128 else isDefinedNonTok fn defined valReg
      if tokIn == curTok && isDefinedTy fn defined idx .i64 && okVal then
        match checkDefineFreshTok fn defined tokOut with
        | some def' => checkBlockOps mods fn rest tokOut def' guards
        | none => none
      else none
    | .atomicLoad64 dst out o _ i k _ =>
      if k == curTok && (o == .relaxed || o == .acquire || o == .seqCst) && isDefinedTy fn defined i .i64 then do
        let defined ← checkDefineNonTok fn defined dst .i64
        let next ← checkDefineFreshTok fn defined out
        checkBlockOps mods fn rest out next guards
      else none
    | .atomicStore64 out o _ i v k _ =>
      if k == curTok && (o == .relaxed || o == .release || o == .seqCst) && isDefinedTy fn defined i .i64 && isDefinedTy fn defined v .i64 then do
        let next ← checkDefineFreshTok fn defined out
        checkBlockOps mods fn rest out next guards
      else none
    | .atomicCas64 dst out _ _ i x y k _ =>
      if k == curTok && isDefinedTy fn defined i .i64 && isDefinedTy fn defined x .i64 && isDefinedTy fn defined y .i64 then do
        let defined ← checkDefineNonTok fn defined dst .i64
        let next ← checkDefineFreshTok fn defined out
        checkBlockOps mods fn rest out next guards
      else none
    | .atomicRmw64 _ dst out _ _ i v k _ =>
      if k == curTok && isDefinedTy fn defined i .i64 && isDefinedTy fn defined v .i64 then do
        let defined ← checkDefineNonTok fn defined dst .i64
        let next ← checkDefineFreshTok fn defined out
        checkBlockOps mods fn rest out next guards
      else none
    | .atomicFence out _ k =>
      if k == curTok then do
        let next ← checkDefineFreshTok fn defined out
        checkBlockOps mods fn rest out next guards
      else none
    | .atomicOr64 tokOut _ val tokIn =>
      if tokIn == curTok && isDefinedTy fn defined val .i64 then
        match checkDefineFreshTok fn defined tokOut with
        | some def' => checkBlockOps mods fn rest tokOut def' guards
        | none => none
      else none
    | .viewLen dst _ tok =>
      if tok == curTok then
        match checkDefineNonTok fn defined dst .i64 with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .observePt _ tok =>
      if tok == curTok then
        checkBlockOps mods fn rest curTok defined guards
      else none
    | .call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
      if h : calleeId.toNat < mods.size then
        let callee := mods[calleeId.toNat]
        match fn.getArgs argsOff argsCnt with
        | some argRegs =>
          if tokIn == curTok && callee.arity == argsCnt && callee.retTy == retTy &&
             argRegs.all (isDefinedNonTok fn defined) then
            match checkDefineNonTok fn defined dst retTy with
            | some def1 =>
              match checkDefineFreshTok fn def1 tokOut with
              | some def2 => checkBlockOps mods fn rest tokOut def2 guards
              | none => none
            | none => none
          else none
        | none => none
      else none
    | .fpSimd _ dst s1 s2 s3 _ =>
      let s1Ok := isDefinedNonTok fn defined s1
      let s2Ok := s2 == noReg || isDefinedNonTok fn defined s2
      let s3Ok := s3 == noReg || isDefinedNonTok fn defined s3
      if s1Ok && s2Ok && s3Ok then
        match regTy? fn dst with
        | some ty =>
          match checkDefineNonTok fn defined dst ty with
          | some def' => checkBlockOps mods fn rest curTok def' guards
          | none => none
        | none => none
      else none
    | .shapeGuard dstGuard obj tok shapeId =>
      if tok == curTok && isDefinedTy fn defined obj .i64 &&
         !defined.contains dstGuard && (regTy? fn dstGuard == some .shapeGuard) then
        let gf : GuardFact := { guardReg := dstGuard, objReg := obj, tokReg := curTok, shapeId }
        checkBlockOps mods fn rest curTok (dstGuard :: defined) (gf :: guards)
      else none
    | .shapeLoad dst obj guardReg tok _ =>
      let validGuard := guards.any fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      if tok == curTok && validGuard && isDefinedTy fn defined obj .i64 then
        match checkDefineNonTok fn defined dst .i64 with
        | some def' => checkBlockOps mods fn rest curTok def' guards
        | none => none
      else none
    | .shapeStore tokOut obj valReg guardReg tokIn _ =>
      let validGuard := guards.any fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      if tokIn == curTok && validGuard && isDefinedTy fn defined obj .i64 &&
         isDefinedNonTok fn defined valReg then
        -- Notice: in-place slot write to an ALREADY-allocated Shape slot preserves `obj`'s Shape,
        -- so we may re-bind `guardReg`'s token ONLY for `obj` if desired, OR require re-guarding
        -- across arbitrary heap mutations (`sliceStore` / `call`). Keeping strict `tokOut` invalidation
        -- forces explicit re-guard or `PreservesShape` proof!
        match checkDefineFreshTok fn defined tokOut with
        | some def' => checkBlockOps mods fn rest tokOut def' guards
        | none => none
      else none
    | _ => none

def checkJumpEdge (fn : SinterFunc) (defined : List VReg) (tgtBlk : UInt16)
    (argsOff : UInt16) (argsCnt : UInt8) : Bool :=
  if h : tgtBlk.toNat < fn.blocks.size then
    let b := fn.blocks[tgtBlk.toNat]
    if b.paramsCnt != argsCnt then false else
    match fn.getArgs argsOff argsCnt, fn.getArgs b.paramsOff b.paramsCnt with
    | some actuals, some formals =>
      actuals.length == formals.length &&
      (actuals.zip formals).all fun (a, f) =>
        isDefinedNonTok fn defined a && (regTy? fn a == regTy? fn f)
    | _, _ => false
  else false

/-- Compute CFG predecessor block indices from pre-decoded block slices. -/
def blockPredsFromSlices (fn : SinterFunc) (nb : Nat) (bSlices : Array (List SinterSlot)) : Array (List Nat) :=
  (List.range nb).foldl (init := Array.replicate nb []) fun preds bi =>
    match bSlices[bi]!.getLast? with
    | some (.br tgt _ _ _) =>
      if tgt.toNat < nb then
        preds.set! tgt.toNat (bi :: preds[tgt.toNat]!)
      else preds
    | some (.brCond _ tb _ _ fb _ _ _) =>
      let p1 := if tb.toNat < nb then preds.set! tb.toNat (bi :: preds[tb.toNat]!) else preds
      if fb.toNat < nb && fb != tb then
        p1.set! fb.toNat (bi :: p1[fb.toNat]!)
      else p1
    | some (.brTable _ off n d _) =>
      (fn.tableEdges off n d).foldl (init := preds) fun p i =>
        if i < nb && p[i]!.head? != some bi then p.set! i (bi :: p[i]!) else p
    | _ => preds

def blockPreds (fn : SinterFunc) : Array (List Nat) :=
  match fn.blockSlices with
  | some bSlices => blockPredsFromSlices fn fn.blocks.size bSlices
  | none => Array.replicate fn.blocks.size []

/-- Non-token registers defined inside `blk` itself (its value parameters + its non-token op destinations). -/
def blockLocalNonTokDefsSlice (fn : SinterFunc) (blk : SinterBlock) (bSlots : List SinterSlot) : Option (List VReg) :=
  match fn.getArgs blk.paramsOff blk.paramsCnt with
  | none => none
  | some params =>
    (bSlots.take (bSlots.length - 1)).foldlM (init := params) fun acc slot =>
      match slot with
      | .const64 _ d _ | .mov _ d _ | .alu _ d _ _ | .aluImm _ d _ _
      | .cmp _ _ d _ _ | .select _ d _ _ _ | .sliceLoad _ _ d _ _ _ _
      | .viewLen d _ _ | .call _ d _ _ _ _ _ | .fpSimd _ d _ _ _ _
      | .atomicLoad64 d .. | .atomicCas64 d .. | .atomicRmw64 _ d ..
      | .shapeLoad d _ _ _ _ =>
        if acc.contains d then none else some (d :: acc)
      | .wide _ dLo dHi _ _ _ =>
        if dLo == dHi || acc.contains dLo || acc.contains dHi then none
        else some (dHi :: dLo :: acc)
      | .atomicStore64 .. | .atomicFence .. | .sliceStore .. | .atomicOr64 .. | .observePt .. | .shapeGuard .. | .shapeStore .. =>
        some acc
      | _ => none

def addUniqueRegs : List VReg → List VReg → Option (List VReg)
  | [], seen => some seen
  | r :: rs, seen =>
    if seen.contains r then none else addUniqueRegs rs (r :: seen)

def addBlockTokAndGuardDefsSlice (bSlots : List SinterSlot) (seen : List VReg) :
    Option (List VReg) :=
  (bSlots.take (bSlots.length - 1)).foldlM (init := seen) fun acc sl =>
    match sl with
    | .atomicLoad64 _ tOut .. | .atomicStore64 tOut .. | .atomicCas64 _ tOut ..
    | .atomicRmw64 _ _ tOut .. | .atomicFence tOut ..
    | .sliceStore _ tOut .. | .atomicOr64 tOut .. | .call _ _ tOut .. | .shapeStore tOut .. =>
      if acc.contains tOut then none else some (tOut :: acc)
    | .shapeGuard gOut .. =>
      if acc.contains gOut then none else some (gOut :: acc)
    | _ => some acc

/-- Single-pass topological dominance fast-path for acyclic forward CFGs (`p < bi` for all preds). -/
def domForward? (nb : Nat) (preds : Array (List Nat))
    (localDefs : Array (List VReg)) : Option (Array (List VReg)) := do
  let (ins, _) ← (List.range nb).foldlM
    (init := ((#[] : Array (List VReg)), (#[] : Array (List VReg)))) fun (ins, outs) i => do
      let incoming ← match preds[i]! with
        | [] => some []
        | p :: ps => do
          let first ← outs[p]?
          ps.foldlM (init := first) fun shared q => do
            let other ← outs[q]?
            return shared.filter other.contains
      return (ins.push incoming, outs.push (localDefs[i]! ++ incoming))
  return ins

/-- Gauss-Seidel greatest-fixed-point dominance solver for cyclic CFGs (`~2` passes on natural loops). -/
def domFixLoop (nb : Nat) (preds : Array (List Nat)) (localDefs : Array (List VReg)) :
    Nat → Array (List VReg) → Array (List VReg) → Array (List VReg)
  | 0, domIn, _ => domIn
  | fuel + 1, _, curOut =>
    let (nIn, nOut) := (List.range nb).foldl (init := (Array.empty, Array.empty))
      fun (accIn, accOut) bi =>
        if bi == 0 then
          (accIn.push [], accOut.push localDefs[0]!)
        else
          match preds[bi]! with
          | [] => (accIn.push [], accOut.push localDefs[bi]!)
          | p0 :: ps =>
            let getOut (p : Nat) : List VReg :=
              if p < bi then accOut[p]! else curOut[p]!
            let inter := ps.foldl (fun acc p => acc.filter (getOut p).contains) (getOut p0)
            (accIn.push inter, accOut.push (localDefs[bi]! ++ inter))
    if nOut == curOut then nIn else domFixLoop nb preds localDefs fuel nIn nOut

/-- Compute dominating non-token definitions `domIn[b]` available at entry of each block `b`
    using pre-decoded `bSlices` + 1-pass DAG fast-path / Gauss-Seidel loop convergence. -/
def computeDomDefsFromSlices (fn : SinterFunc) (bSlices : Array (List SinterSlot)) : Option (Array (List VReg)) :=
  let nb := fn.blocks.size
  if nb == 0 || bSlices.size != nb then none else
  let stepChk := (List.range nb).foldlM (init := (([] : List VReg), ([] : List (List VReg))))
    fun (allDefs, localRev) bi =>
      let blk := fn.blocks[bi]!
      let bSlots := bSlices[bi]!
      match blockLocalNonTokDefsSlice fn blk bSlots with
      | none => none
      | some ldefs =>
        if allDefs.contains blk.tokParam || ldefs.contains blk.tokParam then none else
        match addUniqueRegs ldefs (blk.tokParam :: allDefs) with
        | none => none
        | some seen1 =>
          match addBlockTokAndGuardDefsSlice bSlots seen1 with
          | none => none
          | some seen2 => some (seen2, ldefs :: localRev)
  match stepChk with
  | none => none
  | some (allDefs, localRev) =>
    let localDefs := localRev.reverse.toArray
    let preds := blockPredsFromSlices fn nb bSlices
    match domForward? nb preds localDefs with
    | some ins => some ins
    | none =>
      let initOut : Array (List VReg) := (List.range nb).foldl (init := Array.empty) fun acc bi =>
        acc.push (if bi == 0 then localDefs[0]! else allDefs)
      some (domFixLoop nb preds localDefs nb (Array.replicate nb []) initOut)

def computeDomDefs (fn : SinterFunc) : Option (Array (List VReg)) :=
  match fn.blockSlices with
  | some bSlices => computeDomDefsFromSlices fn bSlices
  | none => none

def nodupRegs : List VReg → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupRegs xs

/-- Check one basic block's linear-token, SSA-dominance, and terminator typing on pre-decoded `slots`. -/
def checkBlockWfSlice (mods : Array SinterFunc) (fn : SinterFunc) (blkIdx : Nat) (blk : SinterBlock)
    (slots : List SinterSlot) (domIn : List VReg) : Bool :=
  let start := blk.startOp.toNat
  let stop  := blk.endOp.toNat
  if !(start < stop && stop ≤ fn.numOps.toNat && slots.length == stop - start) then false else
  if blkIdx == 0 && blk.paramsCnt != fn.arity then false else
  if regTy? fn blk.tokParam != some .tok then false else
  match fn.getArgs blk.paramsOff blk.paramsCnt with
  | none => false
  | some params =>
    if params.contains blk.tokParam || !nodupRegs params then false else
    if params.any domIn.contains then false else
    if !params.all (fun p => match regTy? fn p with | some ty => ty != .tok && ty != .shapeGuard | none => false) then false else
    let bodySlots := slots.take (slots.length - 1)
    match slots.getLast? with
    | none => false
    | some term =>
      if !term.isTerminator then false else
      match checkBlockOps mods fn bodySlots blk.tokParam (blk.tokParam :: (params ++ domIn)) [] with
      | none => false
      | some (liveTok, defined, _) =>
        match term with
        | .br tgt aOff aCnt tokIn =>
          tokIn == liveTok && checkJumpEdge fn defined tgt aOff aCnt
        | .brCond cond tb tOff tCnt fb fOff fCnt tokIn =>
          tokIn == liveTok && isDefinedNonTok fn defined cond &&
          checkJumpEdge fn defined tb tOff tCnt &&
          checkJumpEdge fn defined fb fOff fCnt
        | .brTable r off n d tokIn =>
          tokIn == liveTok && isDefinedTy fn defined r .i64 && fn.validTable off n d
        | .tailCall calleeId aOff aCnt tokIn =>
          if h : calleeId.toNat < mods.size then
            let callee := mods[calleeId.toNat]
            match fn.getArgs aOff aCnt with
            | some argRegs =>
              tokIn == liveTok && callee.arity == aCnt && callee.retTy == fn.retTy &&
              argRegs.all (isDefinedNonTok fn defined)
            | none => false
          else false
        | .ret retTy valReg tokIn =>
          tokIn == liveTok && retTy == fn.retTy && isDefinedTy fn defined valReg retTy
        | .trap _ => true
        | _ => false

def checkBlockWf (mods : Array SinterFunc) (fn : SinterFunc) (blkIdx : Nat) (blk : SinterBlock)
    (domIn : List VReg) : Bool :=
  match fn.blockSlices with
  | some bSlices =>
    if blkIdx < bSlices.size then checkBlockWfSlice mods fn blkIdx blk bSlices[blkIdx]! domIn else false
  | none => false

private def sliceHasObservePt (slots : List SinterSlot) : Bool :=
  slots.any fun sl => match sl with | .observePt .. => true | _ => false

def checkObserveBoundedSlices (fn : SinterFunc) (bSlices : Array (List SinterSlot)) (maxSlackOps : Nat := 2048) : Bool :=
  bSlices.size == fn.blocks.size &&
  (List.range fn.blocks.size).all fun bi =>
    let slots := bSlices[bi]!
    let len := slots.length
    if len == 0 || len > maxSlackOps then false else
    match slots.getLast? with
    | some (.br tgt _ _ _) =>
      if tgt.toNat ≤ bi then
        sliceHasObservePt slots || (tgt.toNat < bSlices.size && sliceHasObservePt bSlices[tgt.toNat]!)
      else true
    | some (.brCond _ tb _ _ fb _ _ _) =>
      let okT := if tb.toNat ≤ bi then sliceHasObservePt slots || (tb.toNat < bSlices.size && sliceHasObservePt bSlices[tb.toNat]!) else true
      let okF := if fb.toNat ≤ bi then sliceHasObservePt slots || (fb.toNat < bSlices.size && sliceHasObservePt bSlices[fb.toNat]!) else true
      okT && okF
    | some (.brTable _ off n d _) =>
      (fn.tableEdges off n d).all fun t =>
        bi < t || sliceHasObservePt slots || (t < bSlices.size && sliceHasObservePt bSlices[t]!)
    | some term => term.isTerminator
    | none => false

def checkObserveBounded (fn : SinterFunc) (maxSlackOps : Nat := 2048) : Bool :=
  match fn.blockSlices with
  | some bSlices => checkObserveBoundedSlices fn bSlices maxSlackOps
  | none => false

/-- Full procedure well-formedness check (`16 B` slab geometry + global SSA dominance + linear tokens + coarse `ObservePt` slack). -/
def checkFuncSlices (mods : Array SinterFunc) (fn : SinterFunc)
    (slices : Option (Array (List SinterSlot))) : Bool :=
  fn.blocks.size > 0 &&
  fn.regTypes.size == fn.numRegs.toNat &&
  (fn.opExt.isEmpty || fn.opExt.size == fn.numOps.toNat) &&
  fn.opsSlab.size == 16 * fn.numOps.toNat &&
  match slices with
  | none => false
  | some bSlices =>
    checkObserveBoundedSlices fn bSlices &&
    match computeDomDefsFromSlices fn bSlices with
    | none => false
    | some domIn =>
      (List.range fn.blocks.size).all fun bi =>
        checkBlockWfSlice mods fn bi fn.blocks[bi]! bSlices[bi]! domIn[bi]!

def checkFuncWf (mods : Array SinterFunc) (fn : SinterFunc) : Bool :=
  checkFuncSlices mods fn fn.blockSlices

/-- Full module well-formedness check (`toList.all` avoids `Array.all`'s `USize` kernel blocker). -/
def checkModuleWf (m : SinterModule) : Bool :=
  m.entryFunc.toNat < m.funcs.size &&
  m.funcs.toList.all (checkFuncWf m.funcs)

/-! ## `#tooth` Mutation-Sensitivity Witnesses (Stale Linear Token & Unobserved Loop Refusal) -/

/-- Valid minimal function: reads from view 0, mutates view 0 (`tok0 → tok1`), reads under `tok1`, returns. -/
def sampleValidFunc : SinterFunc :=
  SinterFunc.ofSlots "valid_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 8,
      .sliceLoad .w64 true 4 0 0 3 8,
      .ret .i64 4 3]
    #[0]

/-- Mutated function (`#tooth` #1): attempts to reuse stale `tok0` (`reg 1`) AFTER `sliceStore` consumed `1 → 3`! -/
def sampleStaleTokFunc : SinterFunc :=
  SinterFunc.ofSlots "stale_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 8,
      .sliceLoad .w64 true 4 0 0 1 8,  -- STALE token 1!
      .ret .i64 4 3]
    #[0]

/-- Mutated function (`#tooth` #2): attempts to use a `ShapeGuard` bound to `tok0` (`reg 1`) AFTER `sliceStore`
    mutated the heap (`1 → 4`), defeating V8 CVE-2021-30632 across-mutation shape confusion! -/
def sampleStaleShapeGuardFunc : SinterFunc :=
  SinterFunc.ofSlots "stale_shape_guard" 1 .i64
    #[.i64, .tok, .shapeGuard, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.shapeGuard 2 0 1 42,
      .const64 .i64 3 99,
      .sliceStore .w64 4 0 0 3 1 0,    -- mutates heap: tok 1 -> tok 4!
      .shapeLoad 5 0 2 4 0,            -- guard 2 was bound to tok 1, NOT tok 4!
      .ret .i64 5 4]
    #[0]

/-- Mutated function (`#tooth` #3): tight self-loop back-edge with NO `observePt`! -/
def sampleUnobservedLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "unobserved_loop" 1 .i64
    #[.i64, .tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.br 0 0 1 1]
    #[0]

theorem sampleValidFunc_accepted :
    checkModuleWf { funcs := #[sampleValidFunc], entryFunc := 0 } = true := rfl

theorem tooth_stale_token_use_refused :
    checkModuleWf { funcs := #[sampleStaleTokFunc], entryFunc := 0 } = false := rfl

theorem tooth_stale_shape_guard_refused :
    checkModuleWf { funcs := #[sampleStaleShapeGuardFunc], entryFunc := 0 } = false := rfl

theorem tooth_unobserved_backedge_refused :
    checkModuleWf { funcs := #[sampleUnobservedLoopFunc], entryFunc := 0 } = false := rfl

/-- A table consumes a PC even though its extension word is zero. Check
    the neighboring atomic operands through both slab readers. -/
theorem mixed_slot_extensions :
    let cas := SinterSlot.atomicCas64 1 2 .acqRel 0 3 4 5 6 8
    let table := SinterSlot.brTable 1 0 2 3 4
    let rmw := SinterSlot.atomicRmw64 .or64 7 8 .acqRel 0 9 10 11 16
    let f := SinterFunc.ofSlots "mixed" 0 .i64 #[] #[] #[cas,table,rmw] #[]
    f.opExt = #[cas.encodeExt,0,rmw.encodeExt] ∧
      f.getSlot? 1 = some table ∧ f.getSlot? 2 = some rmw ∧
      f.decodeAllSlots = some [cas,table,rmw] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both targets read a dominating value, including the default successor. -/
def tableExample (target fallback count : UInt16) : SinterFunc :=
  SinterFunc.ofSlots "table" 1 .i64 #[.i64, .tok, .tok, .tok]
    #[⟨0, 1, 0, 1, 1⟩, ⟨1, 2, 0, 0, 2⟩, ⟨2, 3, 0, 0, 3⟩]
    #[.brTable 0 1 count fallback 1, .ret .i64 0 2, .ret .i64 0 3] #[0, target]

theorem tableExample_accepted :
    checkModuleWf ⟨#[tableExample 1 2 1], 0, ByteArray.empty⟩ = true := by decide +kernel

/-- #tooth. Reject an out-of-function entry, an invalid default and a short slab. -/
theorem tooth_table_targets_refused :
    checkModuleWf ⟨#[tableExample 3 2 1], 0, ByteArray.empty⟩ = false ∧
    checkModuleWf ⟨#[tableExample 1 3 1], 0, ByteArray.empty⟩ = false ∧
    checkModuleWf ⟨#[tableExample 1 2 2], 0, ByteArray.empty⟩ = false := by decide +kernel

end Sinter.Ir

/-! Sequential decode and random access agree on every valid slab.
Both the runtime slice validator and native simulation use this bridge. -/
namespace Sinter.Ir.SinterFunc
open Sinter.Ir.Slab
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem u64_from_u32_le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
     ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)) =
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
     (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt8.toBitVec_toUInt64, BitVec.getLsbD_or,
             BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp (disch := omega) [h, hi, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp (disch := omega) [h, Nat.sub_sub, Nat.sub_lt_iff_lt_add]

theorem baGetBang_eq_list (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b.data.toList[i]'(by simpa using hi) := by
  change (if h : i < b.data.size then b.data[i] else (0 : UInt8)) = _
  change i < b.data.size at hi
  rw [dite_eq_left hi]; rfl

private theorem decodeSlotsStream_getSlot :
    ∀ (ext : Array UInt64) (n : Nat) (bs : List UInt8) (pc : Nat) (slots : List SinterSlot),
      SinterFunc.decodeSlotsStream ext n bs pc = some slots →
      slots.length = n ∧ bs.length = 16 * n ∧
      ∀ (i : Nat) (hi : i < slots.length),
        let b (k : Nat) := bs[16 * i + k]?.getD 0
        let w0 : UInt64 :=
          (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
          ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56)
        let w1 : UInt64 :=
          (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
          ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56)
        SinterSlot.decodeSlot w0 w1 (ext[pc+i]?.getD 0) = some slots[i]
  | _, 0, [], _, slots, h => by
    simp only [SinterFunc.decodeSlotsStream, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ hi => nomatch hi⟩
  | _, 0, _ :: _, _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | ext, n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
           c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest, pc, slots, h => by
    unfold SinterFunc.decodeSlotsStream at h
    dsimp only at h
    cases hsl : SinterSlot.decodeSlot _ _ _ with
    | none => rw [hsl] at h; cases h
    | some sl =>
      rw [hsl] at h
      cases htl : SinterFunc.decodeSlotsStream ext n rest (pc+1) with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hLen, hBsLen, hRest⟩ := decodeSlotsStream_getSlot ext n rest (pc+1) tl htl
        refine ⟨by simp [hLen], by simp [hBsLen]; omega, ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hsl
        | succ i' =>
          have hi' : i' < tl.length := by simpa using hi
          have hr := hRest i' hi'
          rw [show 16 * (i' + 1) = 16 * i' + 16 by omega]
          rw [show pc + (i' + 1) = pc + 1 + i' by omega]
          exact hr
  | _, _ + 1, [], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h

/-- Connecting `decodeAllSlots` (used by `CheckNative`) to `getSlot?` (used by `Sem.stepState`). -/
theorem getSlot?_of_decode {fn : SinterFunc} {slots : List SinterSlot}
    (hDec : fn.decodeAllSlots = some slots) (i : Nat) (hi : i < slots.length) :
    fn.getSlot? i = some slots[i] := by
  rw [decode_spec] at hDec
  obtain ⟨hLen, hBsLen, hAt⟩ := decodeSlotsStream_getSlot fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 slots hDec
  have hSz : fn.opsSlab.size = 16 * fn.numOps.toNat := by
    change fn.opsSlab.data.size = _; rw [← Array.length_toList, hBsLen]
  have hiOp : i < fn.numOps.toNat := by omega
  have hBound : 16 * (i + 1) ≤ fn.opsSlab.size := by omega
  unfold SinterFunc.getSlot?
  rw [ite_eq_left ⟨hiOp, hBound⟩]
  have hGet (k : Nat) (hk : k < 16) :
      fn.opsSlab.get! (16 * i + k) = fn.opsSlab.data.toList[16 * i + k]?.getD 0 := by
    have hlt : 16 * i + k < fn.opsSlab.size := by omega
    have hltL : 16 * i + k < fn.opsSlab.data.toList.length := by simpa using hlt
    rw [baGetBang_eq_list _ _ hlt, List.getElem?_eq_getElem hltL, Option.getD_some]
  have hW0 : baReadU64LE fn.opsSlab (16 * i) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
      ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h0 := hGet 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [h0, hGet 1 (by omega), hGet 2 (by omega), hGet 3 (by omega),
               hGet 4 (by omega), hGet 5 (by omega), hGet 6 (by omega), hGet 7 (by omega),
               Nat.add_zero, Nat.add_assoc]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  have hW1 : baReadU64LE fn.opsSlab (16 * i + 8) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
      ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [show 16 * i + 8 + 1 = 16 * i + 9 by omega, show 16 * i + 8 + 2 = 16 * i + 10 by omega,
               show 16 * i + 8 + 3 = 16 * i + 11 by omega, show 16 * i + 8 + 4 = 16 * i + 12 by omega,
               show 16 * i + 12 + 1 = 16 * i + 13 by omega, show 16 * i + 12 + 2 = 16 * i + 14 by omega,
               show 16 * i + 12 + 3 = 16 * i + 15 by omega,
               hGet 8 (by omega), hGet 9 (by omega), hGet 10 (by omega), hGet 11 (by omega),
               hGet 12 (by omega), hGet 13 (by omega), hGet 14 (by omega), hGet 15 (by omega)]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  rw [hW0, hW1]
  simpa only [Nat.zero_add] using hAt i hi

theorem length_of_decode {fn : SinterFunc} {slots : List SinterSlot}
    (h : fn.decodeAllSlots = some slots) : slots.length = fn.numOps.toNat :=
  (decodeSlotsStream_getSlot fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 slots (fn.decode_spec.symm.trans h)).1

theorem getSlot?_eq_getElem? {fn : SinterFunc} {slots : List SinterSlot}
    (h : fn.decodeAllSlots = some slots) (i : Nat) : fn.getSlot? i = slots[i]? := by
  by_cases hi : i < slots.length
  · rw [getSlot?_of_decode h i hi, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp [getSlot?, ← length_of_decode h, hi]

/-- For sequential validators in the kernel, share one decoded list
    instead of walking the slab for each byte at each PC. Malformed slabs
    keep the exact semantics of the partial random-access decoder. -/
def slotReader (f : SinterFunc) : Nat → Option SinterSlot :=
  match f.decodeAllSlots with
  | some slots => (TailIndex.ofList slots).get?
  | none => f.getSlot?

/-- Compiled validators use constant-time random access. -/
@[csimp] theorem slotReader_eq : @slotReader = @getSlot? := by
  funext f i
  unfold slotReader
  cases eq : f.decodeAllSlots with
  | some xs => simpa using (getSlot?_eq_getElem? eq i).symm
  | none => rfl

end Sinter.Ir.SinterFunc
