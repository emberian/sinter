/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.IntrinsicTable

set_option autoImplicit false
namespace Sinter.Frontend
open Sinter.Perceus

/-- Closed allowlist of verified zero-C arithmetic & COW-slice `@[extern]` primitives implemented
    natively in `ANF-Perceus` / `SinterSSA` (`0` C FFI calls!). -/
inductive BuiltinPrim where
  | runtime (op : RuntimeOp)
  | num (op : NumOp)
  | fp (op : F64Prim)
  | floatOfNat | floatToUInt | floatBits | f32Bits | f32ToFloat | floatToF32 | prevChar
  | floatAbs (single : Bool) | neg32 | wordToSingle
  | floatTest (single : Bool) (cmp : AnfPrimOp)
  | floatToSmall (single : Bool) (bits : Nat)
  | natAdd | natSub | natMul | natDiv | natMod | natBeq | natBle | natBlt
  | natLog2 | natTrailingZeros
  | u8OfNat | u16OfNat | u32OfNat | u64OfNat
  | u64Add | u64Sub | u64Mul | u64Div | u64Mod
  | u64And | u64Or | u64Xor | u64Shl | u64Shr | u64Beq | u64Ult | u64Ule
  | u32Add | u32Sub | u32Mul | u32Div | u32Mod | u32And | u32Or | u32Xor
  | u32Shl | u32Shr | toNat | wordNeg | wordNot
  | narrowNeg (bits : UInt64) | narrowNot (bits : UInt64)
  | intNegSucc | intAbs | intLt | intLe | intTDiv | intTMod | intEDiv | intEMod
  | listToArray | listToArrayAux | arrayToList
  | arrayReserve | arrayReplicate | arraySwap
  | arrayEmpty | arrayPush | arrayGet | arraySet | arraySize
  | arrayUSize | byteArrayEmpty | byteArraySize | fromUTF8
  | narrow (bits : UInt64) (op : AnfPrimOp)
  | arrayPop | hashMix | hashString | hashBytes | decodeChar | strCmp | strLt | reprSize
  | hashMix32 | natHash
  | intToNat | platformBits | fmin | fmax | sin | cos
  deriving DecidableEq, Repr, Inhabited

/-- Narrow operations require an actual two-component kernel name. A
    single component containing a dot cannot opt into this family. -/
private def small : Core.IntrinsicTable.Static (BuiltinPrim × BuiltinPrim) := ⟨#[
  [("decLe",(.u64Ule,.u64Ule)), ("mul",((.narrow 8 .mul),(.narrow 16 .mul)))],
  [("decEq",(.u64Beq,.u64Beq)), ("toUInt8",(.u8OfNat,.u8OfNat))],
  [("add",((.narrow 8 .add),(.narrow 16 .add))), ("ult",(.u64Ult,.u64Ult))],
  [("land",((.narrow 8 .bitAnd),(.narrow 16 .bitAnd))),
   ("lor",((.narrow 8 .bitOr),(.narrow 16 .bitOr))),
   ("xor",((.narrow 8 .bitXor),(.narrow 16 .bitXor)))],
  [("beq",(.u64Beq,.u64Beq)),
   ("mod",((.narrow 8 .mod),(.narrow 16 .mod))),
   ("toUInt64",(.u64OfNat,.u64OfNat)),
   ("toUSize",(.u64OfNat,.u64OfNat))],
  [("toNat",(.toNat,.toNat)), ("toUInt16",(.u16OfNat,.u16OfNat))],
  [("complement",((.narrowNot 8),(.narrowNot 16))),
   ("decLt",(.u64Ult,.u64Ult)),
   ("neg",((.narrowNeg 8),(.narrowNeg 16)))],
  [("div",((.narrow 8 .div),(.narrow 16 .div))),
   ("shiftRight",((.narrow 8 .lshr),(.narrow 16 .lshr)))],
  [("sub",((.narrow 8 .sub64),(.narrow 16 .sub64)))],
  [],
  [],
  [("shiftLeft",((.narrow 8 .shl),(.narrow 16 .shl))),
   ("toUInt32",(.u32OfNat,.u32OfNat)),
   ("ule",(.u64Ule,.u64Ule))]
]⟩

private def single : Core.IntrinsicTable.Static BuiltinPrim := ⟨#[
  [],
  [("toUInt16",(.floatToSmall true 16))],
  [],
  [("sub",(.runtime (.scalarFp .sub))),
   ("isFinite",(.floatTest true .lt)),
   ("toUInt8",(.floatToSmall true 8))],
  [("div",(.runtime (.scalarFp .div))),
   ("decLe",(.runtime (.scalarFp .le))),
   ("neg",.neg32)],
  [],
  [("beq",(.runtime (.scalarFp .eq)))],
  [("toUInt32",(.floatToSmall true 32)),
   ("toUInt64",(.floatToSmall true 64))],
  [("sqrt",(.runtime (.scalarFp .sqrt)))],
  [("mul",(.runtime (.scalarFp .mul))),
   ("isNaN",(.floatTest true .le))],
  [("fma",(.runtime (.scalarFp .fma32))),
   ("add",(.runtime (.scalarFp .add)))],
  [("isInf",(.floatTest true .eq))],
  [("lt",(.runtime (.scalarFp .lt))),
   ("decLt",(.runtime (.scalarFp .lt)))],
  [],
  [("le",(.runtime (.scalarFp .le)))],
  [("abs",(.floatAbs true))],
  []
]⟩

private def named : Core.IntrinsicTable.Static BuiltinPrim := ⟨#[
  [("UInt32.mul",.u32Mul)],
  [("Int.negSucc",.intNegSucc), ("String.ofByteArray",.toNat), ("String.toByteArray",.toNat)],
  [],
  [],
  [("Float.add",(.fp .add)), ("UInt32.ule",.u64Ule), ("UInt64.toUSize",.u64OfNat)],
  [("Float.sub",(.fp .sub)),
   ("String.data",(.runtime (.bytes .toList))),
   ("UInt32.shiftRight",.u32Shr),
   ("Float.isFinite",(.floatTest false .lt)),
   ("Float.isInf",(.floatTest false .eq))],
  [("UInt64.shiftLeft",.u64Shl)],
  [("Int.decLe",.intLe),
   ("Nat.land",(.num .band)),
   ("Nat.toUInt8",.u8OfNat),
   ("UInt64.decEq",.u64Beq)],
  [("Sinter.Domain.recvLinear",(.runtime .recvLinear)),
   ("Sinter.Domain.sendLinear",(.runtime .sendLinear)),
   ("UInt64.div",.u64Div)],
  [("Float.ofBits",.floatBits),
   ("Float.abs",(.floatAbs false))],
  [("Array.usize",.arrayUSize), ("Float.sqrt",(.fp .sqrt))],
  [("Char.beq",.natBeq), ("Char.toNat",.toNat)],
  [("ByteArray.usize",.arrayUSize),
   ("Int.beq",(.num .ieq)),
   ("Int.natAbs",.intAbs),
   ("Nat.div",.natDiv)],
  [("Array.size",.arraySize),
   ("Float32.toFloat",.f32ToFloat),
   ("Int.instDecidableEq",(.num .ieq))],
  [("ByteArray.set",(.runtime (.bytes .set))),
   ("Int.toNat",.intToNat),
   ("Nat.decLe",.natBle),
   ("Nat.lor",(.num .bor)),
   ("Sinter.Effect.perform",(.runtime .perform))],
  [("Array.replicate",.arrayReplicate), ("ByteArray.size",.byteArraySize)],
  [("UInt64.ofNat",.u64OfNat)],
  [("Char.ofNat",(.runtime (.bytes .charOfNat))),
   ("Int.ediv",.intEDiv),
   ("UInt64.mul",.u64Mul),
   ("UInt64.toUInt16",.u16OfNat)],
  [("Int.neg",(.num .neg))],
  [("Array.uset",.arraySet),
   ("Float.decEq",(.fp .eq)),
   ("Nat.beq",.natBeq),
   ("String.append",(.runtime (.bytes .append))),
   ("UInt32.ult",.u64Ult)],
  [("ByteArray.instDecidableEq",(.runtime (.bytes .equal))),
   ("ByteArray.mk",(.runtime (.bytes .pack))),
   ("Nat.log2",.natLog2)],
  [("ByteArray.uset",(.runtime (.bytes .set))),
   ("UInt32.toUSize",.u64OfNat),
   ("UInt64.ule",.u64Ule)],
  [("Char.val",.toNat), ("Int.decLt",.intLt)],
  [("UInt32.shiftLeft",.u32Shl), ("UInt64.toUInt32",.u32OfNat)],
  [("UInt32.decEq",.u64Beq)],
  [],
  [("Array.push",.arrayPush), ("UInt32.neg",(.narrowNeg 32))],
  [],
  [("ByteArray.push",(.runtime (.bytes .push))), ("Float.ofNat",.floatOfNat)],
  [("Char.decEq",.natBeq),
   ("Float.beq",(.fp .eq)),
   ("Nat.decLt",.natBlt),
   ("UInt64.toNat",(.num .fromWord))],
  [("Nat.xor",(.num .bxor)), ("UInt64.decLe",.u64Ule)],
  [("UInt32.add",.u32Add), ("UInt8.ofNatCore",.u8OfNat)],
  [("Array.fset",.arraySet), ("List.toArrayImpl",.listToArray), ("UInt32.sub",.u32Sub)],
  [("String.toUTF8",.toNat), ("UInt16.ofNatCore",.u16OfNat), ("UInt32.ofNat",.u32OfNat)],
  [("ByteArray.fset",(.runtime (.bytes .set))),
   ("ByteArray.get",(.runtime (.bytes .get))),
   ("UInt32.toUInt16",.u16OfNat)],
  [("Sinter.promoteShared",(.runtime .promoteShared)),
   ("UInt8.toFloat32",.wordToSingle)],
  [("Nat.mod",.natMod),
   ("String.ofList",(.runtime (.bytes .ofList))),
   ("String.toList",(.runtime (.bytes .toList))),
   ("UInt64.ult",.u64Ult)],
  [("Array.emptyWithCapacity",.arrayReserve), ("ByteArray.extract",(.runtime (.bytes .extract))),
   ("UInt16.toFloat32",.wordToSingle)],
  [],
  [("Array.uget",.arrayGet)],
  [("UInt64.toUInt64",.u64OfNat), ("instDecidableEqString",(.runtime (.bytes .equal)))],
  [("ByteArray.uget",(.runtime (.bytes .get))),
   ("Int.tmod",.intTMod),
   ("String.length",(.runtime (.bytes .length))),
   ("String.utf8ByteSize",.byteArraySize)],
  [("ByteArray.data",(.runtime (.bytes .unpack))),
   ("Float.decLe",(.fp .le)),
   ("Float32.ofBits",.f32Bits),
   ("Float32.toBits",.f32Bits),
   ("Nat.ble",.natBle),
   ("UInt64.toUInt8",.u8OfNat)],
  [("Array.get!",.arrayGet), ("String.fromUTF8",.toNat), ("UInt64.neg",.wordNeg)],
  [("Nat.shiftLeft",(.num .shl))],
  [("ByteArray.get!",(.runtime (.bytes .get))), ("UInt64.decLt",.u64Ult)],
  [("Array.getInternal",.arrayGet), ("Array.toList",.arrayToList), ("UInt32.toNat",.toNat)],
  [("UInt32.decLe",.u64Ule)],
  [("UInt64.add",.u64Add),
   ("Float.toUInt16",(.floatToSmall false 16))],
  [("UInt64.sub",.u64Sub)],
  [("Char.ofNatAux",.toNat), ("Sinter.Builtins.atomicFetchOrU64",(.runtime .atomicFetchOrU64))],
  [],
  [("Array.fget",.arrayGet),
   ("Char.decLe",.natBle),
   ("Float.ble",(.fp .le)),
   ("Nat.trailingZeros",.natTrailingZeros),
   ("UInt32.land",.u32And)],
  [("UInt32.xor",.u32Xor), ("UInt64.toFloat",(.fp .fromUInt))],
  [("ByteArray.fget",(.runtime (.bytes .get))),
   ("Float.toUInt8",(.floatToSmall false 8)),
   ("Float.toUInt32",(.floatToSmall false 32))],
  [("ByteArray.decEq",(.runtime (.bytes .equal))),
   ("String.toListImpl",(.runtime (.bytes .toList))),
   ("Float.isNaN",(.floatTest false .le))],
  [("UInt32.beq",.u64Beq)],
  [("Float.decLt",(.fp .lt)), ("Nat.blt",.natBlt), ("UInt32.toUInt64",.u64OfNat)],
  [("ByteArray.fastAppend",(.runtime (.bytes .append)))],
  [("UInt32.toUInt8",.u8OfNat)],
  [("Char.mk",.toNat),
   ("Nat.toUInt16",.u16OfNat),
   ("Sinter.Builtins.atomicStoreU64",(.runtime .atomicStoreU64))],
  [],
  [("Array.set",.arraySet), ("Int.add",(.num .iadd)), ("UInt32.decLt",.u64Ult)],
  [("ByteArray.mkEmpty",(.runtime (.bytes .reserve)))],
  [],
  [("Int.sub",(.num .isub))],
  [("Nat.toUInt32",.u32OfNat), ("UInt32.mod",.u32Mod)],
  [("Char.decLt",.natBlt), ("Float.blt",(.fp .lt)), ("Int.mul",(.num .imul))],
  [("Array.mk",.listToArray), ("Float.div",(.fp .div))],
  [("Nat.add",.natAdd),
   ("Sinter.Builtins.atomicCasU64",(.runtime .atomicCasU64)),
   ("Sinter.Builtins.atomicFenceSeqCst",(.runtime .atomicFenceSeqCst)),
   ("UInt64.land",.u64And)],
  [("Int.tdiv",.intTDiv), ("String.fromUTF8?",.fromUTF8), ("UInt64.xor",.u64Xor)],
  [("ByteArray.copySlice",(.runtime (.bytes .copy))),
   ("Float.toUInt64",.floatToUInt),
   ("UInt64.complement",.wordNot)],
  [("Nat.sub",.natSub)],
  [("Nat.toUSize",.u64OfNat),
   ("Sinter.Builtins.atomicFetchAddU64",(.runtime .atomicFetchAddU64)),
   ("UInt32.lor",.u32Or),
   ("UInt64.beq",.u64Beq)],
  [("Nat.mul",.natMul), ("UInt64.ofNatCore",.u64OfNat)],
  [("Array.empty",.arrayEmpty), ("List.toArrayAux",.listToArrayAux)],
  [],
  [("ByteArray.empty",.byteArrayEmpty), ("Float.mul",(.fp .mul)), ("UInt8.ofNat",.u8OfNat)],
  [("UInt64.toFloat32",.wordToSingle)],
  [("Nat.shiftRight",(.num .shr)),
   ("Sinter.Builtins.atomicLoadU64",(.runtime .atomicLoadU64)),
   ("UInt16.ofNat",.u16OfNat)],
  [],
  [("ByteArray.append",(.runtime (.bytes .append))),
   ("ByteArray.emptyWithCapacity",(.runtime (.bytes .reserve))),
   ("Float.le",(.fp .le)),
   ("Float.fma",(.runtime (.scalarFp .fma64)))],
  [("Array.get",.arrayGet)],
  [("Int.ofNat",(.num .intOfNat)),
   ("List.toArray",.listToArray),
   ("Nat.toUInt64",.u64OfNat),
   ("UInt64.mod",.u64Mod)],
  [],
  [("instDecidableEqChar",.natBeq)],
  [("String.beq",(.runtime (.bytes .equal)))],
  [],
  [("Array.get!Internal",.arrayGet),
   ("Int.decEq",(.num .ieq)),
   ("UInt32.complement",(.narrowNot 32))],
  [("String.decEq",(.runtime (.bytes .equal)))],
  [("Float.toFloat32",.floatToF32), ("UInt64.lor",.u64Or), ("UInt8.toNat",.toNat)],
  [("UInt32.ofNatCore",.u32OfNat)],
  [("Int.emod",.intEMod), ("UInt16.toNat",.toNat), ("UInt64.shiftRight",.u64Shr)],
  [("Nat.testBit",(.num .testBit))],
  [("Float.toBits",.floatBits), ("String.Pos.Raw.prev",.prevChar)],
  [("Array.set!",.arraySet),
   ("Array.swapIfInBounds",.arraySwap),
   ("Nat.decEq",.natBeq),
   ("String.push",(.runtime (.bytes .pushChar))),
   ("UInt32.div",.u32Div),
   ("UInt32.toFloat32",.wordToSingle)],
  [("Float.lt",(.fp .lt))],
  [("ByteArray.set!",(.runtime (.bytes .set)))],
  [("Array.setIfInBounds",.arraySet)],
  [("String.mk",(.runtime (.bytes .ofList)))],
  [("Array.mkEmpty",.arrayReserve), ("ByteArray.beq",(.runtime (.bytes .equal)))],
  [("Array.swap",.arraySwap), ("Nat.repr",(.runtime (.bytes .reprNat)))],
  [],
  [("Float.neg",(.fp .neg))]
]⟩

private def external : Core.IntrinsicTable.Static BuiltinPrim := ⟨#[
  [("lean_array_push",.arrayPush)],
  [("lean_uint8_complement",(.narrowNot 8)), ("lean_usize_complement",.wordNot)],
  [("lean_int_neg_succ_of_nat",.intNegSucc), ("lean_uint8_mod",(.narrow 8 .mod))],
  [("lean_nat_sub",.natSub),
   ("lean_float32_decLt",(.runtime (.scalarFp .lt)))],
  [("lean_int_dec_eq",(.num .ieq)), ("lean_nat_dec_eq",.natBeq)],
  [("lean_float_to_uint16",(.floatToSmall false 16))],
  [("lean_uint8_of_nat",.u8OfNat), ("lean_uint8_to_nat",.toNat)],
  [("lean_byte_array_uget",(.runtime (.bytes .get))), ("lean_string_dec_lt",.strLt),
   ("lean_byte_array_dec_lt",.strLt),
   ("lean_float32_isnan",(.floatTest true .le))],
  [("lean_uint8_dec_lt",.u64Ult), ("lean_usize_xor",.u64Xor)],
  [("lean_nat_log2",.natLog2), ("lean_uint8_lor",(.narrow 8 .bitOr))],
  [("lean_float32_of_bits",.f32Bits), ("lean_float32_to_bits",.f32Bits)],
  [("cos",.cos),
   ("lean_float_to_uint32",(.floatToSmall false 32))],
  [("lean_float_negate",(.fp .neg))],
  [],
  [("lean_byte_array_fset",(.runtime (.bytes .set))), ("lean_usize_add",.u64Add)],
  [("lean_int_add",(.num .iadd))],
  [("lean_mk_empty_byte_array",(.runtime (.bytes .reserve)))],
  [("lean_uint16_dec_le",.u64Ule),
   ("lean_uint16_shift_right",(.narrow 16 .lshr)),
   ("lean_uint32_shift_right",.u32Shr),
   ("lean_uint64_shift_right",.u64Shr),
   ("lean_float32_isfinite",(.floatTest true .lt))],
  [],
  [("lean_array_uswap",.arraySwap),
   ("lean_float_to_uint8",(.floatToSmall false 8))],
  [("lean_uint8_shift_right",(.narrow 8 .lshr)), ("lean_usize_shift_right",.u64Shr),
   ("fma",(.runtime (.scalarFp .fma64)))],
  [("lean_float32_mul",(.runtime (.scalarFp .mul)))],
  [("lean_int_ediv",.intEDiv)],
  [("lean_float_beq",(.fp .eq)),
   ("lean_uint16_mul",(.narrow 16 .mul)),
   ("lean_uint32_mul",.u32Mul),
   ("lean_uint64_mul",.u64Mul)],
  [("lean_byte_array_set",(.runtime (.bytes .set)))],
  [],
  [("lean_float32_div",(.runtime (.scalarFp .div)))],
  [("lean_array_uget",.arrayGet), ("lean_int_dec_le",.intLe), ("lean_nat_dec_le",.natBle)],
  [("lean_float_to_uint64",.floatToUInt),
   ("lean_uint16_div",(.narrow 16 .div)),
   ("lean_uint32_dec_eq",.u64Beq),
   ("lean_uint32_div",.u32Div),
   ("lean_uint64_div",.u64Div)],
  [("fmaf",(.runtime (.scalarFp .fma32))),
   ("lean_float32_isinf",(.floatTest true .eq))],
  [("lean_list_to_array",.listToArray),
   ("lean_nat_add",.natAdd),
   ("lean_uint16_of_nat",.u16OfNat),
   ("lean_uint16_to_nat",.toNat)],
  [],
  [("lean_uint16_dec_lt",.u64Ult),
   ("lean_uint16_land",(.narrow 16 .bitAnd)),
   ("lean_uint32_land",.u32And),
   ("lean_uint64_land",.u64And),
   ("lean_float32_to_uint16",(.floatToSmall true 16))],
  [("lean_uint64_mix_hash",.hashMix)],
  [("lean_array_fset",.arraySet), ("lean_byte_array_mk",(.runtime (.bytes .pack)))],
  [("lean_usize_mod",.u64Mod),
   ("lean_nat_abs",.intAbs)],
  [("lean_byte_array_data",(.runtime (.bytes .unpack))), ("lean_int_mod",.intTMod)],
  [],
  [("lean_string_from_utf8_unchecked",.toNat),
   ("lean_float32_to_uint32",(.floatToSmall true 32))],
  [],
  [("lean_uint8_mul",(.narrow 8 .mul))],
  [],
  [("lean_int_dec_lt",.intLt), ("lean_nat_dec_lt",.natBlt), ("lean_usize_lor",.u64Or)],
  [],
  [("lean_uint16_to_float32",.wordToSingle),
   ("lean_uint32_to_float32",.wordToSingle),
   ("lean_uint64_to_float32",.wordToSingle)],
  [("lean_string_to_utf8",.toNat), ("lean_uint8_div",(.narrow 8 .div))],
  [],
  [],
  [("lean_byte_array_fget",(.runtime (.bytes .get)))],
  [("lean_uint16_shift_left",(.narrow 16 .shl)),
   ("lean_uint32_shift_left",.u32Shl),
   ("lean_uint64_shift_left",.u64Shl)],
  [],
  [("lean_int_nat_abs",.intAbs),
   ("lean_nat_mod",.natMod),
   ("lean_system_platform_nbits",.platformBits),
   ("lean_uint32_dec_le",.u64Ule)],
  [],
  [("lean_float_decLe",(.fp .le)), ("lean_mk_empty_array_with_capacity",.arrayReserve),
   ("lean_float32_sub",(.runtime (.scalarFp .sub)))],
  [],
  [("lean_uint16_sub",(.narrow 16 .sub64)),
   ("lean_uint32_sub",.u32Sub),
   ("lean_uint64_sub",.u64Sub),
   ("lean_float32_to_uint64",(.floatToSmall true 64))],
  [("sin",.sin)],
  [("lean_float_mul",(.fp .mul))],
  [("lean_byte_array_get",(.runtime (.bytes .get))),
   ("lean_nat_lor",(.num .bor)),
   ("lean_nat_lxor",(.num .bxor)),
   ("lean_string_hash",.hashString)],
  [],
  [("lean_float32_to_uint8",(.floatToSmall true 8))],
  [("lean_float_to_float32",.floatToF32),
   ("lean_uint8_to_float32",.wordToSingle),
   ("lean_usize_to_float32",.wordToSingle)],
  [("lean_array_to_list",.arrayToList), ("lean_float_div",(.fp .div))],
  [("lean_uint16_neg",(.narrowNeg 16)),
   ("lean_uint32_neg",(.narrowNeg 32)),
   ("lean_uint64_neg",.wordNeg)],
  [("lean_uint32_of_nat",.u32OfNat), ("lean_uint32_to_nat",.toNat)],
  [("lean_uint8_land",(.narrow 8 .bitAnd)),
   ("lean_float32_negate",.neg32)],
  [("lean_string_push",(.runtime (.bytes .pushChar))),
   ("lean_uint32_dec_lt",.u64Ult),
   ("lean_uint8_shift_left",(.narrow 8 .shl)),
   ("lean_usize_shift_left",.u64Shl)],
  [],
  [("lean_array_fget",.arrayGet), ("lean_float_decLt",(.fp .lt))],
  [("lean_string_of_usize",.reprSize)],
  [("lean_nat_to_int",(.num .intOfNat)),
   ("lean_string_compare",.strCmp),
   ("lean_string_utf8_byte_size",.byteArraySize),
   ("lean_byte_array_compare",.strCmp)],
  [("lean_float32_to_float",.f32ToFloat)],
  [("lean_uint8_sub",(.narrow 8 .sub64)), ("lean_usize_dec_eq",.u64Beq),
   ("lean_float_isnan",(.floatTest false .le))],
  [("lean_string_mk",(.runtime (.bytes .ofList))), ("lean_usize_mul",.u64Mul)],
  [("lean_int_mul",(.num .imul))],
  [],
  [("lean_string_uget_byte_fast",(.runtime (.bytes .get))),
   ("lean_uint16_xor",(.narrow 16 .bitXor)),
   ("lean_uint32_xor",.u32Xor),
   ("lean_uint64_xor",.u64Xor)],
  [],
  [("lean_usize_div",.u64Div)],
  [("lean_int_div",.intTDiv), ("lean_uint64_dec_eq",.u64Beq),
   ("lean_nat_div_exact",.natDiv),
   ("lean_int_div_exact",.intEDiv),
   ("sqrtf",(.runtime (.scalarFp .sqrt)))],
  [("lean_uint8_neg",(.narrowNeg 8)),
   ("lean_float32_add",(.runtime (.scalarFp .add)))],
  [],
  [("lean_uint16_add",(.narrow 16 .add)), ("lean_uint32_add",.u32Add), ("lean_uint64_add",.u64Add)],
  [("lean_mk_array",.arrayReplicate), ("lean_nat_shiftl",(.num .shl))],
  [],
  [("lean_byte_array_size",.byteArraySize)],
  [],
  [("lean_float_maximum",.fmax),
   ("lean_float_minimum",.fmin),
   ("lean_float_of_bits",.floatBits),
   ("lean_float_to_bits",.floatBits),
   ("lean_string_dec_eq",(.runtime (.bytes .equal)))],
  [("lean_array_mk",.listToArray),
   ("lean_sarray_size",.byteArraySize),
   ("lean_uint8_dec_eq",.u64Beq)],
  [("lean_array_swap",.arraySwap),
   ("lean_float_sub",(.fp .sub)),
   ("lean_nat_mul",.natMul),
   ("lean_nat_shiftr",(.num .shr))],
  [("lean_byte_array_hash",.hashBytes)],
  [("lean_byte_array_uset",(.runtime (.bytes .set))),
   ("lean_nat_hash",.natHash)],
  [],
  [("lean_string_get_byte_fast",(.runtime (.bytes .get))), ("lean_uint8_xor",(.narrow 8 .bitXor))],
  [("lean_nat_div",.natDiv), ("lean_string_append",(.runtime (.bytes .append))),
   ("lean_float_isfinite",(.floatTest false .lt)),
   ("lean_float_isinf",(.floatTest false .eq))],
  [("lean_string_utf8_get_fast",.decodeChar), ("lean_usize_dec_le",.u64Ule)],
  [],
  [("lean_int_emod",.intEMod)],
  [("lean_byte_array_push",(.runtime (.bytes .push))), ("lean_usize_land",.u64And),
   ("fabs",(.floatAbs false))],
  [("lean_uint8_add",(.narrow 8 .add))],
  [],
  [],
  [("lean_sarray_dec_eq",(.runtime (.bytes .equal))),
   ("lean_uint16_complement",(.narrowNot 16)),
   ("lean_uint32_complement",(.narrowNot 32)),
   ("lean_uint64_complement",.wordNot),
   ("lean_uint64_dec_le",.u64Ule)],
  [("lean_array_pop",.arrayPop),
   ("lean_uint16_mod",(.narrow 16 .mod)),
   ("lean_uint32_mod",.u32Mod),
   ("lean_uint64_mod",.u64Mod),
   ("fabsf",(.floatAbs true))],
  [],
  [("lean_array_size",.arraySize), ("lean_usize_sub",.u64Sub),
   ("lean_float32_beq",(.runtime (.scalarFp .eq)))],
  [("lean_int_sub",(.num .isub)), ("lean_string_utf8_prev",.prevChar),
   ("lean_float32_decLe",(.runtime (.scalarFp .le)))],
  [],
  [("lean_usize_of_nat",.u64OfNat), ("lean_usize_to_nat",(.num .fromWord))],
  [],
  [("lean_nat_trailing_zeros",.natTrailingZeros),
   ("lean_uint16_lor",(.narrow 16 .bitOr)),
   ("lean_uint32_lor",.u32Or),
   ("lean_uint64_lor",.u64Or),
   ("lean_usize_dec_lt",.u64Ult)],
  [("lean_array_uset",.arraySet), ("lean_uint8_dec_le",.u64Ule), ("sqrt",(.fp .sqrt))],
  [("lean_uint16_dec_eq",.u64Beq),
   ("lean_float32_to_usize",(.floatToSmall true 64))],
  [("lean_usize_neg",.wordNeg)],
  [("lean_int_neg",(.num .neg)), ("lean_nat_land",(.num .band))],
  [("lean_uint64_of_nat",.u64OfNat), ("lean_uint64_to_nat",(.num .fromWord))],
  [("lean_float_add",(.fp .add)), ("lean_string_length",(.runtime (.bytes .length)))],
  [("lean_uint64_dec_lt",.u64Ult),
   ("lean_uint32_mix_hash",.hashMix32)]
]⟩

private def leanBodies : Core.IntrinsicTable.Static String := ⟨#[
  [("Bool.toUInt64","lean_bool_to_uint64"),
   ("Sinter.Ir.Slab.baReadU64LE","trjitt_ba_read_u64_le"),
   ("Int16.decEq","lean_int16_dec_eq"),
   ("Bool.toUInt16","lean_bool_to_uint16")],
  [],
  [("Sinter.Ir.Slab.baWriteU32LE","trjitt_ba_write_u32_le")],
  [],
  [("String.Pos.Raw.get'","lean_string_utf8_get_fast"),
   ("Sinter.Ir.Slab.baWriteU16LE","trjitt_ba_write_u16_le"),
   ("String.Slice.Pattern.Internal.memcmpStr","lean_string_memcmp")],
  [("String.Pos.Raw.next'","lean_string_utf8_next_fast")],
  [("String.Pos.Raw.get","lean_string_utf8_get"),
   ("Bool.toUInt32","lean_bool_to_uint32")],
  [],
  [("Int32.ofNat","lean_int32_of_nat"),
   ("String.Pos.Raw.next","lean_string_utf8_next")],
  [("Sinter.Ir.Slab.baWriteU64LE","trjitt_ba_write_u64_le"),
   ("String.getUTF8Byte","lean_string_get_byte_fast"),
   ("String.getUtf8Byte","lean_string_get_byte_fast"),
   ("Int16.ofNat","lean_int16_of_nat")],
  [("Int8.decEq","lean_int8_dec_eq"),
   ("Task.spawn","lean_task_spawn")],
  [("Int64.decEq","lean_int64_dec_eq")],
  [("String.extract","lean_string_utf8_extract_fast"),
   ("Bool.toUInt8","lean_bool_to_uint8"),
   ("String.Pos.Raw.atEnd","lean_string_utf8_at_end"),
   ("Task.get","lean_task_get_own")],
  [("Array.markLinear","lean_array_mark_linear")],
  [("Int64.toInt32","lean_int64_to_int32"),
   ("String.Slice.Pattern.Internal.memcmpStrCompare","lean_string_memcmp_compare"),
   ("String.Pos.Raw.extract","lean_string_utf8_extract")],
  [("Nat.gcd","lean_nat_gcd"),
   ("Task.pure","lean_task_pure")],
  [("Int8.toInt64","lean_int8_to_int64"),
   ("Sinter.Ir.Slab.baReadU32LE","trjitt_ba_read_u32_le")],
  [("String.Slice.Pattern.Internal.memcmpStrLt","lean_string_memcmp_lt"),
   ("panicCore","lean_panic_fn_borrowed")],
  [("Array.propagateMark","lean_array_propagate_mark"),
   ("Sinter.Ir.Slab.baReadU16LE","trjitt_ba_read_u16_le")],
  [("Int32.toInt16","lean_int32_to_int16"),
   ("Int32.abs","lean_int32_abs"),
   ("Int64.abs","lean_int64_abs"),
   ("Int32.toInt64","lean_int32_to_int64")],
  [("Int64.ofNat","lean_int64_of_nat"),
   ("Int16.toInt64","lean_int16_to_int64")],
  -- Both valid and out-of-bounds results follow Lean's exposed list
  -- traversal. Invalid-position panic messages from the C wrapper are
  -- outside the value-level semantics of this fallback.
  [("String.Pos.Raw.get!","lean_string_utf8_get_bang"),
   ("String.Pos.Raw.set","lean_string_utf8_set"),
   ("ByteArray.validateUTF8","lean_string_validate_utf8"),
   ("String.Pos.next","lean_string_utf8_next_fast"),
   ("Thunk.get","lean_thunk_get_own"),
   ("Nat.gcd._unary","lean_nat_gcd")],
  [("Int32.decEq","lean_int32_dec_eq"),
   ("Int8.ofNat","lean_int8_of_nat"),
   ("dbgTrace","lean_dbg_trace")]
]⟩

/-- The USize ABI is the 64-bit word ABI on both native targets. -/
def lookupBuiltinByName? (nm : KName) : Option BuiltinPrim :=
  match nm with
  | .str (.str .anonymous "USize") op => named.find? ("UInt64." ++ op)
  | .str (.str .anonymous "Float32") op => single.find? op <|> named.find? nm.toString
  | .str (.str .anonymous "UInt8") op =>
    (small.find? op).map Prod.fst <|> named.find? nm.toString
  | .str (.str .anonymous "UInt16") op =>
    (small.find? op).map Prod.snd <|> named.find? nm.toString
  | _ => named.find? nm.toString

def lookupBuiltinExternSym? (sym : String) : Option BuiltinPrim :=
  external.find? sym

/-- Both entry points select a ternary operation. Check the ANF evaluator
    through the shared opcode decoder, with arbitrary operand bit patterns. -/
theorem fma32_dispatch (x y z : UInt64) :
    lookupBuiltinByName? (.mkStr2 "Float32" "fma") = some (.runtime (.scalarFp .fma32)) ∧
    lookupBuiltinExternSym? "fmaf" = some (.runtime (.scalarFp .fma32)) ∧
    evalPureRhs 1 [] [] (.runtimeCall (.scalarFp .fma32) [.scalar x,.scalar y,.scalar z]) =
      some (.scalar ((Float32.ofBits x.toUInt32).fma
        (Float32.ofBits y.toUInt32) (Float32.ofBits z.toUInt32)).toBits.toUInt64) :=
  ⟨rfl, rfl, rfl⟩

theorem fma64_dispatch (x y z : UInt64) :
    lookupBuiltinByName? (.mkStr2 "Float" "fma") = some (.runtime (.scalarFp .fma64)) ∧
    lookupBuiltinExternSym? "fma" = some (.runtime (.scalarFp .fma64)) ∧
    evalPureRhs 1 [] [] (.runtimeCall (.scalarFp .fma64) [.scalar x,.scalar y,.scalar z]) =
      some (.scalar ((Float.ofBits x).fma (Float.ofBits y) (Float.ofBits z)).toBits) :=
  ⟨rfl, rfl, rfl⟩

/-- These extern attributes accelerate ordinary Lean definitions. For
    standalone code, compile their kernel bodies. A pure thunk may be
    evaluated again when forced more than once.
    Opaque stubs and unrelated externs still have to pass the extern table. -/
def useLeanBody (n : KName) (symbol : String) : Bool :=
  leanBodies.find? n.toString == some symbol

/-- Special forms have to retain access to unevaluated arguments. Classify
    their heads once, before choosing a reduction or falling back to the
    ordinary declaration. Arity, type and dictionary checks stay in the eraser. -/
inductive ConstOp where
  | other
  | accNdrec
  | accRec
  | accRecOn
  | arrayCasesOn
  | arrayFoldl
  | arrayGetBang
  | arrayGetBangInternal
  | arrayGetD
  | arrayModify
  | arrayRec
  | arrayRecOn
  | bEqBeq
  | bneCall
  | boolAnd
  | boolCasesOn
  | boolFalse
  | boolNdrec
  | boolOr
  | boolRec
  | boolRecOn
  | boolTrue
  | charCasesOn
  | charMk
  | charRec
  | charRecOn
  | charVal
  | classicalChoice
  | decidableCasesOn
  | decidableDecide
  | decidableIntro
  | decidableIsFalse
  | decidableIsTrue
  | decidableRec
  | decidableRecOn
  | diteCall
  | eqNdrec
  | eqNdrec_symm
  | eqRec
  | eqRecOn
  | exceptCasesOn
  | exceptError
  | exceptOk
  | exceptRec
  | exceptRecOn
  | forInForIn
  | forInProof
  | int8ToInt
  | int16ToInt
  | natPred
  | natPow
  | intDecNonneg
  | getElemGetElem
  | getElemOptGetElemBang
  | getElemOptGetElemOpt
  | hAppendHAppend
  | idRun
  | instDecidableEqBitVec
  | instInhabitedUInt32
  | int32ToInt
  | int64ToInt
  | intCasesOn
  | intRec
  | intRecOn
  | intRepr
  | iteCall
  | listCasesOn
  | listCons
  | listFoldl
  | listNil
  | listToArray
  | listToArrayAux
  | listToArrayImpl
  | maxCall
  | minCall
  | natCasesOn
  | natRepr
  | natReprFast
  | natSucc
  | natZero
  | ofScientificOfScientific
  | optionBind
  | optionCasesOn
  | optionNone
  | optionRec
  | optionRecOn
  | optionSome
  | pUnitUnit
  | prodCasesOn
  | prodFst
  | prodMk
  | prodSnd
  | purePure
  | quotCall
  | quotInd
  | quotLift
  | quotMk
  | quotSound
  | stdPreorderPackageToBEq
  | stringContains
  | stringFoldl
  | stringGetUTF8Byte
  | stringGetUtf8Byte
  | stringPush
  | stringSliceCopy
  | stringSliceToString
  | toStringToString
  | unitUnit
  deriving BEq

private def special : Core.IntrinsicTable.Static ConstOp := ⟨#[
  [("GetElem?.getElem!",.getElemOptGetElemBang)],
  [("Except.casesOn",.exceptCasesOn), ("String.Slice.copy",.stringSliceCopy)],
  [("Acc.rec",.accRec),
   ("Array.get!Internal",.arrayGetBangInternal),
   ("Char.rec",.charRec),
   ("PUnit.unit",.pUnitUnit),
   ("Prod.snd",.prodSnd)],
  [("Decidable.isTrue",.decidableIsTrue), ("Option.recOn",.optionRecOn), ("Prod.fst",.prodFst)],
  [("List.foldl",.listFoldl), ("Quot",.quotCall)],
  [],
  [],
  [("Decidable.recOn",.decidableRecOn), ("Prod.casesOn",.prodCasesOn)],
  [("OfScientific.ofScientific",.ofScientificOfScientific), ("dite",.diteCall)],
  [("Char.casesOn",.charCasesOn)],
  [("Bool.rec",.boolRec),
   ("Eq.ndrec",.eqNdrec),
   ("Eq.ndrec_symm",.eqNdrec_symm),
   ("Except.recOn",.exceptRecOn),
   ("List.toArrayAux",.listToArrayAux)],
  [("Decidable.intro",.decidableIntro), ("Option.none",.optionNone),
   ("Int.decNonneg",.intDecNonneg)],
  [("Min.min",.minCall)],
  [("Bool.ndrec",.boolNdrec)],
  [("ForIn'.forIn'",.forInProof)],
  [],
  [("Option.bind",.optionBind)],
  [("Bool.casesOn",.boolCasesOn),
   ("Decidable.isFalse",.decidableIsFalse),
   ("HAppend.hAppend",.hAppendHAppend)],
  [("Eq.recOn",.eqRecOn), ("Int.repr",.intRepr), ("Nat.succ",.natSucc)],
  [("Char.val",.charVal)],
  [("Int.casesOn",.intCasesOn),
   ("Nat.reprFast",.natReprFast),
   ("Option.some",.optionSome),
   ("Prod.mk",.prodMk),
   ("String.Slice.toString",.stringSliceToString)],
  [("Bool.false",.boolFalse), ("Option.rec",.optionRec), ("String.contains",.stringContains)],
  [("Int.recOn",.intRecOn), ("bne",.bneCall)],
  [],
  [("Int32.toInt",.int32ToInt), ("Unit.unit",.unitUnit)],
  [],
  [("Quot.ind",.quotInd)],
  [("Pure.pure",.purePure)],
  [("Except.rec",.exceptRec),
   ("Int8.toInt",.int8ToInt)],
  [("Array.getD",.arrayGetD), ("Nat.repr",.natRepr), ("String.push",.stringPush)],
  [("GetElem?.getElem?",.getElemOptGetElemOpt),
   ("List.toArray",.listToArray),
   ("List.toArrayImpl",.listToArrayImpl)],
  [("Int64.toInt",.int64ToInt),
   ("Nat.casesOn",.natCasesOn),
   ("instInhabitedUInt32",.instInhabitedUInt32)],
  [("Bool.or",.boolOr),
   ("Bool.true",.boolTrue),
   ("String.getUTF8Byte",.stringGetUTF8Byte),
   ("String.getUtf8Byte",.stringGetUtf8Byte)],
  [("List.nil",.listNil), ("Max.max",.maxCall), ("Quot.mk",.quotMk)],
  [("Char.mk",.charMk),
   ("String.foldl",.stringFoldl),
   ("instDecidableEqBitVec",.instDecidableEqBitVec),
   ("ite",.iteCall)],
  [("Acc.recOn",.accRecOn), ("Char.recOn",.charRecOn), ("Quot.sound",.quotSound),
   ("Nat.pred",.natPred)],
  [("Eq.rec",.eqRec)],
  [],
  [("Int16.toInt",.int16ToInt)],
  [("Array.foldl",.arrayFoldl),
   ("Bool.and",.boolAnd),
   ("GetElem.getElem",.getElemGetElem),
   ("List.casesOn",.listCasesOn)],
  [("Array.casesOn",.arrayCasesOn), ("Except.error",.exceptError), ("Int.rec",.intRec)],
  [],
  [("Acc.ndrec",.accNdrec), ("Decidable.rec",.decidableRec), ("Quot.lift",.quotLift)],
  [("Bool.recOn",.boolRecOn)],
  [("BEq.beq",.bEqBeq)],
  [("Array.get!",.arrayGetBang), ("Except.ok",.exceptOk), ("Option.casesOn",.optionCasesOn)],
  [("List.cons",.listCons)],
  [("ToString.toString",.toStringToString)],
  [("ForIn.forIn",.forInForIn)],
  [("Array.recOn",.arrayRecOn),
   ("Classical.choice",.classicalChoice),
   ("Decidable.casesOn",.decidableCasesOn),
   ("Id.run",.idRun),
   ("Nat.zero",.natZero),
   ("Nat.pow",.natPow)],
  [("Array.modify",.arrayModify),
   ("Array.rec",.arrayRec),
   ("Decidable.decide",.decidableDecide),
   ("Std.PreorderPackage.toBEq",.stdPreorderPackageToBEq)]
]⟩

def constOp (key : String) : ConstOp := (special.find? key).getD .other

def builtinTablesValid := special.valid && small.valid && single.valid && named.valid && external.valid && leanBodies.valid

end Sinter.Frontend
