/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.CfgStructuring
import Sinter.Backend.Arm64
import Sinter.Backend.X64

/-! Integer leaf functions. A flag consumer is fused with its producer.
An incoming edge into the second half is rejected at link time. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra.Native
open Ir Ir.Slab Backend

private def relative (base bits x scale : Nat) : Option Nat := do
  let size := 2^bits
  if x < size / 2 then return base + x*scale
  guard ((size-x)*scale ≤ base)
  return base - (size-x)*scale

private def condition (arm : Bool) (cc : Nat) : Option CmpCond :=
  [CmpCond.eq,.ne,.ult,.ule,.ugt,.uge,.slt,.sle,.sgt,.sge].find? fun c =>
    (if arm then (Arm64.armCondCode c).toNat else (X64.x64CondCode c).toNat) == cc

private def byte (b : ByteArray) (i : Nat) := (b.data[i]?.getD 0).toNat
private def word (b : ByteArray) (i : Nat) := (baReadU32LE b i).toNat

private structure Decoded where
  stop : Nat
  ops : List SinterSlot
  flow : Flow := .next

private def flags (b : ByteArray) (arm small : Bool) (i : Nat) (ops : List SinterSlot)
    (x y : VReg) : Option Decoded := do
  let w := word b i
  let op := byte b i
  let op2 := byte b (i+1)
  let j ← if arm && w &&& 0xff000010 == 0x54000000 then do
      pure (w%16, i+4, ← relative i 19 (w/32%2^19) 4)
    else if !arm && op/16 == 7 then do
      pure (op%16, i+2, ← relative (i+2) 8 op2 1)
    else if !arm && op == 15 && op2/16 == 8 then do
      pure (op2%16, i+6, ← relative (i+6) 32 (word b (i+2)) 1)
    else pure (16, i, 0)
  let (code,stop,target) := j
  guard (code < 16)
  if let some cc := condition arm code then
    return ⟨stop,ops ++ [.cmp cc small 35 x y],.test 35 target stop⟩
  if arm && code ≥ 14 then return ⟨stop,ops,.jump target⟩
  -- CMP is subtraction. OF = sign ((x xor y) and (x xor result)).
  -- For TEST, the operands supplied here are (x and y, 0).
  let sub := SinterSlot.alu (if small then .sub32 else .sub64) 38 x y
  let msb := SinterSlot.aluImm .lshr64 35 38 (if small then 31 else 63)
  let branch := fun (flip : Bool) =>
    if flip then Flow.test 35 stop target else Flow.test 35 target stop
  if (arm && code/2 == 2) || (!arm && code/2 == 4) then
    return ⟨stop,ops ++ [sub,msb],branch (code%2 == 1)⟩
  if (arm && code/2 == 3) || (!arm && code/2 == 0) then
    return ⟨stop,ops ++ [sub,.alu .xor64 39 x y,.alu .xor64 38 x 38,
      .alu (if small then .and32 else .and64) 38 38 39,msb],branch (code%2 == 1)⟩
  guard (!arm && code/2 == 5)
  let parity := [4,2,1].flatMap fun n =>
    [SinterSlot.aluImm .lshr64 39 38 n,.alu .xor64 38 38 39]
  return ⟨stop,ops ++ [sub] ++ parity ++ [.aluImm .and64 35 38 1],branch (code%2 == 0)⟩

private def aluWidth (wide : Bool) (op : AluOp) : AluOp :=
  if wide then op else
  match op with
  | .add64 => .add32 | .sub64 => .sub32 | .and64 => .and32
  | .or64 => .or32 | .xor64 => .xor32 | .mul64 => .mul32
  | .shl64 => .shl32 | .lshr64 => .lshr32 | .ashr64 => .ashr32
  | k => k

private def rotate (wide left : Bool) (d x : VReg) (n : Nat) : List SinterSlot :=
  let k := if wide then 64 else 32
  let r := if left then k-n%k else n%k
  [.aluImm (aluWidth wide .lshr64) 36 x r.toUInt32,
   .aluImm (aluWidth wide .shl64) 37 x (k-r).toUInt32,
   .alu (aluWidth wide .or64) d 36 37]

private def x86 (b : ByteArray) (i : Nat) : Option Decoded := do
  let p := byte b i
  if p == 0xc3 then return ⟨i+1,[],.exit⟩
  if p == 0x90 then return ⟨i+1,[],.next⟩
  if p == 0xeb then return ⟨i+2,[],.jump (← relative (i+2) 8 (byte b (i+1)) 1)⟩
  if p == 0xe9 then return ⟨i+5,[],.jump (← relative (i+5) 32 (word b (i+1)) 1)⟩
  let rex := if p/16 == 4 then p else 0
  let wide := decide (rex%16 ≥ 8)
  let j := if rex == 0 then i else i+1
  let op := byte b j
  let ext := byte b (j+1)
  let more := op == 15
  let k := if more then j+3 else j+2
  let m := byte b (k-1)
  let field := m/8%8
  let r := (field + (rex/4%2)*8).toUInt16
  let d := (m%8 + (rex%2)*8).toUInt16
  let mode := m/64
  if 0xb8 ≤ op && op < 0xc0 then
    let dst := (op%8 + (rex%2)*8).toUInt16
    let v := if wide then baReadU64LE b (j+1) else (baReadU32LE b (j+1)).toUInt64
    return ⟨j+(if wide then 9 else 5),[.const64 .i64 dst v],.next⟩
  if mode != 3 then
    guard ((op == 0x8b || op == 0x89) || (more && ext == 0xb6))
    guard (!(mode == 0 && m%8 == 5))
    let sib := m%8 == 4
    let sb := byte b k
    guard (!sib || mode != 0 || sb%8 != 5)
    let base := if sib then (sb%8 + rex%2*8).toUInt16 else d
    let idx := (sb/8%8 + rex/2%2*8).toUInt16
    let disp := k + (if sib then 1 else 0)
    let stop := disp + (if mode == 1 then 1 else if mode == 2 then 4 else 0)
    let offset := if mode == 1 then (Int8.ofUInt8 (byte b disp).toUInt8).toInt32.toUInt32
                  else if mode == 2 then baReadU32LE b disp else 0
    let indexed := sib && idx != 4
    let pre : List SinterSlot := if indexed then
      [.aluImm .shl64 36 idx (sb/64).toUInt32, .alu .add64 36 36 base] else []
    let a := if indexed then 36 else base
    let w := if more then MemWidth.w8 else if wide then .w64 else .w32
    return ⟨stop,pre ++ [.aluImm .add64 36 a offset, if op == 0x89 then
      .sliceStore w 0 0 36 r 0 0 else .sliceLoad w true r 0 36 0 0],.next⟩
  if more then
    guard (ext == 0xaf)
    return ⟨k,[.alu (aluWidth wide .mul64) r r d],.next⟩
  if op == 0x39 || op == 0x3b then
    return ← flags b false (!wide) k [] (if op == 0x39 then d else r) (if op == 0x39 then r else d)
  if op == 0x85 then
    return ← flags b false (!wide) k [.alu (aluWidth wide .and64) 36 d r,.const64 .i64 37 0] 36 37
  if op == 0x89 || op == 0x8b then
    let (x,y) := if op == 0x89 then (d,r) else (r,d)
    return ⟨k,[if wide then .mov .i64 x y else .aluImm .zext32 x y 0],.next⟩
  if op == 0xc7 && field == 0 then
    let v := baReadU32LE b k
    return ⟨k+4,[.const64 .i64 d (if wide then Core.ScopedAeGraph.sx v else v.toUInt64)],.next⟩
  if op == 0xc1 || op == 0xd1 then
    let n := if op == 0xd1 then 1 else byte b k
    let stop := if op == 0xd1 then k else k+1
    if field ≤ 1 then return ⟨stop,rotate wide (field == 0) d d n,.next⟩
    let a ← match field with
      | 4 => some AluOp.shl64 | 5 => some .lshr64 | 7 => some .ashr64 | _ => none
    return ⟨stop,[.aluImm (aluWidth wide a) d d n.toUInt32],.next⟩
  let imm := op == 0x83 || op == 0x81
  let dec := op == 0xff && field ≤ 1
  let stop := if imm then k+(if op == 0x83 then 1 else 4) else k
  let u := if dec then 1 else if op == 0x83 then
    (Int8.ofUInt8 (byte b k).toUInt8).toInt32.toUInt32 else baReadU32LE b k
  if imm && field == 7 then
    return ← flags b false (!wide) stop [.const64 .i64 36 (Core.ScopedAeGraph.sx u)] d 36
  guard (imm || dec || (op < 0x38 && (op%8 == 1 || op%8 == 3)))
  let kind := if dec then (if field == 0 then 0 else 5) else if imm then field else op/8
  let a ← match kind with
    | 0 => some AluOp.add64 | 1 => some .or64 | 4 => some .and64
    | 5 => some .sub64 | 6 => some .xor64 | _ => none
  let (x,y) := if !imm && !dec && op%8 == 3 then (r,d) else (d,r)
  let act := if imm || dec then SinterSlot.aluImm (aluWidth wide a) x x u
             else if x == y && (a == .xor64 || a == .sub64) then .const64 .i64 x 0
             else .alu (aluWidth wide a) x x y
  let tailOp := byte b stop
  if tailOp/16 == 7 || (tailOp == 15 && byte b (stop+1)/16 == 8) then
    -- Only ZF is reconstructed from the result of arithmetic.
    let cc := if tailOp == 15 then byte b (stop+1)%16 else tailOp%16
    guard (cc == 4 || cc == 5)
    return ← flags b false (!wide) stop [act,.const64 .i64 37 0] x 37
  return ⟨stop,[act],.next⟩

private def arm (b : ByteArray) (i : Nat) : Option Decoded := do
  let w := word b i
  let next := i+4
  let wide := decide (w ≥ 2^31)
  let d := (w%32).toUInt16
  let n := (w/32%32).toUInt16
  let m := (w/65536%32).toUInt16
  if w == 0xd65f03c0 then return ⟨next,[],.exit⟩
  if w == 0xd503201f then return ⟨next,[],.next⟩
  if w/2^26 == 5 then return ⟨next,[],.jump (← relative i 26 (w%2^26) 4)⟩
  if w &&& 0x7e000000 == 0x34000000 || w &&& 0x7e000000 == 0x36000000 then
    guard (d != 31)
    let test := w/2^25%2 == 1
    let bits := if test then 14 else 19
    let target ← relative i bits (w/32%2^bits) 4
    let bit := (w/2^31*32 + w/2^19%32).toUInt64
    let ops : List SinterSlot := if test then
      [.const64 .i64 36 ((1 : UInt64) <<< bit),.alu .and64 35 d 36]
      else if wide then [] else [.aluImm .zext32 35 d 0]
    let r := if !test && wide then d else 35
    return ⟨next,ops,if w/2^24%2 == 1 then .test r target next else .test r next target⟩
  let top := w &&& 0x7f800000
  let h := (w/2^21%4)*16
  if top == 0x52800000 || top == 0x72800000 then
    guard (d != 31 && (wide || h < 32))
    let v := (w/32%65536).toUInt64 <<< h.toUInt64
    if top == 0x52800000 then return ⟨next,[.const64 .i64 d v],.next⟩
    let mask := ~~~((65535 : UInt64) <<< h.toUInt64)
    return ⟨next,[.const64 .i64 36 mask,.alu (aluWidth wide .and64) d d 36,
      .const64 .i64 36 v,.alu (aluWidth wide .or64) d d 36],.next⟩
  if w &&& 0x3fc00000 == 0x39400000 || w &&& 0x3fc00000 == 0x39000000 then
    guard (n != 31 && d != 31)
    let size := w/2^30
    let width := [MemWidth.w8,.w16,.w32,.w64][size]!
    let off := ((w/1024%4096)*2^size).toUInt32
    return ⟨next,[if w/2^22%2 == 1 then .sliceLoad width true d 0 n 0 off
      else .sliceStore width 0 0 n d 0 off],.next⟩
  if w &&& 0xffe0ec00 == 0xf8606800 then
    guard (n != 31 && m != 31 && d != 31)
    let scale : UInt32 := if w/4096%2 == 1 then 3 else 0
    return ⟨next,[.aluImm .shl64 36 m scale,.alu .add64 36 n 36,
      .sliceLoad .w64 true d 0 36 0 0],.next⟩
  if w &&& 0xffc0fc00 == 0xd340fc00 then
    guard (d != 31 && n != 31)
    return ⟨next,[.aluImm .lshr64 d n (w/1024/64%64).toUInt32],.next⟩
  let pattern := w &&& 0x7fe0fc00
  if pattern == 0x2a000000 && n == 31 then
    guard (d != 31 && m != 31)
    return ⟨next,[if wide then .mov .i64 d m else .aluImm .zext32 d m 0],.next⟩
  guard (n != 31)
  if top == 0x11000000 || top == 0x51000000 || top == 0x71000000 then
    let u := ((w/1024%4096) * (if w/2^22%2 == 1 then 4096 else 1)).toUInt32
    if top == 0x71000000 && d == 31 then
      return ← flags b true (!wide) next [.const64 .i64 36 u.toUInt64] n 36
    guard (d != 31)
    let a := if top == 0x11000000 then AluOp.add64 else .sub64
    let op := SinterSlot.aluImm (aluWidth wide a) d n u
    if top == 0x71000000 then
      guard (word b next % 16 ≤ 1)
      return ← flags b true (!wide) next [op,.const64 .i64 37 0] d 37
    return ⟨next,[op],.next⟩
  guard (m != 31)
  if pattern == 0x6b000000 && d == 31 then return ← flags b true (!wide) next [] n m
  guard (d != 31)
  if (w &&& 0xffe00000 == 0x93c00000 || w &&& 0xffe00000 == 0x13800000) && m == n then
    guard (wide || w/1024%64 < 32)
    return ⟨next,rotate wide false d n (w/1024%64),.next⟩
  let a ← match pattern with
    | 0x0b000000 => some AluOp.add64 | 0x4b000000 => some .sub64
    | 0x0a000000 => some .and64 | 0x2a000000 => some .or64
    | 0x4a000000 => some .xor64 | 0x1b007c00 => some .mul64
    | _ => none
  return ⟨next,[.alu (aluWidth wide a) d n m],.next⟩

def lift (isa : ISA) (b : ByteArray) : Except String Graph := do
  let mut pc := 0
  let mut rows := #[]
  for _ in [:b.size] do
    if pc == b.size then break
    let some r := (if isa == .x64 then x86 else arm) b pc
      | throw s!"unsupported instruction or unresolved flags at byte {pc}"
    if r.stop > b.size || r.stop ≤ pc then throw s!"truncated instruction at byte {pc}"
    rows := rows.push (Row.mk pc r.ops r.flow)
    pc := r.stop
  link isa rows

end Sinter.MegaGhidra.Native
