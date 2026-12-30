/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.CfgStructuring

/-! Closed sBPF v3 windows for the standalone driver. The VM adapter
in SbpfLifter uses these same fragments, row expansion and CFG linker. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra.Sbpf
open Sinter.Core Sinter.Ir Sinter.Ir.Slab

inductive Arg where
  | reg (r : UInt8)
  | lit (v : UInt64)

def Arg.bind (d : VReg) : Arg → SinterSlot
  | .reg r => .mov .i64 d r.toUInt16
  | .lit v => .const64 .i64 d v

/-- Locals 31 and 32 bind the two operands, 33 holds a predicate.
Memory effects carry the original base. The displacement is signed. -/
structure Fragment where
  op : Option SRegion := none
  a : Arg := .lit 0
  b : Arg := .lit 0
  disp : Int16 := 0
  flow : Flow := .next
  slots : Nat := 1

inductive WordOp where
  | add | sub | mul | div | or | and | lsh | rsh | neg | mod | xor | mov | arsh
  deriving BEq

inductive Condition where
  | eq | gt | ge | set | ne | sgt | sge | lt | le | slt | sle

def arithmetic (op : WordOp) (d : UInt8) (b : Arg) : Fragment :=
  let e : Expr := match op with
    | .add => .bin .add64 31 32
    | .sub => .bin .sub64 31 32
    | .mul => .bin .mul64 31 32
    | .div => .bin .udiv64 31 32
    | .mod => .bin .urem64 31 32
    | .or => .bin .or64 31 32
    | .and => .bin .and64 31 32
    | .xor => .bin .xor64 31 32
    | .lsh => .bin .shl64 31 32
    | .rsh => .bin .lshr64 31 32
    | .arsh => .bin .ashr64 31 32
    | .mov => .mov .i64 32
    | .neg => .bin .sub64 32 31
  {op := some (scalar d.toUInt16 e), a := .reg d, b := if op == .neg then .lit 0 else b}

def condition : Condition → Expr
  | .eq => .cmp .eq false 31 32
  | .ne => .cmp .ne false 31 32
  | .gt => .cmp .ugt false 31 32
  | .ge => .cmp .uge false 31 32
  | .lt => .cmp .ult false 31 32
  | .le => .cmp .ule false 31 32
  | .sgt => .cmp .sgt false 31 32
  | .sge => .cmp .sge false 31 32
  | .slt => .cmp .slt false 31 32
  | .sle => .cmp .sle false 31 32
  | .set => .bin .and64 31 32

def branch (pc : Nat) (c : Condition) (d : UInt8) (off : Int16) (b : Arg) : Fragment :=
  {op := some (scalar 33 (condition c)), a := .reg d, b,
   flow := .test 33 (((pc : Int) + 1 + off.toInt).toNat) (pc+1)}

def store (w : Ir.MemWidth) (base : UInt8) (off : Int16) (b : Arg) : Fragment :=
  {op := some (.effect (.sliceStore w 0 0 base.toUInt16 32 0 0)), b, disp := off}

private def address (base : VReg) (off : Int16) (k : VReg → UInt32 → SinterSlot) :
    List SinterSlot :=
  if off.toInt < 0 then [.aluImm .add64 34 base off.toInt32.toUInt32, k 34 0]
  else [k base off.toUInt16.toUInt32]

def Fragment.row (f : Fragment) (pc : Nat) : Except String Row := do
  let ops ← match f.op with
    | none => pure []
    | some (.step (.set a)) =>
      let reads := a.expr.reads
      pure ((if reads.contains 31 then [f.a.bind 31] else []) ++
        (if reads.contains 32 then [f.b.bind 32] else []) ++ [a.expr.slot a.dst])
    | some (.effect (.sliceLoad w z d v r t _)) =>
      pure (address r f.disp fun x k => .sliceLoad w z d v x t k)
    | some (.effect (.sliceStore w o v r d t _)) =>
      pure (f.b.bind 32 :: address r f.disp fun x k => .sliceStore w o v x d t k)
    | _ => throw "invalid instruction region"
  return ⟨pc,ops,f.flow⟩

private def wordOp : Nat → Option WordOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .div
  | 4 => some .or | 5 => some .and | 6 => some .lsh | 7 => some .rsh
  | 8 => some .neg | 9 => some .mod | 10 => some .xor | 11 => some .mov
  | 12 => some .arsh | _ => none

private def jumpCond : Nat → Option Condition
  | 1 => some .eq | 2 => some .gt | 3 => some .ge | 4 => some .set
  | 5 => some .ne | 6 => some .sgt | 7 => some .sge | 10 => some .lt
  | 11 => some .le | 12 => some .slt | 13 => some .sle | _ => none

/-- Decode one supported instruction. Check both raw register fields even
when an opcode ignores one. Only stores may use r10 as the destination.
The second LDDW slot contributes just its high word and a zero opcode. -/
private def readFragment (bytes : ByteArray) (pc : Nat) : Option Fragment := do
  let pos := 8 * pc
  guard (pos + 8 ≤ bytes.size)
  let op := bytes[pos]!.toNat
  let regs := bytes[pos+1]!
  let d := regs &&& 15
  let r := regs >>> 4
  let off := Int16.ofUInt16 (baReadU16LE bytes (pos+2))
  let imm := baReadU32LE bytes (pos+4)
  let lit := Arg.lit (Int64.ofInt (Int32.ofUInt32 imm).toInt).toUInt64
  let cls := op % 8
  guard (r ≤ 10 && (d < 10 || (d == 10 && (cls == 2 || cls == 3))))
  if op == 0x95 then return {flow := .exit}
  if op == 0x18 then
    guard (pos + 16 ≤ bytes.size && bytes[pos+8]! == 0)
    let v := imm.toUInt64 ||| ((baReadU32LE bytes (pos+12)).toUInt64 <<< 32)
    return {op := some (scalar d.toUInt16 (.lit .i64 v)), slots := 2}
  if 0x60 ≤ op && op < 0x80 then
    let w : Ir.MemWidth := match (op / 8) % 4 with
      | 0 => .w32 | 1 => .w16 | 2 => .w8 | _ => .w64
    if cls == 1 then
      return {op := some (.effect (.sliceLoad w true d.toUInt16 0 r.toUInt16 0 0)), disp := off}
    if cls == 2 || cls == 3 then return store w d off (if cls == 2 then lit else .reg r)
  let isReg := op % 16 ≥ 8
  let b := if isReg then Arg.reg r else lit
  if cls == 7 then
    let a ← wordOp (op / 16)
    if isReg then guard (a != .neg)
    else
      if a == .div || a == .mod then guard (imm != 0)
      if a == .lsh || a == .rsh || a == .arsh then guard (imm < 64)
    return arithmetic a d b
  guard (cls == 5)
  let target := (pc : Int) + 1 + off.toInt
  guard (0 ≤ target && target.toNat < bytes.size / 8)
  if op == 5 then return {flow := .jump target.toNat}
  return branch pc (← jumpCond (op / 16)) d off b

/-- Only instruction starts create rows. The linker rejects targets inside
LDDW, missing fallthrough successors and edges outside the window. -/
def liftBytes (bytes : ByteArray) : Except String Graph := do
  unless bytes.size > 0 && bytes.size % 8 == 0 do throw "invalid sBPF text length"
  let mut rows := #[]
  let mut next := 0
  for pc in [:bytes.size / 8] do
    if pc < next then continue
    let some f := readFragment bytes pc | throw s!"invalid or unsupported sBPF v3 slot {pc}"
    rows := rows.push (← f.row pc)
    next := pc + f.slots
  link .sbpf rows

end Sinter.MegaGhidra.Sbpf
