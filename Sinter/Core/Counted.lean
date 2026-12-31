/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

/-! A counted, in-place word map. One arena is both source and destination.
The input snapshot and the private slice of scalar operands have distinct
storage. No cache entry, SSA register or observation is used as scratch.
The source loop, including its fuel charge, survives scheduling. -/
set_option autoImplicit false
namespace Sinter.Core
open Sinter.Ir Sinter.Ir.Slab Sinter.Isa.FloatSimd

namespace Counted

inductive Op where
  | xor | and | or | add | sub
  deriving BEq, Inhabited, Repr

def Op.scalar : Op → UInt64 → UInt64 → UInt64
  | .xor => (· ^^^ ·)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .add => (· + ·)
  | .sub => (· - ·)

def Op.vector : Op → FpSimdOp
  | .xor => .v128Xor
  | .and => .v128And
  | .or => .v128Or
  | .add => .i64x2Add
  | .sub => .i64x2Sub

structure Loop where
  view : UInt16
  count : VReg
  op : Op
  operands : Array VReg
  /-- Byte displacement to the first payload word in this view. -/
  offset : UInt32 := 0
  width : Nat := 1
  packed : Bool := false
  hoisted : Bool := false
  deriving Inhabited, Repr

abbrev Slice := Array UInt64
abbrev Cursor := Nat × ByteArray

def times {α : Type} (f : α → α) : Nat → α → α
  | 0, s => s
  | n+1, s => times f n (f s)

def scalar (op : Op) (keys : Slice) (x : UInt64) :=
  keys.foldl op.scalar x

def vector (op : Op) (keys : Slice) (x y : UInt64) :=
  keys.foldl (fun p k =>
    (evalFpSimdCode op.vector.code p.1 p.2 k k 0 0 0).getD (0,0)) (x,y)

def one (op : Op) (src : ByteArray) (keys : Slice) (s : Cursor) : Cursor :=
  (s.1+8,baWriteU64LE s.2 s.1 (scalar op keys (baReadU64LE src s.1)))

def pair (op : Op) (src : ByteArray) (keys : Slice) (s : Cursor) : Cursor :=
  let p := vector op keys (baReadU64LE src s.1) (baReadU64LE src (s.1+8))
  (s.1+16,baWriteU64LE (baWriteU64LE s.2 s.1 p.1) (s.1+8) p.2)

def tile (l : Loop) (src : ByteArray) (keys : Slice) : Cursor → Cursor :=
  if l.packed then times (pair l.op src keys) (l.width/2)
  else times (one l.op src keys) l.width

/-- Local binding allocates the operand slice on every tile. A hoisted
binding shares the same immutable slice across all iterations. -/
def main (l : Loop) (src : ByteArray) (regs : Array UInt64) : Cursor → Cursor :=
  if l.hoisted then
    let keys := l.operands.map (rdReg regs)
    tile l src keys
  else fun s => tile l src (l.operands.map (rdReg regs)) s

def mapView (l : Loop) (regs : Array UInt64) (v : ArenaView) : ArenaView :=
  let n := min (rdReg regs l.count).toNat ((v.bytes.size - l.offset.toNat) / 8)
  let cur := times (main l v.bytes regs) (n / l.width) (l.offset.toNat,v.bytes)
  let out := times (one l.op v.bytes (l.operands.map (rdReg regs))) (n % l.width) cur
  { v with bytes := out.2 }

def cost (l : Loop) (s : ExecState) := (rdReg s.regs l.count).toNat + 1

def update (l : Loop) (s : ExecState) : ExecState :=
  {s with arenas := s.arenas.modify l.view.toNat (mapView l s.regs)}

def run (l : Loop) (n : Nat) (s : ExecState) : Option (Nat × StepOutcome) :=
  if cost l s ≤ n then some (n - cost l s,.next (update l s)) else none

end Counted
end Sinter.Core
