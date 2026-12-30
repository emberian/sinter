/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.CfgStructuring
import Sinter.Core.RepIso

/-! A named four-word view of an input record. These are schema names,
not a claim that a particular program charges a fee. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra
open Core Ir Ir.Slab Perceus

structure PoolState where
  reserveX : UInt64
  reserveY : UInt64
  feeBps : UInt64
  amountIn : UInt64
  deriving BEq, Repr, Inhabited

def PoolState.write (p : PoolState) (b : ByteArray) (i : Nat) : ByteArray :=
  let b := baWriteU64LE b i p.reserveX
  let b := baWriteU64LE b (i+8) p.reserveY
  let b := baWriteU64LE b (i+16) p.feeBps
  baWriteU64LE b (i+24) p.amountIn

def readPool (b : ByteArray) (i : Nat) : PoolState :=
  ⟨baReadU64LE b i, baReadU64LE b (i+8), baReadU64LE b (i+16), baReadU64LE b (i+24)⟩

theorem read_write_pool (p : PoolState) (b : ByteArray) (i : Nat) (h : i+32 ≤ b.size) :
    readPool (p.write b i) i = p := by
  unfold PoolState.write readPool
  simp (disch := (try simp only [baWriteU64LE_size]); omega) only
    [baReadU64LE_write_disjoint,baReadU64LE_write_self]

theorem pool_preserves_other_bytes (p : PoolState) (b : ByteArray) (i j : Nat)
    (out : j < i ∨ i+32 ≤ j) : (p.write b i).get! j = b.get! j := by
  unfold PoolState.write
  repeat rw [baWriteU64LE_get!_out _ _ _ _ (by omega)]

def PoolState.bytes (p : PoolState) := p.write ⟨Array.replicate 32 0⟩ 0

@[simp] theorem PoolState.size_bytes (p : PoolState) : p.bytes.size = 32 := by
  simp only [bytes,write,baWriteU64LE_size]
  rfl

private def decodeByte : PureVal → UInt8
  | .scalar n => n.toUInt8
  | _ => 0

private def encodeByte (b : UInt8) : PureVal := .scalar b.toUInt64

private theorem decode_encode (xs : List UInt8) :
    (xs.map encodeByte).map decodeByte = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ih,encodeByte,decodeByte,UInt8.toUInt8_toUInt64]

private def isByte : PureVal → Bool
  | .scalar n => n < 256
  | _ => false

private def packBytes (b : ByteArray) := b.data.toList.map encodeByte

private def unpackBytes (xs : List PureVal) : Option PoolState :=
  if xs.length == 32 && xs.all isByte then
    some (readPool ⟨(xs.map decodeByte).toArray⟩ 0)
  else none

private theorem packSize (b : ByteArray) : (packBytes b).length = b.size := by
  simp only [packBytes,List.length_map,Array.length_toList]
  rfl

private theorem unpack_pack (b : ByteArray) (h : b.size = 32) :
    unpackBytes (packBytes b) = some (readPool b 0) := by
  have valid (xs : List UInt8) : (xs.map encodeByte).all isByte = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hi : x.toUInt64 < 256 := x.toNat_lt_size
      simp only [List.map_cons,List.all_cons,ih,encodeByte,isByte,hi,decide_true,Bool.and_true]
  unfold unpackBytes
  rw [packSize,h]
  simp only [packBytes,valid,beq_self_eq_true,Bool.and_true,↓reduceIte,decode_encode,Array.toArray_toList]

/-- Actual little-endian bytes, one byte per scalar slot. Malformed
representations (including noncanonical byte scalars) are rejected. -/
def poolIso : RepIso PoolState where
  width := 32
  box p := .ctor 0 [.scalar p.reserveX,.scalar p.reserveY,.scalar p.feeBps,.scalar p.amountIn]
  pack p := packBytes p.bytes
  unpack := unpackBytes
  size p := (packSize p.bytes).trans p.size_bytes
  cancel p := (unpack_pack p.bytes p.size_bytes).trans
    (congrArg some (read_write_pool p ⟨Array.replicate 32 0⟩ 0 (by decide)))

private def viewOf (b : ByteArray) : ArenaView := ⟨0,31,32,b⟩

def PoolState.view (p : PoolState) := viewOf (p.write ⟨Array.replicate 48 0⟩ 0)

private theorem fields (b : ByteArray) :
    PoolState.mk ((viewOf b).readMasked .w64 true 0 0) ((viewOf b).readMasked .w64 true 0 8)
      ((viewOf b).readMasked .w64 true 0 16) ((viewOf b).readMasked .w64 true 0 24) =
      readPool b 0 := by
  simp [readPool,ArenaView.readMasked,ArenaView.maskedOff,viewOf]

theorem pool_loads (p : PoolState) :
    PoolState.mk (p.view.readMasked .w64 true 0 0) (p.view.readMasked .w64 true 0 8)
      (p.view.readMasked .w64 true 0 16) (p.view.readMasked .w64 true 0 24) = p :=
  (fields (p.write ⟨Array.replicate 48 0⟩ 0)).trans
    (read_write_pool p ⟨Array.replicate 48 0⟩ 0 (by decide))

/-- Read the elaborated straight-line part of one block. Explicit edges
remain attached to a single terminator. Live values are propagated across
edges, including back edges, before unused scalar writes are dropped. -/
structure Code where
  ops : List SinterSlot
  flow : Flow
  deriving Inhabited

private def splitBlock : SRegion → Option Code
  | .seq (.step (.set a)) tail => do
    let t ← splitBlock tail
    let e ← match a.src with
      | .compute => some a.expr
      | .low r => some (.mov .i64 r)
      | .saved => none
    return {t with ops := e.slot a.dst :: t.ops}
  | .seq (.effect op) tail => do
    let t ← splitBlock tail
    return {t with ops := op :: t.ops}
  | .step (.edge e) => some ⟨[],.jump e.target.toNat⟩
  | .branch c (.step (.edge a)) (.step (.edge b)) _ =>
    some ⟨[],.test c a.target.toNat b.target.toNat⟩
  | .effect (.ret _ 0 _) => some ⟨[],.exit⟩
  | _ => none

def Graph.code (g : Graph) : Option (Array Code) :=
  (Array.range g.func.blocks.size).mapM fun i =>
    splitBlock (elaborateRegion g.func.numRegs.toNat (block g.func i.toUInt16))

abbrev Live := UInt64

def mark (r : VReg) : Live := 1 <<< r.toUInt64

def Code.after (b : Code) (live : Array Live) : Live :=
  match b.flow with
  | .exit => mark 0
  | .jump t => live[t]!
  | .test c y n => mark c ||| live[y]! ||| live[n]!
  | .next => 0

private def demand (op : SinterSlot) (out : Live) : Option Live :=
  let write := fun (d : VReg) (reads : Live) (safe : Bool) =>
    if safe && out &&& mark d == 0 then none else some ((out &&& ~~~(mark d)) ||| reads)
  match op with
  | .const64 _ d _ => write d 0 true
  | .mov _ d s => write d (mark s) true
  | .alu op d a b => write d (mark a ||| mark b) (totalAlu op)
  | .aluImm op d a _ => write d (mark a) (totalAlu op)
  | .cmp _ _ d a b => write d (mark a ||| mark b) true
  | .sliceLoad _ _ d _ a _ _ => write d (mark a) false
  | .sliceStore _ _ _ a v _ _ => some (out ||| mark a ||| mark v)
  | _ => some (~~~0)

def Code.prune (b : Code) (live : Array Live) : Live × Code :=
  let (l,ops) := b.ops.foldr (fun op (out,rest) =>
    match demand op out with
    | none => (out,rest)
    | some ins => (ins,op::rest)) (b.after live,[])
  (l,{b with ops})

def clean (bs : Array Code) : Option (Array Live × Array Code) := do
  let mut l := Array.replicate bs.size (0 : Live)
  -- Each strict round adds at least one register at one block.
  for _ in [:64*bs.size+1] do
    let next := bs.map fun b => (b.prune l).1
    if next == l then return (l,bs.map fun b => (b.prune l).2)
    l := next
  none

end Sinter.MegaGhidra
