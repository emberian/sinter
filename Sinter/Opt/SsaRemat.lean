/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.SsaFlow

/-! Split scalar literals while building native SSA, before observation
PCs and live maps are published. The checked middle end and the allocator
both consume the resulting ordinary SSA definitions. -/
set_option autoImplicit false
namespace Sinter.Opt.Remat
open Sinter.Ir Sinter.Backend

private def boundary : SinterSlot → Bool
  | .call .. => true
  | s => s.isTerminator

-- The first use segment reuses the original name. Subsequent segments
-- each need one new name, regardless of the number of uses in them.
private structure Literal where
  born : Nat
  word : UInt64
  last : Nat := 0
  segments : Nat := 0

/-- One use segment reuses the original name, even if it moves across
    an edge. A single segment in the definition's epoch stays untouched.
    A successful reservation accounts for every additional segment. -/
private def Literal.reserve (l : Literal) (room : Nat) :
    Option { left : Nat // left + (l.segments - 1) = room } :=
  if l.segments == 0 || (l.segments == 1 && l.last == l.born) then none
  else if h : l.segments - 1 ≤ room then some ⟨room - (l.segments - 1), Nat.sub_add_cancel h⟩
  else none

/-- Reserve names for whole literal lifetimes. Keeping a literal intact
    leaves its definition and all its uses on the original register. -/
private def candidates (f : SinterFunc) (ss : List SinterSlot) (room : Nat) :
    Option (Array (Option UInt64)) := Id.run do
  let mut epoch := 1
  let mut defs := Array.replicate f.numRegs.toNat (none : Option Literal)
  -- A dominating block can appear after a use in layout order.
  for s in ss do
    if let .const64 ty d word := s then
      if ty matches .i8 | .i16 | .i32 | .i64 then
        defs := defs.setIfInBounds d.toNat (some { born := epoch, word })
    if boundary s then epoch := epoch + 1
  if epoch ≤ 2 then return none
  epoch := 1
  let mut crossed := false
  for s in ss do
    for x in slotUses f s do
      let some lit := defs[x.toNat]?.join | continue
      if lit.last != epoch then
        if lit.born != epoch then crossed := true
        defs := defs.set! x.toNat (some {lit with last := epoch, segments := lit.segments + 1})
    if boundary s then epoch := epoch + 1
  if !crossed then return none
  let mut split := Array.replicate f.numRegs.toNat (none : Option UInt64)
  let mut remaining := room
  let mut changed := false
  -- Stable register order. Skipping an expensive split must not exclude
  -- a later cheap one or a zero-growth move after saturation.
  for lit in defs, i in [:defs.size] do
    let some l := lit | continue
    let some left := l.reserve remaining | continue
    remaining := left.val
    split := split.set! i (some l.word)
    changed := true
  return if changed then some split else none

/-- The argument slab may alias another edge, a block's parameter list
or a jump table. Append a private slice only for changed actuals. -/
private def actuals (f : SinterFunc) (read : VReg → VReg) (slab : ByteArray)
    (off : UInt16) (count : UInt8) : Option (ByteArray × UInt16) := do
  let xs ← f.getArgs off count
  if !xs.any (fun x => read x != x) then return (slab,off)
  let start := slab.size / 2
  guard (start + xs.length ≤ 65535)
  let out := xs.foldl (init := slab) fun b x =>
    let r := read x
    (b.push r.toUInt8).push (r >>> 8).toUInt8
  return (out,start.toUInt16)

private def rewrite (f : SinterFunc) (r : VReg → VReg) (a : ByteArray)
    (s : SinterSlot) : Option (ByteArray × SinterSlot) := do
  match s with
  | .call ty d t k o n u =>
    let (a,o) ← actuals f r a o n
    return (a,.call ty d t k o n u)
  | .tailCall k o n u =>
    let (a,o) ← actuals f r a o n
    return (a,.tailCall k o n u)
  | .br k o n u =>
    let (a,o) ← actuals f r a o n
    return (a,.br k o n u)
  | .brCond x k o n l p m u =>
    let (a,o) ← actuals f r a o n
    let (a,p) ← actuals f r a p m
    return (a,.brCond (r x) k o n l p m u)
  | .brTable x o n k u => return (a,.brTable (r x) o n k u)
  | .ret ty x t => return (a,.ret ty (r x) t)
  | .mov ty d x => return (a,.mov ty d (r x))
  | .alu op d x y => return (a,.alu op d (r x) (r y))
  | .aluImm op d x i => return (a,.aluImm op d (r x) i)
  | .wide op d h x y z => return (a,.wide op d h (r x) (r y) (r z))
  | .cmp cc b d x y => return (a,.cmp cc b d (r x) (r y))
  | .select ty d x y z => return (a,.select ty d (r x) (r y) (r z))
  | .sliceLoad w b d v i t k => return (a,.sliceLoad w b d v (r i) t k)
  | .sliceStore w t v i x u k => return (a,.sliceStore w t v (r i) (r x) u k)
  | .atomicOr64 t v x u => return (a,.atomicOr64 t v (r x) u)
  | .atomicLoad64 d t b v i u k => return (a,.atomicLoad64 d t b v (r i) u k)
  | .atomicStore64 t b v i x u k => return (a,.atomicStore64 t b v (r i) (r x) u k)
  | .atomicCas64 d t b v i x y u k => return (a,.atomicCas64 d t b v (r i) (r x) (r y) u k)
  | .atomicRmw64 op d t b v i x u k => return (a,.atomicRmw64 op d t b v (r i) (r x) u k)
  | .fpSimd op d x y z k => return (a,.fpSimd op d (r x) (r y) (r z) k)
  | .shapeGuard d x t k => return (a,.shapeGuard d (r x) t k)
  | .shapeLoad d x g t k => return (a,.shapeLoad d (r x) g t k)
  | .shapeStore t x y g u k => return (a,.shapeStore t (r x) (r y) g u k)
  | .const64 .. | .observePt .. | .viewLen .. | .atomicFence .. | .trap .. => return (a,s)

/-- Keep the original name for the first use segment. Subsequent
segments each get one fresh SSA name, even for repeated operands.
All slab and block layout checks still apply to the complete result. -/
def schedule? (f : SinterFunc) (ss : List SinterSlot) : Option SinterFunc := do
  guard (f.numRegs != noReg && f.numRegs.toNat == f.regTypes.size && f.argsSlab.size % 2 == 0 &&
    !f.regTypes.contains .v128 && !f.regTypes.contains .shapeGuard)
  let limit := min 65535 (f.regTypes.size + 4 + f.numOps.toNat / 16)
  let split ← candidates f ss (limit - f.regTypes.size)
  let mut names := Array.replicate split.size (0,noReg)
  let mut types := f.regTypes
  let mut args := f.argsSlab
  let mut out := Array.emptyWithCapacity f.numOps.toNat
  let mut blocks := #[]
  let mut epoch := 1
  let mut start := 0
  let mut pc := 0
  let mut first := 0
  for s in ss do
    pc := pc + 1
    if let .const64 _ d _ := s then
      if (split[d.toNat]?.join).isSome then continue
    let mut rename := false
    for x in slotUses f s do
      let some w := split[x.toNat]?.join | continue
      let (prev,name) := names[x.toNat]!
      if prev == epoch then
        rename := rename || name != x
        continue
      let ty ← f.regTypes[x.toNat]?
      let fresh := if prev == 0 then x else types.size.toUInt16
      if prev != 0 then
        guard (types.size < limit)
        types := types.push ty
        rename := true
      names := names.set! x.toNat (epoch,fresh)
      out := out.push (.const64 ty fresh w)
    if rename then
      let read := fun (x : VReg) => match names[x.toNat]? with
        | some (e,y) => if e == epoch then y else x
        | _ => x
      let (a,t) ← rewrite f read args s
      args := a
      out := out.push t
    else out := out.push s
    if boundary s then epoch := epoch + 1
    if s.isTerminator then
      let b ← f.blocks[blocks.size]?
      guard (b.startOp.toNat == first && b.endOp.toNat == pc && out.size - start ≤ 2048)
      blocks := blocks.push {b with startOp := start.toUInt32, endOp := out.size.toUInt32}
      first := pc
      start := out.size
  guard (first == pc && pc == f.numOps.toNat && blocks.size == f.blocks.size && out.size < 2^32)
  let fn := SinterFunc.ofSlots f.name f.arity f.retTy types blocks out #[]
  return {fn with argsSlab := args}

end Sinter.Opt.Remat
