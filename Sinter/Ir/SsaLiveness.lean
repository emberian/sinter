/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaMin

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

namespace TreeScan

-- Every consumer of the replay row shares these thunks. Allocation
-- without pressure does not need to force the loop walk.
structure Schedule where
  tree : Tree
  loops : Thunk Sinter.Opt.Min.Loops

def schedule (flow : FlowFlat) : Schedule :=
  let tree := dominators flow
  ⟨tree,Thunk.mk fun _ => Sinter.Opt.Min.loops flow tree⟩

structure Points where
  schedule : Thunk Schedule
  obs : List Obs := []
  calls : List (VReg × Array VReg) := []

def points (fn : SinterFunc) (flow : FlowFlat) : Points := Id.run do
  let mut result : Points := { schedule := Thunk.mk fun _ => schedule flow }
  for b in (List.range fn.blocks.size).reverse do
    let body := flow.bodies[b]!
    if !body.any (fun | .call .. | .observePt .. => true | _ => false) then continue
    let mut live := (flow.liveOut b).foldSetBits Array.push #[]
    let mut pc := fn.blocks[b]!.endOp
    for sl in body.reverse do
      pc := pc - 1
      for r in slotDefs sl do live := live.erase r
      if let .call _ _ tok .. := sl then
        result := { result with calls := (tok,live.reverse) :: result.calls }
      for r in slotUses fn sl do
        if !live.contains r then live := live.push r
      if let .observePt obsId _ := sl then
        result := { result with obs := (obsId,b.toUInt16,pc,live.foldl (fun xs r => r :: xs) []) :: result.obs }
  return result

end TreeScan

def indexCallLive (n : Nat) (calls : List (VReg × Array VReg)) : TreeScan.RegRows :=
  if calls.isEmpty then #[] else
  calls.foldr (fun (tok,rs) a => a.modify tok.toNat (fun _ => rs)) (Array.replicate n #[])

end Sinter.Backend

namespace Sinter.Cert
open Sinter.Ir

abbrev RegSet := List VReg

-- Insert each member once, including when a slot reads an operand twice.
def joinRegs (xs ys : RegSet) : RegSet :=
  ys.foldl (fun acc r => if acc.contains r then acc else r :: acc) xs

end Sinter.Cert

namespace Sinter.Ir.Liveness
open Sinter.Backend Sinter.Cert

structure Flow where
  params : RegSet
  slots : List SinterSlot
  uses : RegSet
  defs : RegSet
  succs : List Nat

def flowOf (fn : SinterFunc) (blk : SinterBlock) (slots : List SinterSlot) : Flow :=
  let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
  let (uses, defs) := slots.foldl (init := (([] : RegSet), params)) fun (u,d) sl =>
    (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl))
  let succs := match slots.getLast? with
    | some (.br b ..) => [b.toNat]
    | some (.brTable _ off n d _) => fn.tableEdges off n d
    | some (.brCond _ t _ _ f ..) => [t.toNat, f.toNat]
    | _ => []
  ⟨params, slots, uses, defs, succs⟩

def liveOut (ins : List RegSet) (b : Flow) : RegSet :=
  b.succs.foldl (fun acc i => joinRegs acc (ins[i]?.getD [])) []

-- Each round propagates along one more CFG edge. A shortest path has fewer
-- edges than blocks. Fail closed if the sets have not stabilized by then.
def solveLive (blocks : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0, _ => none
  | fuel + 1, ins =>
    let indexed := ins.toArray
    let next := blocks.map fun b =>
      let out := b.succs.foldl (fun acc i => joinRegs acc (indexed[i]?.getD [])) []
      joinRegs b.uses (out.filter fun r => !b.defs.contains r)
    if (next.zip ins).all (fun (n, old) => n.length == old.length && n.all old.contains)
    then some ins else solveLive blocks fuel next

-- Independently reconstruct the live-through set at each call PC. The
-- output token indexes the emitter's cache. The result is born after the
-- call, and arguments that die at the call are added only on the next step.
def checkCallRows (fn : SinterFunc) (blocks : List Flow) (ins : List RegSet)
    (rows : TreeScan.RegRows) : Bool :=
  blocks.all fun b =>
    let (_,ok) := b.slots.reverse.foldl (init := (liveOut ins b,true)) fun (after,ok) sl =>
      let across := after.filter fun r => !(slotDefs sl).contains r
      let agrees := match sl with
        | .call _ d tok .. => rows[tok.toNat]?.any fun row =>
          !row.toList.contains d && row.toList.all across.contains && across.all row.toList.contains
        | _ => true
      (joinRegs across (slotUses fn sl), ok && agrees)
    ok

def flows (fn : SinterFunc) (slices : Array (List SinterSlot)) :=
  (fn.blocks.toList.zip slices.toList).map fun (b, sls) => flowOf fn b sls

def inputs (blocks : List Flow) :=
  solveLive blocks (blocks.length + 1) (List.replicate blocks.length [])

/-- Check all virtual register references in the decoded stream, including
any slots outside the block windows. A call token must identify exactly
the source live-through set. No register bank or allocation is involved. -/
def valid (fn : SinterFunc) (slices : Array (List SinterSlot)) : Bool :=
  match fn.decodeAllSlots, inputs (flows fn slices) with
  | some slots, some ins =>
    let bound (r : VReg) := decide (r.toNat < fn.numRegs.toNat)
    slots.all (fun sl => (slotUses fn sl).all bound && (slotDefs sl).all bound) &&
    !(slots.any (fun | .call .. => true | _ => false) &&
      !checkCallRows fn (flows fn slices) ins
        (indexCallLive fn.numRegs.toNat (TreeScan.points fn (TreeScan.analyzeWithSlices fn slices)).calls))
  | _, _ => false

end Sinter.Ir.Liveness
