/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaDce
import Sinter.Opt.AeGraphReplay
import Sinter.Ir.WfFast

/-! If-conversion during SSA construction. An observation names the PC and
    complete register file of the finished function. Choose temporary names
    and assign block numbers before freezing that interface. -/
set_option autoImplicit false
namespace Sinter.Opt.AeGraph.IfConvert
open Sinter.Ir Strict

structure Arm where
  block : Option Nat
  params : List VReg
  actuals : List VReg
  body : List SinterSlot
  target : UInt16
  results : List VReg

def Arm.start (a : Arm) : Table :=
  let t := empty false
  ⟨postEdge t.lo a.params a.actuals, postEdge t.hi a.params a.actuals⟩

/-- The allowlist is shared with dead code elimination. Even a dead
    instruction must be total before it can run on the other path. -/
def replayPure (n : Nat) : List SinterSlot → Table → Option Table
  | [], t => some t
  | s::ss, t =>
    if (Dce.removable s).isSome then
      match describe t s with
      | some (.set d x y) =>
        if d.toNat < n then replayPure n ss (t.put d x y) else none
      | _ => none
    else none

def agrees (c : VReg) (takeTrue : Bool) (src dst : Expr) : Bool :=
  decide (src = dst) || match dst with
    | .select (.input r false) x y => r == c && decide (src = if takeTrue then x else y)
    | _ => false

/-- Replay the original parallel edge binding and compare every argument
    of the replacement branch, including upper words of moved values. -/
def checkArm (n : Nat) (c : VReg) (takeTrue : Bool) (a : Arm)
    (t : Table) (args : List VReg) : Bool :=
  match replayPure n a.body a.start with
  | none => false
  | some u =>
    a.results.length == args.length &&
    (a.results.zip args).all fun (x,y) =>
      agrees c takeTrue (u.lo x) (t.lo y) && agrees c takeTrue (u.hi x) (t.hi y)

def checkMerge (n : Nat) (c : VReg) (yes no : Arm) (code : List SinterSlot)
    (args : List VReg) : Bool :=
  yes.target == no.target &&
    match replayPure n code (empty false) with
    | none => false
    | some t => checkArm n c true yes t args && checkArm n c false no t args

private def arm? (f : SinterFunc) (blocks : Array (List SinterSlot)) (preds : Array (List Nat))
    (b : Nat) (id off : UInt16) (cnt : UInt8) : Option Arm := do
  guard (id != 0 && id.toNat != b && preds[id.toNat]? == some [b])
  let blk ← f.blocks[id.toNat]?
  let params ← f.getArgs blk.paramsOff blk.paramsCnt
  let actuals ← f.getArgs off cnt
  guard (params.length == actuals.length)
  let ss ← blocks[id.toNat]?
  let .br j o n tok ← ss.getLast? | none
  guard (tok == blk.tokParam && ss.length ≤ 5 && ss.dropLast.all (fun s => (Dce.removable s).isSome))
  return ⟨some id.toNat,params,actuals,ss.dropLast,j,← f.getArgs o n⟩

private def direct (f : SinterFunc) (id off : UInt16) (cnt : UInt8) : Option Arm := do
  return ⟨none,[],[],[],id,← f.getArgs off cnt⟩

private def Arm.hoist (a : Arm) : List SinterSlot × List VReg :=
  let env := a.params.zip a.actuals
  (a.body.map (substCanonOperands env),a.results.map fun x => (env.lookup x).getD x)

structure Edit where
  remove : List Nat
  body : List SinterSlot
  types : Array ValTy
  extra : Array VReg

private def plan? (f : SinterFunc) (blocks : Array (List SinterSlot)) (preds : Array (List Nat))
    (b next argOff : Nat) : Option Edit := do
  let ss ← blocks[b]?
  let .brCond c t ot nt e oe ne tok ← ss.getLast? | none
  guard (t != e)
  let left := arm? f blocks preds b t ot nt
  let right := arm? f blocks preds b e oe ne
  let (yes,no) ← match left,right with
    | some a, some d =>
      if a.target == d.target then some (a,d)
      else if a.target == e then (direct f e oe ne).map (a,·)
      else if d.target == t then (direct f t ot nt).map (·,d)
      else none
    | some a, none => (direct f e oe ne).map (a,·)
    | none, some d => (direct f t ot nt).map (·,d)
    | _,_ => none
  let removed := [yes.block,no.block].filterMap id
  let j := yes.target
  guard (j == no.target && !removed.contains j.toNat)
  let join ← f.blocks[j.toNat]?
  let ds ← f.getArgs join.paramsOff join.paramsCnt
  guard (ds.length ≤ 3 && ds.length == yes.results.length && ds.length == no.results.length)
  guard (next + ds.length ≤ 65535 && argOff + ds.length ≤ 65535)
  let (l,xs) := yes.hoist
  let (r,ys) := no.hoist
  let types ← ds.mapM fun d => f.regTypes[d.toNat]?
  let args := (List.range ds.length).map fun i => (next+i).toUInt16
  let sels := ((types.zip args).zip (xs.zip ys)).map fun ((ty,d),x,y) => SinterSlot.select ty d c x y
  let code := l ++ r ++ sels
  guard (checkMerge (next + ds.length) c yes no code args)
  return ⟨removed,ss.dropLast ++ code ++ [.br j argOff.toUInt16 ds.length.toUInt8 tok],
    types.toArray,args.toArray⟩

/-- Rebuild the block partition once, including the block IDs stored in
    jump tables. Old argument windows remain at their original offsets. -/
def convert (mods : Array SinterFunc) (f : SinterFunc) : SinterFunc := Id.run do
  if f.blocks.size < 2 || f.argsSlab.size % 2 != 0 || f.argsSlab.size / 2 > 65535 then return f
  let some blocks := WfFast.slices f f.decodeAllSlots | return f
  let preds := blockPredsFromSlices f f.blocks.size blocks
  let mut bodies := blocks
  let mut types := f.regTypes
  let mut extra := #[]
  let base := f.argsSlab.size / 2
  let mut remove := Array.replicate blocks.size false
  let mut changed := false
  for b in List.range blocks.size do
    if let some edit := plan? f blocks preds b types.size (base+extra.size) then
      bodies := bodies.set! b edit.body
      types := types ++ edit.types
      extra := extra ++ edit.extra
      for i in edit.remove do remove := remove.set! i true
      changed := true
  unless changed do return f
  let some old := f.getTable 0 base.toUInt16 | return f
  let mut args := old.toArray ++ extra
  let mut ids := #[]
  let mut bs : Array SinterBlock := #[]
  let mut pc := 0
  for i in List.range blocks.size do
    ids := ids.push bs.size.toUInt16
    unless remove[i]! do
      let stop := pc + bodies[i]!.length
      bs := bs.push { f.blocks[i]! with startOp := pc.toUInt32, endOp := stop.toUInt32 }
      pc := stop
  let mut slots : Array SinterSlot := #[]
  for i in List.range blocks.size do
    unless remove[i]! do
      for s in bodies[i]! do
        match s with
        | .br j o n tok => slots := slots.push (.br ids[j.toNat]! o n tok)
        | .brCond c t o n e p m tok =>
          slots := slots.push (.brCond c ids[t.toNat]! o n ids[e.toNat]! p m tok)
        | .brTable x off cnt d tok =>
          -- A table may share its slab window with an argument list.
          -- Leave the original window intact for ordinary edges.
          let pos := args.size
          if pos + cnt.toNat > 65535 then return f
          let some table := f.getTable off cnt | return f
          for j in table do args := args.push ids[j.toNat]!
          slots := slots.push (.brTable x pos.toUInt16 cnt ids[d.toNat]! tok)
        | _ => slots := slots.push s
  let g := SinterFunc.ofSlots f.name f.arity f.retTy types bs slots args
  if WfFast.check mods.toList g then return g
  return f

end Sinter.Opt.AeGraph.IfConvert
