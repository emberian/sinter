/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.GlassBox
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Object.DebugSym

/-! Native rows come from both checked images of the same linked module.
Keep source joins separate from CFG loops. Inlining, tail lowering and
runtime expansion make a positional correspondence unsound. -/
set_option autoImplicit false
namespace Sinter.Foundry.GlassBox
open Sinter.Ir Sinter.Backend Sinter.Perceus Sinter.Core Json

private def isVector : SinterSlot → Bool
  | .fpSimd op .. => 44 ≤ op && op ≤ 98
  | .sliceLoad .w128 .. | .sliceStore .w128 .. | .mov .v128 .. | .select .v128 .. => true
  | _ => false

private def dominates (f : TreeScan.FlowFlat) (h b : Nat) : Bool := Id.run do
  let mut i := b
  for _ in [:f.idom.size] do
    if i == h then return true
    let some j := f.idom[i]? | return false
    if j.toNat == i then return false
    i := j.toNat
  return false

private def naturalLoop (f : TreeScan.FlowFlat) (header : Nat) (tails : List Nat) : List Nat := Id.run do
  let mut seen := (Array.replicate f.pred.size false).set! header true
  let mut todo := tails.filter (· != header) |>.toArray
  for i in todo do seen := seen.set! i true
  for i in [:f.pred.size] do
    if i >= todo.size then break
    for p in f.pred[todo[i]!]! do
      unless seen[p]! do
        seen := seen.set! p true
        todo := todo.push p
  return header :: todo.toList

structure Layout where
  size : Nat
  entry : Nat
  blocks : Array Nat
  plan : AllocPlan
  deriving Inhabited

private def Layout.details (l : Layout) (blocks : List Nat) (regs : List VReg) (whole : Bool) :=
  let bytes := if whole then l.size else blocks.foldl (fun n b =>
    n + ((l.blocks[b+1]?.getD (l.entry+l.size)) - l.blocks[b]!)) 0
  let locs := if whole then l.plan.locs.toList else regs.map l.plan.locOf
  let spills := locs.filter fun | .spill _ | .spill128 _ => true | _ => false
  obj [("bytes",toString bytes),("spillCount",toString spills.length),
       ("spillSlots",toString spills.eraseDups.length)]

/-- Pressure counts simultaneously live SSA values, across both banks.
Use the allocator's live-out sets, including loop carried values. -/
private def metrics (m : SinterModule) (fn : SinterFunc) (f : TreeScan.FlowFlat)
    (x a : Layout) (bs : List Nat) (whole : Bool) : List (String × String) := Id.run do
  let mut peak := 0
  let mut vectors := 0
  let mut regs := #[]
  let mut calls := #[]
  for b in bs do
    let mut live := (f.liveOut b).foldSetBits (fun vs r => vs.push r) #[]
    peak := max peak live.size
    regs := regs ++ live ++ f.params[b]!
    let mut pc := fn.blocks[b]!.endOp.toNat
    for op in f.bodies[b]!.reverse do
      pc := pc - 1
      if isVector op then vectors := vectors + 1
      match op with
      | .call _ _ _ i .. | .tailCall i .. =>
        calls := calls.push (obj [("block",toString b),("pc",toString pc),
          ("target",quote (m.funcs[i.toNat]?.map (·.name) |>.getD "?"))])
      | _ => pure ()
      for r in slotDefs op do
        live := live.erase r
        regs := regs.push r
      for r in slotUses fn op do
        if !live.contains r then live := live.push r
        regs := regs.push r
      peak := max peak live.size
  let used := if whole then [] else regs.toList.eraseDups
  return [("registerPressurePeak",toString peak),("simdV128Ops",toString vectors),
          ("x86_64",x.details bs used whole),("arm64",a.details bs used whole),("calls",arr calls.toList)]

private def native (m : SinterModule) (fn : SinterFunc) (x a : Layout)
    (origin : UInt32 → List (String × String)) := Id.run do
  let f := TreeScan.analyze fn
  let blocks := List.range fn.blocks.size
  let mut count := 0
  let mut loops := #[]
  for h in blocks do
    let tails := (f.pred[h]!.filter (dominates f h)).eraseDups
    if tails.isEmpty then continue
    let bs := naturalLoop f h tails
    let trace := f.bodies[h]!.findSome? fun
      | .observePt id _ => some (("observeId",toString id) :: origin id)
      | _ => none
    count := count + tails.length
    loops := loops.push (obj ([("header",toString h),("latches",nums tails),("blocks",nums bs),
      ("backEdges",toString tails.length)] ++ trace.getD [] ++ metrics m fn f x a bs false))
  return [("backEdges",toString count),("loops",arr loops.toList)] ++ metrics m fn f x a blocks true

private def summary (d r : AnfFunDecl) (p : Path) :=
  let ss := sites p r.body
  let cert := analyzeFip d
  let allocations := ss.filter fun s => s.kind != "directCall" && s.kind != "tailCall" &&
    s.kind != "runtimeCall" && s.kind != "applyN" && s.kind != "dispatch"
  [("grade",quote (grade d r)),("creditVec",creditJson (balances (FipModal.owned d) {path := p} d.body)),
   ("fipBlame",(cert.blame.map (fun e => quote (reprStr e))).getD "null"),
   ("allocations",arr (allocations.map (Site.json r.name))),
   ("closures",arr ((ss.filter (·.closure)).map (Site.json r.name))),
   ("sites",arr (ss.map (Site.json r.name))),("suggestions",arr (ss.map (quote ∘ Site.message r.name)))]

mutual
private def joins (p : Path) : AnfExp → List (Nat × Path × AnfExp)
  | .jp j _ a b => (j,p.join j,a) :: joins (p.join j) a ++ joins p b
  | .letVal _ _ e _ | .drop _ e | .dup _ e | .dropReuse _ e | .reset _ _ _ _ e => joins p e
  | .ifScalar _ a b => joins (p.arm (some 1)) a ++ joins (p.arm (some 0)) b
  | .cases _ as d => armJoins p as ++ (match d with | some e => joins (p.arm none) e | none => [])
  | _ => []
private def armJoins (p : Path) : List AnfAlt → List (Nat × Path × AnfExp)
  | [] => []
  | .mk t _ _ a :: as => joins (p.arm (some t)) a ++ armJoins p as
end

private def sourceLoops (d r : AnfFunDecl) : List (Nat × List (String × String)) :=
  let before := joins {} d.body
  (joins {} r.body).map fun (j,p,e) =>
    let body := ((before.lookup j).map Prod.snd).getD e
    (j,[("join",toString j)] ++ p.fields ++
      summary {d with body,params := []} {r with body := e,params := []} p)

private def originFields (origins : LoopOrigins) (loops : List (Nat × List (String × String)))
    (fields : List (String × String)) (id : UInt32) : List (String × String) :=
  match origins.lookup id with
  | some (.joinPoint j) => ("origin",quote "join") :: (loops.lookup j).getD []
  | some .tmc => ("origin",quote "tailModuloConstructor") :: fields
  | some .selfTail => ("origin",quote "selfTail") :: fields
  | some .flatFill =>
    -- lowerFlat allocates before entering the fill loop. Its body only
    -- computes an offset and stores the already evaluated payload.
    [("origin",quote "flatFill"),("grade",quote "zero_alloc"),("creditVec",creditJson [{}]),
     ("allocations","[]"),("closures","[]"),("sites","[]"),("suggestions","[]")]
  | none => []

def report (m : SinterModule) (rt : Nat) (ds rs : List AnfFunDecl)
    (xb : Nat) (x : X64.X64ModWitness) (ab : Nat) (a : Arm64.Arm64ModWitness)
    (origins : Array LoopOrigins := #[]) : String := Id.run do
  let xs := Sinter.Object.DebugSym.procedures m (x.funcs.map (·.entryOff)) xb
  let as := Sinter.Object.DebugSym.procedures m (a.funcs.map (·.entryOff)) ab
  let anf := (ds.zip rs).toArray
  let mut rows := #[]
  let mut helpers := #[]
  for i in [:m.funcs.size] do
    let fn := m.funcs[i]!
    let xf := x.funcs[i]!
    let af := a.funcs[i]!
    let fields := [("name",quote fn.name),("index",toString i)]
    let layout := native m fn
      ⟨xs[i]!.2.2.toNat,xf.entryOff,xf.blkOffs,xf.alloc⟩ ⟨as[i]!.2.2.toNat,af.entryOff,af.blkOffs,af.alloc⟩
    if i >= rt then
      if let some (d,r) := anf[i-rt]? then
        let loops := sourceLoops d r
        let body := summary d r {}
        let trace := originFields (origins[i-rt]?.getD []) loops body
        rows := rows.push (obj (fields ++ layout trace ++ [("anfIndex",toString (i-rt)),
          ("selfTailLoop",toString (LowerM.hasSelfTail (i-rt) r.body)),
          ("joinPoints",arr (loops.map (obj ∘ Prod.snd)))] ++ body))
        continue
    helpers := helpers.push (obj (fields ++ layout (fun _ => [])))
  return obj [("schema",quote "sinter.inspect.v1"),("functions",arr rows.toList),
    ("support",arr helpers.toList),("x86_64Bytes",toString xb),("arm64Bytes",toString ab)]
end Sinter.Foundry.GlassBox
