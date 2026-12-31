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

private def dominates (f : TreeScan.Tree) (h b : Nat) : Bool := Id.run do
  let mut i := b
  for _ in [:f.idom.size] do
    if i == h then return true
    let some j := f.idom[i]? | return false
    if j.toNat == i then return false
    i := j.toNat
  return false

private def naturalLoop (f : TreeScan.Tree) (pred : Array (List Nat)) (header : Nat) (tails : List Nat) : List Nat := Id.run do
  let mut seen := (Array.replicate pred.size false).set! header true
  let mut todo := tails.filter (· != header) |>.toArray
  for i in todo do seen := seen.set! i true
  for i in [:pred.size] do
    if i >= todo.size then break
    for p in pred[todo[i]!]! do
      if f.idom[p]!.toNat >= pred.size then continue
      unless seen[p]! do
        seen := seen.set! p true
        todo := todo.push p
  return header :: todo.toList

structure NaturalLoop where
  header : Nat
  latches : List Nat
  blocks : List Nat
  deriving Inhabited

/-- Merge all dominated back edges to a reachable header. Also used on
the smaller graph of ANF continuations, before runtime expansion. -/
def naturalLoops (tree : TreeScan.Tree) (pred : Array (List Nat)) : List NaturalLoop :=
  (List.range pred.size).filterMap fun h => do
    guard (tree.idom[h]!.toNat < pred.size)
    let tails := (pred[h]!.filter (dominates tree h)).eraseDups
    guard (!tails.isEmpty)
    return ⟨h,tails,naturalLoop tree pred h tails⟩

structure Layout where
  size : Nat
  entry : Nat
  blocks : Array Nat
  plan : AllocPlan
  deriving Inhabited

structure Call where
  block : Nat
  pc : Nat
  target : Nat
  deriving Inhabited

structure Pressure where
  peak : Nat
  peakBlock : Nat
  vectors : Nat
  regs : List VReg
  defs : List VReg
  uses : List VReg
  calls : List Call
  deriving Inhabited

structure Spills where
  count : Nat
  slots : Nat
  stores : Nat
  reloads : Nat
  deriving Inhabited

private def spilled : RegLoc → Bool
  | .spill _ | .spill128 _ => true
  | _ => false

/-- Count distinct homes separately from references to stack-assigned
operands. The latter are static costs before machine copy coalescing. -/
def Pressure.spills (p : Pressure) (plan : AllocPlan) (whole : Bool) : Spills :=
  let locs := if whole then plan.locs.toList else p.regs.map plan.locOf
  let stack := locs.filter spilled
  let refs := fun (xs : List VReg) => xs.countP (spilled ∘ plan.locOf)
  ⟨stack.length, stack.eraseDups.length, refs p.defs, refs p.uses⟩

private def Layout.details (l : Layout) (next : Array Nat) (blocks : List Nat) (p : Pressure) (whole : Bool) :=
  let bytes := if whole then l.size else blocks.foldl (fun n b =>
    n + ((l.blocks[next[b]!]?.getD (l.entry+l.size)) - l.blocks[b]!)) 0
  let s := p.spills l.plan whole
  obj [("bytes",toString bytes),("spillCount",toString s.count),("spillSlots",toString s.slots)]

/-- Count simultaneously live SSA values across both banks, starting
with the allocator's live-out sets, including loop carried values. -/
def pressure (fn : SinterFunc) (f : TreeScan.FlowFlat) (bs : List Nat) (whole : Bool) : Pressure := Id.run do
  let mut peak := 0
  let mut peakBlock := 0
  let mut defs := []
  let mut uses := []
  let mut vectors := 0
  let mut regs := #[]
  let mut calls := #[]
  for b in bs do
    let mut live := (f.liveOut b).foldSetBits (fun vs r => vs.push r) #[]
    if live.size > peak then
      peak := live.size
      peakBlock := b
    if !whole then regs := regs ++ live ++ f.params[b]!
    defs := f.params[b]!.toList ++ defs
    let mut pc := fn.blocks[b]!.endOp.toNat
    for op in f.bodies[b]!.reverse do
      pc := pc - 1
      if isVector op then vectors := vectors + 1
      match op with
      | .call _ _ _ i .. | .tailCall i .. =>
        calls := calls.push ⟨b,pc,i.toNat⟩
      | _ => pure ()
      for r in slotDefs op do
        live := live.erase r
        defs := r :: defs
      for r in slotUses fn op do
        if !live.contains r then live := live.push r
        uses := r :: uses
      if live.size > peak then
        peak := live.size
        peakBlock := b
  let used := if whole then [] else (regs.toList ++ defs ++ uses).eraseDups
  return ⟨peak,peakBlock,vectors,used,defs,uses,calls.toList⟩

private def metrics (m : SinterModule) (fn : SinterFunc) (f : TreeScan.FlowFlat)
    (x a : Layout) (next : Array Nat) (bs : List Nat) (whole : Bool) : List (String × String) :=
  let p := pressure fn f bs whole
  let calls := p.calls.map fun c =>
    obj [("block",toString c.block),("pc",toString c.pc),
         ("target",quote (m.funcs[c.target]?.map (·.name) |>.getD "?"))]
  [("registerPressurePeak",toString p.peak),("simdV128Ops",toString p.vectors),
   ("x86_64",x.details next bs p whole),("arm64",a.details next bs p whole),("calls",arr calls)]

private def native (m : SinterModule) (fn : SinterFunc) (x a : Layout)
    (origin : UInt32 → List (String × String)) := Id.run do
  let f := TreeScan.analyze fn
  let blocks := List.range fn.blocks.size
  let next := (Opt.CodeLayout.placement fn f (TreeScan.points fn f)
    (Opt.CodeLayout.slowCalls m (Opt.CodeLayout.deps fn.blockSlices))).next
  let mut count := 0
  let mut loops := #[]
  for ⟨h,tails,bs⟩ in naturalLoops f.toTree f.pred do
    let trace := f.bodies[h]!.findSome? fun
      | .observePt id _ => some (("observeId",toString id) :: origin id)
      | _ => none
    count := count + tails.length
    loops := loops.push (obj ([("header",toString h),("latches",nums tails),("blocks",nums bs),
      ("backEdges",toString tails.length)] ++ trace.getD [] ++ metrics m fn f x a next bs false))
  return [("backEdges",toString count),("loops",arr loops.toList)] ++ metrics m fn f x a next blocks true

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
