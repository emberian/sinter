/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.SsaFlow

/-! CFG next-use analysis and MIN residency decisions. Missing keys
denote infinity. Block arguments are reads on the outgoing edge and
block parameters are simultaneous definitions at entry. -/

set_option autoImplicit false
namespace Sinter.Opt.Min
open Sinter.Ir Sinter.Backend

abbrev Distances := List (VReg × Nat)
def penalty : Nat := 100000

structure Loops where
  heads : Array Bool
  exits : Array (List Nat)
  depth : Array Nat

private def ancestor (parent : Array Nat) (h : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, b =>
    if h == b then true else
    let p := parent[b]!
    if p == b || p >= parent.size then false else ancestor parent h n p

-- Reverse predecessor closure, stopping at the header. Merge the
-- latches of a multi-backedge loop before marking its exits.
private def collect (pred : Array (List Nat)) :
    Nat → List Nat → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, seen, acc | _, [], seen, acc => (seen,acc)
  | n+1, b :: bs, seen, acc =>
    if seen[b]! then collect pred n bs seen acc else
    collect pred n (pred[b]! ++ bs) (seen.set! b true) (b :: acc)

def loops (flow : TreeScan.Flow) (tree : TreeScan.Tree) : Loops := Id.run do
  let nb := flow.succ.size
  let mut depth := Array.replicate nb 0
  let mut heads := Array.replicate nb false
  let mut exits := Array.replicate nb ([] : List Nat)
  let ranks := tree.rpo.zipIdx.foldl (fun a (b,i) => a.set! b i) (Array.replicate nb nb)
  -- Do not pull unreachable predecessors into a reachable natural loop.
  let pred := (flow.pred.toList.map fun ps => ps.filter fun b => tree.parent[b]! < nb).toArray
  for h in tree.rpo do
    if tree.parent[h]! >= nb then continue
    let latches := pred[h]!.filter fun b =>
      ranks[b]! >= ranks[h]! && ancestor tree.parent h (nb+1) b
    if !latches.isEmpty then
      heads := heads.set! h true
      let (inside,body) := collect pred (4*nb) latches ((Array.replicate nb false).set! h true) [h]
      for b in body do
        depth := depth.modify b (· + 1)
        for q in flow.succ[b]! do
          if !inside[q]! then exits := exits.set! b (q :: exits[b]!)
  return ⟨heads,exits,depth⟩

structure Next where
  ins : Array Distances
  outs : Array Distances
  loops : Loops

private def solve (flow : TreeScan.Flow) (ls : Loops) (rev : List Nat)
    (localUse : Array (Distances × Nat)) : Nat → Array Distances → Array Distances → Next
  | 0, ins, outs => ⟨ins,outs,ls⟩
  | k+1, ins, outs =>
    let (ins,outs,changed) := rev.foldl (init := (ins,outs,false)) fun (ins,outs,changed) b =>
      let out := flow.outs[b]!.filterMap fun r =>
        let best := flow.succ[b]!.foldl (init := none) fun d q =>
          match ins[q]!.lookup r with
          | none => d
          | some n =>
            let len := n + (if ls.exits[b]!.contains q then penalty else 0)
            some (min (d.getD len) len)
        best.map (r,·)
      let (first,len) := localUse[b]!
      let input := flow.ins[b]!.filterMap fun r =>
        match first.lookup r with
        | some j => some (r,j)
        | none => (out.lookup r).map fun d => (r,len+d)
      let changed := changed || input != ins[b]!
      (ins.set! b input, outs.set! b out, changed)
    if changed then solve flow ls rev localUse k ins outs else ⟨ins,outs,ls⟩

def distances (fn : SinterFunc) (flow : TreeScan.Flow) (tree : TreeScan.Tree) : Next := Id.run do
  let nb := flow.ins.size
  let mut localUse := #[]
  for b in List.range nb do
    let mut pc := 0
    let mut first : Distances := []
    for sl in flow.bodies[b]! do
      for x in slotUses fn sl do
        if flow.ins[b]!.contains x && (first.lookup x).isNone then first := (x,pc) :: first
      pc := pc + 1
    localUse := localUse.push (first,pc)
  let empty := Array.replicate nb []
  return solve flow (loops flow tree) tree.rpo.reverse localUse (nb+1) empty empty

/-- Distances within the block are stored as absolute positions. No
decrement of the resident set is needed when advancing the cursor. -/
structure Event where
  slot : SinterSlot
  after : List (VReg × Option Nat)

def events (fn : SinterFunc) (body : List SinterSlot) (out : Distances)
    (scratch : Array (Option (Nat × Nat))) (b : Nat) :
    List Event × Array (Option (Nat × Nat)) := Id.run do
  let mut rest := scratch
  let mut pc := body.length
  for (x,d) in out do rest := rest.set! x.toNat (some (b,pc+d))
  let mut result := []
  for sl in body.reverse do
    pc := pc - 1
    let mut after := []
    for r in slotUses fn sl ++ slotDefs sl do
      if r.toNat < rest.size then
        let next := rest[r.toNat]!.bind fun (block,d) => if block == b then some d else none
        after := (r,next) :: after
    for r in slotUses fn sl do
      if r.toNat < rest.size then rest := rest.set! r.toNat (some (b,pc))
    result := (⟨sl,after⟩ : Event) :: result
  return (result,rest)

def gpr (fn : SinterFunc) (r : VReg) : Bool :=
  match fn.regTypes[r.toNat]? with
  | some .i64 | some .i32 | some .i16 | some .i8 => true
  | _ => false

/-- MIN keeps the K nearest uses. A bounded working set avoids sorting
the entire live set on every instruction. -/
def admit (k : Nat) (w : Distances) (r : VReg) (d : Nat) : Distances × Option VReg :=
  let xs := (r,d) :: w.filter (fun p => p.1 != r)
  if xs.length <= k then (xs,none) else
    let victim := xs.foldl (fun a b => if b.2 > a.2 then b else a) (r,d)
    (xs.filter (·.1 != victim.1),some victim.1)

def update (w : Distances) (xs : List (VReg × Option Nat)) : Distances :=
  xs.foldl (fun a (r,d) =>
    if (a.lookup r).isNone then a else
    let a := a.filter (·.1 != r)
    match d with | some j => (r,j) :: a | none => a) w

/-- Changes made by the two LIMIT operations (before operand reads
and before result writes). The operations are kept separate so a dying
operand never makes room by evicting its own result. -/
structure Step where
  slot : SinterSlot
  evict : List VReg
  load : List VReg
  deriving Inhabited

structure Plan where
  steps : Array (List Step)
  cold : Array Bool
  entry : Array Distances
  depth : Array Nat

def plan (fn : SinterFunc) (flow : TreeScan.Flow) (tree : TreeScan.Tree)
    (k : Nat) (callLimit : Nat) (fixedHomes : Bool := false) : Plan := Id.run do
  let next := distances fn flow tree
  let nr := fn.numRegs.toNat
  let nb := fn.blocks.size
  let mut rest := Array.replicate nr none
  let mut cold := Array.replicate nr false
  let mut steps := Array.replicate nb []
  let mut entries := Array.replicate nb []
  let mut ends : Array Distances := Array.replicate nb []
  for b in tree.rpo do
    let (events,first) := events fn flow.bodies[b]! next.outs[b]! rest b
    rest := first
    let mut w : Distances := []
    -- At a loop header ignore the incoming spill state. A live-through
    -- value has distance >= M. The nearest loop uses get colors first,
    -- so a spilled incoming argument reloads on the preheader edge.
    let header := next.loops.heads[b]!
    let incoming := flow.pred[b]!
    let mut pending : Distances := []
    for x in flow.params[b]! ++ flow.ins[b]! do
      -- After splitting, a name assigned a stack home can be read
      -- directly through a scratch register. Charging it to W again
      -- would force a second resident out for the same pressure peak.
      if gpr fn x && !(fixedHomes && cold[x.toNat]!) then
        let some (block,d) := rest[x.toNat]! | continue
        if block != b then continue
        -- A procedure entry has no predecessor residency to preserve.
        -- Rank its arguments by next use as well, independently of ABI order.
        let common := !header && !incoming.isEmpty &&
          incoming.all (fun p => (ends[p]!.lookup x).isSome)
        if common && w.length < k then w := (x,d) :: w
        else pending := (x,d) :: pending
    let room := k - w.length
    let mut extra := []
    for (x,d) in pending do
      let (ws,out) := admit room extra x d
      extra := ws
      if let some r := out then cold := cold.set! r.toNat true
    w := w ++ extra
    entries := entries.set! b w
    let mut ops := []
    let mut pc := 0
    for e in events do
      let mut evict := []
      let mut load := []
      for r in slotUses fn e.slot do
        if gpr fn r && !(fixedHomes && cold[r.toNat]!) && (w.lookup r).isNone then
          let (ws,victim) := admit k w r pc
          w := ws
          load := r :: load
          if let some x := victim then
            evict := x :: evict
            cold := cold.set! x.toNat true
      w := update w e.after
      if let .call .. := e.slot then
        if w.length > callLimit then
          let mut kept := []
          for (x,d) in w do
            let (ws,out) := admit callLimit kept x d
            kept := ws
            if let some y := out then
              evict := y :: evict
              cold := cold.set! y.toNat true
          w := kept
      for r in slotDefs e.slot do
        if gpr fn r then
          if let some (some d) := e.after.lookup r then
            let (ws,victim) := admit k w r d
            w := ws
            if let some x := victim then
              evict := x :: evict
              cold := cold.set! x.toNat true
      ops := (⟨e.slot,evict,load⟩ : Step) :: ops
      pc := pc + 1
    steps := steps.set! b ops.reverse
    ends := ends.set! b w
  return ⟨steps,cold,entries,next.loops.depth⟩

end Sinter.Opt.Min
