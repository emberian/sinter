/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.SsaFlow
import Std.Data.TreeMap.Basic

/-! CFG next-use analysis and MIN residency decisions. Missing keys
denote infinity. Block arguments are reads on the outgoing edge and
block parameters are simultaneous definitions at entry. -/

set_option autoImplicit false
namespace Sinter.Opt.Min
open Sinter.Ir Sinter.Backend Sinter.Refine

def penalty : Nat := 100000

structure Loops where
  heads : Array Bool
  exits : Array (List Nat)
  depth : Array Nat

private def ancestor (parent : Array UInt32) (h : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, b =>
    if h == b then true else
    let p := parent[b]!.toNat
    if p == b || p >= parent.size then false else ancestor parent h n p

-- Reverse predecessor closure, stopping at the header. Merge the
-- latches of a multi-backedge loop before marking its exits.
private def collect (pred : Array (List Nat)) (stamp : Nat) :
    Nat → List Nat → Array Nat → List Nat → Array Nat × List Nat
  | 0, _, seen, acc | _, [], seen, acc => (seen,acc)
  | n+1, b :: bs, seen, acc =>
    if seen[b]! == stamp then collect pred stamp n bs seen acc else
    collect pred stamp n (pred[b]! ++ bs) (seen.set! b stamp) (b :: acc)

def loops (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : Loops := Id.run do
  let nb := flow.succ.size
  let mut depth := Array.replicate nb 0
  let mut heads := Array.replicate nb false
  let mut exits := Array.replicate nb ([] : List Nat)
  let mut ranks := Array.replicate nb nb.toUInt32
  for b in tree.rpo, i in [:tree.rpo.size] do
    ranks := ranks.set! b.toNat i.toUInt32
  -- Do not pull unreachable predecessors into a reachable natural loop.
  let pred := flow.pred.map fun ps => ps.filter fun b => tree.idom[b]!.toNat < nb
  -- Nat generations never wrap, even for repeated headers.
  let mut marks := Array.replicate nb 0
  let mut stamp := 0
  for block in tree.rpo do
    let h := block.toNat
    if tree.idom[h]!.toNat >= nb then continue
    let latches := pred[h]!.filter fun b =>
      ranks[b]! >= ranks[h]! && ancestor tree.idom h (nb+1) b
    if !latches.isEmpty then
      heads := heads.set! h true
      stamp := stamp + 1
      let (inside,body) := collect pred stamp (4*nb) latches (marks.set! h stamp) [h]
      marks := inside
      for b in body do
        depth := depth.modify b (· + 1)
        for q in flow.succ[b]! do
          if marks[q]! != stamp then exits := exits.set! b (q :: exits[b]!)
  return ⟨heads,exits,depth⟩

/-- The key is the row-major offset. In the dense representation 0xffffffff
denotes infinity, with an escape for exact costs above the inline range.
Large graphs can have billions of cells but very few live registers per
block. Store only their finite costs, retaining the same linear index. -/
structure Table where
  data : U32Table
  large : Array (Nat × Nat) := #[]
  sparse : Std.TreeMap Nat Nat := {}
  sparseSize : Nat := 0

def Table.empty (n : Nat) : Table :=
  if n ≤ 8388608 then { data := U32Table.empty n }
  else { data := #[], sparseSize := n }

@[inline] def Table.get (t : Table) (i : Nat) : Option Nat :=
  if h : i < t.data.size then
    let d := t.data[i]
    if d == U32Table.infinity then none else
    if d == 0xfffffffe then t.large.findSomeRev? (fun p => if p.1 == i then some p.2 else none)
    else some d.toNat
  else t.sparse[i]?

@[inline] def Table.put (t : Table) (i : Nat) (d : Nat) : Table :=
  if i < t.sparseSize then { t with sparse := t.sparse.insert i d }
  else if d < 0xfffffffe then { t with data := t.data.set! i d.toUInt32 }
  else { t with data := t.data.set! i 0xfffffffe, large := t.large.push (i,d) }

structure MinFlat where
  ins : Table
  outs : Table
  loops : Loops

private structure BlockUse (w : Nat) where
  through : BitSet w
  len : Nat
  edges : List (Nat × Nat)
  deriving Inhabited

private abbrev Best := List (Nat × Nat) → Table → Nat → Nat → Option Nat

private def best : Best := fun edges ins stride r =>
  (edges.filterMap fun (q,cost) => (ins.get (q*stride+r)).map (· + cost)).foldl
    (fun d n => some (min (d.getD n) n)) none

private def bestExec : Best := fun edges ins stride r =>
  edges.foldl (init := none) fun d (q,cost) =>
    match ins.get (q*stride+r) with
    | none => d
    | some n => some (min (d.getD (n+cost)) (n+cost))

private theorem best_eq : best = bestExec := by
  funext edges ins stride r
  simp only [best, bestExec, List.foldl_filterMap]
  congr 1
  funext d e
  cases e with
  | mk q cost => cases ins.get (q*stride+r) <;> rfl

-- Seed local first reads once. Only the live-through keys can change
-- when a successor improves. The out table never leaves row-major form.
private def solve (choose : Best) (nr : Nat) (flow : TreeScan.FlowFlat) (rpo : Array UInt32)
    (localUse : Array (BlockUse flow.width)) : Nat → Table × Table → Table × Table
  | 0, state => state
  | k+1, state =>
    let (ins,outs,changed) := rpo.foldr (init := (state.1,state.2,false)) fun id (ins,outs,changed) =>
      let b := id.toNat
      let block := if h : b < localUse.size then localUse[b] else localUse[b]!
      let base := b*nr
      let outs := (flow.liveOut b).foldSetBits (fun out r =>
        match choose block.edges ins nr r.toNat with
        | none => out
        | some d => out.put (base+r.toNat) d) outs
      let (ins,changed) := block.through.foldSetBits (fun (a,dirty) r =>
        let i := base+r.toNat
        match outs.get i with
        | none => (a,dirty)
        | some x =>
          let d := block.len + x
          if a.get i == some d then (a,dirty) else (a.put i d,true)) (ins,changed)
      (ins,outs,changed)
    if changed then solve choose nr flow rpo localUse k (ins,outs) else (ins,outs)

private def distancesWith (choose : Best) (fn : SinterFunc) (flow : TreeScan.FlowFlat)
    (tree : TreeScan.Tree) (ls : Loops) : MinFlat := Id.run do
  let nb := flow.ins.size
  let nr := fn.numRegs.toNat
  let mut localUse : Array (BlockUse flow.width) := Array.emptyWithCapacity nb
  let mut first := Table.empty (nb*nr)
  let mut exits := Array.replicate nb nb
  for b in List.range nb do
    let mut pc := 0
    let mut through := (flow.liveIn b)
    for sl in flow.bodies[b]! do
      for x in slotUses fn sl do
        if x.toNat < nr && through.mem x then
          first := first.put (b*nr+x.toNat) pc
          through := through.erase x
      pc := pc + 1
    for q in ls.exits[b]! do exits := exits.set! q b
    let edges := flow.succ[b]!.map fun q => (q, if exits[q]! == b then penalty else 0)
    localUse := localUse.push ⟨through,pc,edges⟩
  let (ins,outs) := solve choose nr flow tree.rpo localUse (nb+1) (first,Table.empty (nb*nr))
  return ⟨ins,outs,ls⟩

def distances (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : MinFlat :=
  distancesWith bestExec fn flow tree (loops flow tree)

def distancesReference (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : MinFlat :=
  distancesWith best fn flow tree (loops flow tree)

theorem distances_eq : distancesReference = distances := by
  unfold distancesReference distances
  rw [best_eq]

/-- Distances within the block are stored as absolute positions. No
decrement of the resident set is needed when advancing the cursor. -/
structure Event where
  slot : SinterSlot
  after : Array (VReg × Option Nat)

def events {width : Nat} (fn : SinterFunc) (body : List SinterSlot) (live : BitSet width)
    (out : Nat → Option Nat)
    (scratch : Array (Option (Nat × Nat))) (b : Nat) :
    List Event × Array (Option (Nat × Nat)) := Id.run do
  let mut pc := body.length
  let base := b * fn.numRegs.toNat
  let mut rest := live.foldSetBits (fun a x =>
    match out (base+x.toNat) with
    | some d => a.set! x.toNat (some (b,pc+d))
    | none => a) scratch
  let mut result := []
  for sl in body.reverse do
    pc := pc - 1
    let mut after := []
    let uses := slotUses fn sl
    for r in uses ++ slotDefs sl do
      if r.toNat < rest.size then
        let next := rest[r.toNat]!.bind fun (block,d) => if block == b then some d else none
        after := (r,next) :: after
    for r in uses do
      if r.toNat < rest.size then rest := rest.set! r.toNat (some (b,pc))
    result := (⟨sl,after.toArray⟩ : Event) :: result
  return (result,rest)

def gpr (fn : SinterFunc) (r : VReg) : Bool :=
  match fn.regTypes[r.toNat]? with
  | some .i64 | some .i32 | some .i16 | some .i8 => true
  | _ => false

abbrev Slots := Array (VReg × Nat)

def entryUse (xs : Slots) (x : VReg) : Option Nat :=
  xs.findSome? fun p => if p.1 == x then some p.2 else none

-- Oldest first. Removing a name preserves the order of every other
-- resident, including the tie-break at calls. Membership is indexed by
-- register number and independent of the register budget.
private structure Resident where
  entries : Array (VReg × Nat)
  present : Array Bool

private def Resident.reset (w : Resident) :=
  w.entries.foldl (fun a (r,_) => a.set! r.toNat false) w.present

@[inline] private def Resident.has (w : Resident) (r : VReg) :=
  w.present[r.toNat]?.getD false

private def Resident.remove (w : Resident) (r : VReg) : Resident :=
  if !w.has r then w else
  let i := w.entries.findIdx (·.1 == r)
  ⟨w.entries.eraseIdxIfInBounds i, w.present.set! r.toNat false⟩

private def Resident.touch (w : Resident) (r : VReg) (d : Nat) : Resident :=
  let w := w.remove r
  ⟨w.entries.push (r,d), w.present.set! r.toNat true⟩

private def Resident.admit (w : Resident) (k : Nat) (r : VReg) (d : Nat) : Resident × Option VReg :=
  let w := w.touch r d
  if w.entries.size ≤ k then (w,none) else
  let victim := w.entries.foldl (fun a b => if b.2 ≥ a.2 then b else a) (r,d)
  (w.remove victim.1,some victim.1)

private def Resident.update (w : Resident) (xs : Array (VReg × Option Nat)) : Resident :=
  xs.foldl (init := w) fun a (r,d) =>
    if !a.has r then a else
    match d with | some j => a.touch r j | none => a.remove r

private def afterUse (e : Event) (r : VReg) := e.after.toList.lookup r
private def afterUseExec (e : Event) (r : VReg) :=
  e.after.findSome? fun p => if r == p.1 then some p.2 else none

private theorem afterUse_eq : afterUse = afterUseExec := by
  funext e r
  simp only [afterUse, afterUseExec, List.lookup_eq_findSome?, Array.findSome?_toList]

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
  entry : Array Slots
  depth : Array Nat

private def planWith (out : Nat → Option Nat) (lookup : Event → VReg → Option (Option Nat))
    (ls : Loops) (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k : Nat) (callLimit : Nat) (fixedHomes : Bool) : Plan := Id.run do
  let mut scratch := Array.replicate fn.numRegs.toNat false
  let nr := fn.numRegs.toNat
  let nb := fn.blocks.size
  let mut rest := Array.replicate nr none
  let mut cold := Array.replicate nr false
  let mut steps := Array.replicate nb []
  let mut entries : Array Slots := Array.replicate nb #[]
  let mut ends := Array.replicate nb (BitSet.empty flow.width)
  for id in tree.rpo do
    let b := id.toNat
    let (events,first) := events fn flow.bodies[b]! (flow.liveOut b) out rest b
    rest := first
    let header := ls.heads[b]!
    let incoming := flow.pred[b]!
    -- Preserve the previous tie order. Common entries arrive in ABI then
    -- descending register order. Deferred candidates compete in reverse.
    let consider := fun ((common,pending) : Slots × Slots) (x : VReg) =>
      if gpr fn x && !(fixedHomes && cold[x.toNat]!) then
        match first[x.toNat]! with
        | some (block,d) =>
          if block != b then (common,pending)
          else if common.size < k && !header && !incoming.isEmpty &&
              incoming.all (fun p => (TreeScan.liveRow ends p).mem x) then (common.push (x,d),pending)
          else (common,pending.push (x,d))
        | none => (common,pending)
      else (common,pending)
    let init := flow.params[b]!.foldl consider (#[],#[])
    let (common,pending) := (flow.liveIn b).foldSetBitsDesc consider init
    let room := k - common.size
    let mut w : Resident := ⟨#[],scratch⟩
    for (x,d) in pending.reverse do
      let (ws,victim) := w.admit room x d
      w := ws
      if let some r := victim then cold := cold.set! r.toNat true
    for (x,d) in common do w := w.touch x d
    entries := entries.set! b w.entries
    let mut ops := []
    let mut pc := 0
    for e in events do
      let mut evict := []
      let mut load := []
      for r in slotUses fn e.slot do
        if gpr fn r && !(fixedHomes && cold[r.toNat]!) && !w.has r then
          let (ws,victim) := w.admit k r pc
          w := ws
          load := r :: load
          if let some x := victim then
            evict := x :: evict
            cold := cold.set! x.toNat true
      w := w.update e.after
      if let .call .. := e.slot then
        if w.entries.size > callLimit then
          let mut kept : Resident := ⟨#[],w.reset⟩
          for (x,d) in w.entries.reverse do
            let (ws,out) := kept.admit callLimit x d
            kept := ws
            if let some y := out then
              evict := y :: evict
              cold := cold.set! y.toNat true
          w := kept
      for r in slotDefs e.slot do
        if gpr fn r then
          if let some (some d) := lookup e r then
            let (ws,victim) := w.admit k r d
            w := ws
            if let some x := victim then
              evict := x :: evict
              cold := cold.set! x.toNat true
      ops := (⟨e.slot,evict,load⟩ : Step) :: ops
      pc := pc + 1
    steps := steps.set! b ops.reverse
    scratch := w.reset
    ends := ends.set! b (w.entries.foldl (fun a p => a.insert p.1) (BitSet.empty flow.width))
  return ⟨steps,cold,entries,ls.depth⟩

def planFrom (next : MinFlat) := planWith next.outs.get afterUseExec next.loops

def planReference (out : Nat → Option Nat) := planWith out afterUse

theorem planFrom_eq (next : MinFlat) : planReference next.outs.get next.loops = planFrom next := by
  rw [planReference,planFrom,afterUse_eq]

def planUsing (ls : Loops) (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k callLimit : Nat) (fixedHomes : Bool := false) : Plan :=
  let next := distancesWith bestExec fn flow tree ls
  planFrom next fn flow tree k callLimit fixedHomes

def plan (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k callLimit : Nat) (fixedHomes : Bool := false) : Plan :=
  planUsing (loops flow tree) fn flow tree k callLimit fixedHomes

end Sinter.Opt.Min
