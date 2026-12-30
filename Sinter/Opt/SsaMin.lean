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
private def collect (pred : Array (List Nat)) (stamp : Nat) :
    Nat → List Nat → Array Nat → List Nat → Array Nat × List Nat
  | 0, _, seen, acc | _, [], seen, acc => (seen,acc)
  | n+1, b :: bs, seen, acc =>
    if seen[b]! == stamp then collect pred stamp n bs seen acc else
    collect pred stamp n (pred[b]! ++ bs) (seen.set! b stamp) (b :: acc)

def loops (flow : TreeScan.Flow) (tree : TreeScan.Tree) : Loops := Id.run do
  let nb := flow.succ.size
  let mut depth := Array.replicate nb 0
  let mut heads := Array.replicate nb false
  let mut exits := Array.replicate nb ([] : List Nat)
  let ranks := tree.rpo.zipIdx.foldl (fun a (b,i) => a.set! b i) (Array.replicate nb nb)
  -- Do not pull unreachable predecessors into a reachable natural loop.
  let pred := (flow.pred.toList.map fun ps => ps.filter fun b => tree.parent[b]! < nb).toArray
  -- Nat generations never wrap, even for repeated headers.
  let mut marks := Array.replicate nb 0
  let mut stamp := 0
  for h in tree.rpo do
    if tree.parent[h]! >= nb then continue
    let latches := pred[h]!.filter fun b =>
      ranks[b]! >= ranks[h]! && ancestor tree.parent h (nb+1) b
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

structure Next where
  ins : Array Distances
  outs : Array Distances
  loops : Loops

-- Dense register indexing with lazily allocated pages. Unused register
-- ranges share an empty page, including the entire row for inactive blocks.
private abbrev Row := Array (Array (Option Nat))

private def getDist (row : Row) (r : VReg) : Option Nat := do
  let page ← row[r.toNat / 256]?
  page[r.toNat % 256]?.join

private def putDist (nr : Nat) (r : VReg) (d : Nat) (row : Row) : Row :=
  row.modify (r.toNat / 256) fun page =>
    let page := if page.isEmpty then Array.replicate (min nr 256) none else page
    page.setIfInBounds (r.toNat % 256) (some d)

private def indexRow (nr : Nat) (input : Distances) : Row :=
  input.foldr (fun (r,d) => putDist nr r d) (Array.replicate ((nr+255)/256) #[])

-- Prove the lookup contract even for repeated keys. In a live set every
-- key is unique, but the public list view still specifies first occurrence.
private theorem getDist_indexRow (nr : Nat) (input : Distances) (r : VReg)
    (hr : r.toNat < nr) : getDist (indexRow nr input) r = input.lookup r := by
  have page : ∃ p : Array (Option Nat),
      (indexRow nr input)[r.toNat / 256]? = some p ∧
      (p.isEmpty = true ∨ p.size = min nr 256) ∧ p[r.toNat % 256]?.join = input.lookup r := by
    induction input with
    | nil =>
      refine ⟨#[], ?_, .inl rfl, ?_⟩
      · simp [indexRow, Array.getElem?_replicate, show r.toNat / 256 < (nr+255)/256 by omega]
      · simp
    | cons a input ih =>
      obtain ⟨k,d⟩ := a
      obtain ⟨p,hp,sz,atR⟩ := ih
      rw [indexRow, List.foldr_cons]
      unfold indexRow at hp
      rw [List.lookup_cons]
      simp only [putDist, Array.getElem?_modify, hp]
      by_cases same : k.toNat / 256 = r.toNat / 256
      · simp only [same, ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left']
        have bound : r.toNat % 256 < min nr 256 := by omega
        have update (q : Array (Option Nat)) (size : q.size = min nr 256)
            (old : q[r.toNat % 256]?.join = input.lookup r) :
            (q.setIfInBounds (k.toNat % 256) (some d))[r.toNat % 256]?.join =
              (match r == k with | true => some d | false => input.lookup r) := by
          by_cases hit : r = k
          · subst k
            simp [Array.getElem?_setIfInBounds, size, bound]
          · have ne : k.toNat % 256 ≠ r.toNat % 256 := by
              have := mt UInt16.toNat_inj.mp hit
              omega
            simp [beq_eq_false_iff_ne.mpr hit, ne, old]
        split
        · rename_i empty
          have eq := Array.isEmpty_iff.mp empty
          subst p
          exact ⟨.inr (by simp), update _ (by simp) (by simpa [Array.getElem?_replicate,bound] using atR)⟩
        · rename_i ne
          exact ⟨.inr (by simp [sz.resolve_left ne]), update _ (sz.resolve_left ne) atR⟩
      · have ne : r ≠ k := by rintro rfl; contradiction
        exact ⟨p,by simp [same],sz,by simpa [beq_eq_false_iff_ne.mpr ne] using atR⟩
  obtain ⟨p,hp,_,atR⟩ := page
  simpa [getDist,hp] using atR

private structure BlockUse where
  first : List (VReg × Option Nat)
  len : Nat
  edges : List (Nat × Nat)
  deriving Inhabited

private structure Sweep where
  rows : Array Row
  ins : Array Distances
  outs : Array Distances
  scratch : Array (Option Nat)

private def solve (flow : TreeScan.Flow) (ls : Loops) (rev : List Nat)
    (localUse : Array BlockUse) : Nat → Sweep → Next
  | 0, s => ⟨s.ins,s.outs,ls⟩
  | k+1, s =>
    let (s,changed) := rev.foldl (init := (s,false)) fun (s,changed) b =>
      let block := localUse[b]!
      let out := flow.outs[b]!.filterMap fun r =>
        let best := block.edges.foldl (init := none) fun d (q,cost) =>
          match getDist s.rows[q]! r with
          | none => d
          | some n => some (min (d.getD (n+cost)) (n+cost))
        best.map (r,·)
      -- Only finite outputs touch scratch. Clear those same slots before
      -- the next block, including when revisiting this block in a later sweep.
      let tmp := out.foldl (fun a (r,d) => a.set! r.toNat (some d)) s.scratch
      let input := block.first.filterMap fun (r,first) =>
        match first with
        | some j => some (r,j)
        | none => tmp[r.toNat]!.map fun d => (r,block.len+d)
      let scratch := out.foldl (fun a (r,_) => a.set! r.toNat none) tmp
      let diff := input != s.ins[b]!
      let rows := if diff then s.rows.set! b (indexRow scratch.size input) else s.rows
      (⟨rows,s.ins.set! b input,s.outs.set! b out,scratch⟩, changed || diff)
    if changed then solve flow ls rev localUse k s else ⟨s.ins,s.outs,ls⟩

def distances (fn : SinterFunc) (flow : TreeScan.Flow) (tree : TreeScan.Tree) : Next := Id.run do
  let nb := flow.ins.size
  let nr := fn.numRegs.toNat
  let ls := loops flow tree
  let mut localUse : Array BlockUse := #[]
  let mut uses : Array (Option (Nat × Nat)) := Array.replicate nr none
  let mut exits := Array.replicate nb nb
  for b in List.range nb do
    let mut pc := 0
    for sl in flow.bodies[b]! do
      for x in slotUses fn sl do
        if x.toNat < nr && !(uses[x.toNat]!.any (·.1 == b)) then
          uses := uses.set! x.toNat (some (b,pc))
      pc := pc + 1
    let first := flow.ins[b]!.map fun r =>
      (r, uses[r.toNat]!.bind fun (i,d) => if i == b then some d else none)
    for q in ls.exits[b]! do exits := exits.set! q b
    let edges := flow.succ[b]!.map fun q => (q, if exits[q]! == b then penalty else 0)
    localUse := localUse.push ⟨first,pc,edges⟩
  let empty := Array.replicate nb []
  return solve flow ls tree.rpo.reverse localUse (nb+1)
    ⟨Array.replicate nb #[],empty,empty,Array.replicate nr none⟩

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
