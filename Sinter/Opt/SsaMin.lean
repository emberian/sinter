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

private structure LoopGraph where
  tree : TreeScan.Tree
  ranks : Array UInt32
  pred : Array (List Nat)
  succ : Array (List Nat)
  ancestorFuel : Nat
  collectFuel : Nat

-- Keep predecessor order without rebuilding the predicate at each header.
private def backEdges (g : LoopGraph) (h : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | b :: bs, acc =>
    let latch := g.ranks[b]! >= g.ranks[h]! && ancestor g.tree.idom h g.ancestorFuel b
    backEdges g h bs (if latch then b :: acc else acc)

private def addExits (inside : Array Nat) (stamp : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | q :: qs, acc => addExits inside stamp qs (if inside[q]! == stamp then acc else q :: acc)

private def markBody (g : LoopGraph) (inside : Array Nat) (stamp : Nat) :
    List Nat → Array Nat → Array (List Nat) → Array Nat × Array (List Nat)
  | [], depth, exits => (depth,exits)
  | b :: bs, depth, exits =>
    let depth := depth.set! b (depth[b]! + 1)
    let more := addExits inside stamp g.succ[b]! exits[b]!
    markBody g inside stamp bs depth (exits.set! b more)

-- The remaining length is a unique generation even for repeated headers.
-- Walk in RPO so the order of exits of nested loops stays unchanged.
private def visitHeads (g : LoopGraph) : Nat → Array Nat → Loops → Loops
  | 0, _, ls => ls
  | k+1, marks, ls =>
    let h := g.tree.rpo[g.tree.rpo.size - 1 - k]!.toNat
    if g.tree.idom[h]!.toNat >= g.succ.size then visitHeads g k marks ls else
    let latches := backEdges g h g.pred[h]! []
    if latches.isEmpty then visitHeads g k marks ls else
    let (inside,body) := collect g.pred k g.collectFuel latches (marks.set! h k) [h]
    let (depth,exits) := markBody g inside k body ls.depth ls.exits
    visitHeads g k inside ⟨ls.heads.set! h true,exits,depth⟩

def loops (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : Loops := Id.run do
  let nb := flow.succ.size
  let mut ranks := Array.replicate nb nb.toUInt32
  for b in tree.rpo, i in [:tree.rpo.size] do
    ranks := ranks.set! b.toNat i.toUInt32
  -- Do not pull unreachable predecessors into a reachable natural loop.
  let pred := flow.pred.map fun ps => ps.filter fun b => tree.idom[b]!.toNat < nb
  let g := LoopGraph.mk tree ranks pred flow.succ (nb+1) (4*nb)
  return visitHeads g tree.rpo.size (Array.replicate nb tree.rpo.size)
    ⟨Array.replicate nb false,Array.replicate nb [],Array.replicate nb 0⟩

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

private def seedReads {w : Nat} (a : TreeScan.Operands) (base nr start pc : Nat)
    (through : BitSet w) (first : Table) : BitSet w × Table := Id.run do
  let mut through := through
  let mut first := first
  for i in [a.reads pc:a.writes pc] do
    let x := a.regs[i]!
    if x.toNat < nr && through.mem x then
      first := first.put (base+x.toNat) (pc-start)
      through := through.erase x
  return (through,first)

private def seedBlock (flow : TreeScan.FlowFlat) (nr b : Nat) (edges : List (Nat × Nat))
    (first : Table) : BlockUse flow.width × Table := Id.run do
  let a := flow.operands
  let start := a.blocks[b]!
  let stop := a.blocks[b+1]!
  let base := b*nr
  let mut state := (flow.liveIn b,first)
  for pc in [start:stop] do
    state := seedReads a base nr start pc state.1 state.2
  return (⟨state.1,stop-start,edges⟩,state.2)

private def distancesWith (choose : Best) (fn : SinterFunc) (flow : TreeScan.FlowFlat)
    (tree : TreeScan.Tree) (ls : Loops) : MinFlat := Id.run do
  let nb := flow.ins.size
  let nr := fn.numRegs.toNat
  let mut localUse : Array (BlockUse flow.width) := Array.emptyWithCapacity nb
  let mut first := Table.empty (nb*nr)
  let mut exits := Array.replicate nb nb
  for b in [:nb] do
    for q in ls.exits[b]! do exits := exits.set! q b
    let edges := flow.succ[b]!.map fun q => (q, if exits[q]! == b then penalty else 0)
    let (row,seeded) := seedBlock flow nr b edges first
    localUse := localUse.push row
    first := seeded
  let (ins,outs) := solve choose nr flow tree.rpo localUse (nb+1) (first,Table.empty (nb*nr))
  return ⟨ins,outs,ls⟩

def distances (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : MinFlat :=
  distancesWith bestExec fn flow tree (loops flow tree)

def distancesReference (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree) : MinFlat :=
  distancesWith best fn flow tree (loops flow tree)

theorem distances_eq : distancesReference = distances := by
  unfold distancesReference distances
  rw [best_eq]

-- Positions are one-based so that zero can denote infinity without
-- boxing an Option or truncating an exact cost. A block stamp makes the
-- two register tables reusable without a full clear on every edge.
private structure NextUses where
  stamp : Array Nat
  first : Array Nat
  after : Array Nat

@[inline] private def NextUses.put (s : NextUses) (b i pos : Nat) : NextUses :=
  { s with stamp := s.stamp.set! i b, first := s.first.set! i pos }

@[inline] private def NextUses.get (s : NextUses) (b i : Nat) : Nat :=
  if s.stamp[i]? == some b then s.first[i]! else 0

-- Read the future of every operand before changing any of the uses.
-- In particular, duplicate operands in a single slot see the same time.
private def scanSlot (a : TreeScan.Operands) (b pc pos : Nat) (s : NextUses) : NextUses := Id.run do
  let low := a.reads pc
  let mut s := s
  for i in [low:a.reads (pc+1)] do
    let d := s.get b a.regs[i]!.toNat
    s := { s with after := s.after.set! i d }
  for i in [low:a.writes pc] do
    let r := a.regs[i]!.toNat
    if r < s.first.size then s := s.put b r pos
  return s

private def scanUses (a : TreeScan.Operands) (b : Nat) (s : NextUses) : NextUses := Id.run do
  let start := a.blocks[b]!
  let len := a.blocks[b+1]! - start
  let mut s := s
  for j in [:len] do
    let pos := len-j
    s := scanSlot a b (start+pos-1) pos s
  return s

private def nextUses (flow : TreeScan.FlowFlat) (b : Nat) (out : Nat → Option Nat)
    (s : NextUses) : NextUses :=
  let a := flow.operands
  let len := a.blocks[b+1]! - a.blocks[b]!
  let base := b * s.first.size
  let seeded := (flow.liveOut b).foldSetBits (fun row x =>
    match out (base+x.toNat) with
    | some d => row.put b x.toNat (len+d+1)
    | none => row) s
  scanUses a b seeded

def gpr (fn : SinterFunc) (r : VReg) : Bool :=
  match fn.regTypes[r.toNat]? with
  | some .i64 | some .i32 | some .i16 | some .i8 => true
  | _ => false

abbrev Slots := Array (VReg × Nat)

def entryUse (xs : Slots) (x : VReg) : Option Nat :=
  xs.findSome? fun p => if p.1 == x then some p.2 else none

-- Parallel arrays keep the register and distance immediate. The byte
-- map filters misses without searching. Preserve oldest-first order on
-- removal, including when two residents have equal next-use distances.
private structure Resident where
  names : Array VReg
  times : Array Nat
  present : ByteArray

private def Resident.empty (k : Nat) (present : ByteArray) : Resident :=
  let cap := min present.size (k+1)
  ⟨Array.emptyWithCapacity cap,Array.emptyWithCapacity cap,present⟩

private def Resident.reset (w : Resident) : ByteArray :=
  w.names.foldl (fun a r => a.set! r.toNat 0) w.present

private def Resident.entries (w : Resident) : Slots := Id.run do
  let mut xs := Array.emptyWithCapacity w.names.size
  for r in w.names, d in w.times do xs := xs.push (r,d)
  return xs

@[inline] private def Resident.has (w : Resident) (r : VReg) :=
  w.present[r.toNat]?.getD 0 != 0

private def Resident.erase (w : Resident) (i : Nat) : Resident :=
  let r := w.names[i]!
  ⟨w.names.eraseIdxIfInBounds i, w.times.eraseIdxIfInBounds i, w.present.set! r.toNat 0⟩

private def Resident.touch (w : Resident) (r : VReg) (d : Nat) : Resident :=
  let w := if w.has r then w.erase (w.names.idxOf r) else w
  ⟨w.names.push r, w.times.push d, w.present.set! r.toNat 1⟩

private def Resident.farthest (w : Resident) : Nat := Id.run do
  let mut best := 0
  for i in [1:w.times.size] do
    if w.times[i]! >= w.times[best]! then best := i
  return best

private def Resident.admit (w : Resident) (k : Nat) (r : VReg) (d : Nat) : Resident × Option VReg :=
  let w := w.touch r d
  if w.names.size ≤ k then (w,none) else
  let i := w.farthest
  let victim := w.names[i]!
  (w.erase i,some victim)

private abbrev Lookup := Array Nat → Nat → Nat
private def afterUse : Lookup := fun xs i => xs.toList[i]?.getD 0
private def afterUseExec : Lookup := fun xs i => xs[i]?.getD 0

private theorem afterUse_eq : afterUse = afterUseExec := by
  funext xs i
  simp only [afterUse,afterUseExec,Array.getElem?_toList]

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

private structure Policy where
  fn : SinterFunc
  flow : TreeScan.FlowFlat
  k : Nat
  limit : Nat
  fixed : Bool
  record : Bool
  lookup : Lookup

private structure Work where
  w : Resident
  cold : Array Bool
  evict : List VReg := []
  load : List VReg := []

private def Work.admit (s : Work) (k : Nat) (r : VReg) (d : Nat) (record : Bool) : Work :=
  let (w,victim) := s.w.admit k r d
  match victim with
  | none => { s with w }
  | some x =>
    { s with w, cold := s.cold.set! x.toNat true,
             evict := if record then x :: s.evict else s.evict }

private def unanimous {width : Nat} (ends : Array (BitSet width)) (incoming : List Nat)
    (x : VReg) : Bool := Id.run do
  if incoming.isEmpty then return false
  for p in incoming do
    if !(TreeScan.liveRow ends p).mem x then return false
  return true

-- Common entries arrive in ABI then descending register order. Keep
-- the register names only, since next-use costs are indexed directly.
private structure Candidates where
  names : Array VReg
  common : Array VReg
  pending : Array VReg

private def selectEntry (p : Policy) (b : Nat) (header : Bool) (ends : Array (BitSet p.flow.width))
    (next : NextUses) (cold : Array Bool) (buf : Candidates) : Candidates := Id.run do
  let names := p.flow.params[b]!.foldl Array.push (buf.names.shrink 0)
  let names := (p.flow.liveIn b).foldSetBitsDesc Array.push names
  let mut common := buf.common.shrink 0
  let mut pending := buf.pending.shrink 0
  for x in names do
    if gpr p.fn x && !(p.fixed && cold[x.toNat]!) && next.get b x.toNat != 0 then
      if common.size < p.k && !header && unanimous ends p.flow.pred[b]! x then
        common := common.push x
      else pending := pending.push x
  return ⟨names,common,pending⟩

private def enterBlock (p : Policy) (next : NextUses) (buf : Candidates) (s : Work) : Work := Id.run do
  let room := p.k - buf.common.size
  let mut s := s
  for i in [:buf.pending.size] do
    let x := buf.pending[buf.pending.size-1-i]!
    s := s.admit room x (next.first[x.toNat]! - 1) false
  for x in buf.common do
    s := { s with w := s.w.touch x (next.first[x.toNat]! - 1) }
  return s

private def limitCall (p : Policy) (s : Work) : Work := Id.run do
  if s.w.names.size ≤ p.limit then return s
  let names := s.w.names
  let times := s.w.times
  let mut s := { s with w := Resident.empty p.k s.w.reset }
  for i in [:names.size] do
    let j := names.size-1-i
    s := s.admit p.limit names[j]! times[j]! p.record
  return s

-- Use the distance recorded at the exact operand index. The original
-- reverse update order matters when two last uses tie at the next call.
private def advance (a : TreeScan.Operands) (after : Array Nat) (pc : Nat) (w : Resident) :
    Resident := Id.run do
  let mut w := w
  let stop := a.reads (pc+1)
  for j in [:stop - a.reads pc] do
    let i := stop-1-j
    let r := a.regs[i]!
    if w.has r then
      let d := after[i]!
      w := if d == 0 then w.erase (w.names.idxOf r) else w.touch r (d-1)
  return w

private def readArgs (p : Policy) (pc pos : Nat) (s : Work) : Work := Id.run do
  let a := p.flow.operands
  let mut s := s
  for i in [a.reads pc:a.writes pc] do
    let r := a.regs[i]!
    if gpr p.fn r && !(p.fixed && s.cold[r.toNat]!) && !s.w.has r then
      s := s.admit p.k r pos p.record
      if p.record then s := { s with load := r :: s.load }
  return s

private def writeResults (p : Policy) (after : Array Nat) (pc : Nat) (s : Work) : Work := Id.run do
  let a := p.flow.operands
  let mut s := s
  for i in [a.writes pc:a.reads (pc+1)] do
    let r := a.regs[i]!
    if gpr p.fn r then
      let d := p.lookup after i
      if d != 0 then s := s.admit p.k r (d-1) p.record
  return s

private def walk (p : Policy) (b : Nat) (after : Array Nat) (s : Work) : Work × List Step := Id.run do
  let start := p.flow.operands.blocks[b]!
  let mut s := s
  let mut ops := []
  let mut pc := start
  for sl in p.flow.bodies[b]! do
    s := readArgs p pc (pc-start) s
    s := { s with w := advance p.flow.operands after pc s.w }
    if let .call .. := sl then s := limitCall p s
    s := writeResults p after pc s
    if p.record then
      ops := (⟨sl,s.evict,s.load⟩ : Step) :: ops
      s := { s with evict := [], load := [] }
    pc := pc + 1
  return (s,ops.reverse)

private def leaveBlock (s : Work) : Work :=
  let present := s.w.reset
  { s with w := ⟨s.w.names.shrink 0,s.w.times.shrink 0,present⟩ }

private structure Planner (width : Nat) where
  next : NextUses
  work : Work
  candidates : Candidates
  steps : Array (List Step)
  entries : Array Slots
  ends : Array (BitSet width)

private def planBlock (p : Policy) (out : Nat → Option Nat) (ls : Loops)
    (state : Planner p.flow.width) (id : UInt32) : Planner p.flow.width :=
  let b := id.toNat
  let next := nextUses p.flow b out state.next
  let buf := selectEntry p b ls.heads[b]! state.ends next state.work.cold state.candidates
  let start := enterBlock p next buf state.work
  let entries := if p.record then state.entries.set! b start.w.entries else state.entries
  let (done,ops) := walk p b next.after start
  let steps := if p.record then state.steps.set! b ops else state.steps
  let live := done.w.names.foldl BitSet.insert (BitSet.empty p.flow.width)
  ⟨next,leaveBlock done,buf,steps,entries,state.ends.set! b live⟩

private def planWith (out : Nat → Option Nat) (ls : Loops) (tree : TreeScan.Tree) (p : Policy) :
    Plan :=
  let nr := p.fn.numRegs.toNat
  let nb := p.fn.blocks.size
  let next : NextUses := ⟨Array.replicate nr nb,Array.replicate nr 0,
    Array.replicate p.flow.operands.regs.size 0⟩
  let s : Work := { w := Resident.empty p.k (ByteArray.mk (Array.replicate nr 0)),
                    cold := Array.replicate nr false }
  let cap := min nr (p.k+1)
  let buf : Candidates := ⟨Array.emptyWithCapacity cap,Array.emptyWithCapacity cap,
    Array.emptyWithCapacity cap⟩
  let rows := if p.record then nb else 0
  let init : Planner p.flow.width := ⟨next,s,buf,Array.replicate rows [],
    Array.replicate rows #[],Array.replicate nb (BitSet.empty p.flow.width)⟩
  let result := tree.rpo.foldl (planBlock p out ls) init
  ⟨result.steps,result.work.cold,result.entries,ls.depth⟩

def planFrom (next : MinFlat) (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k limit : Nat) (fixed : Bool) :=
  planWith next.outs.get next.loops tree ⟨fn,flow,k,limit,fixed,true,afterUseExec⟩

def planReference (out : Nat → Option Nat) (ls : Loops) (fn : SinterFunc) (flow : TreeScan.FlowFlat)
    (tree : TreeScan.Tree) (k limit : Nat) (fixed : Bool) :=
  planWith out ls tree ⟨fn,flow,k,limit,fixed,true,afterUse⟩

theorem planFrom_eq (next : MinFlat) : planReference next.outs.get next.loops = planFrom next := by
  funext fn flow tree k limit fixed
  rw [planReference,planFrom,afterUse_eq]

/-- Register coloring only needs fixed homes. Skip the per-instruction
    load/eviction trace and entry snapshots in this mode. -/
def coldHomes (ls : Loops) (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k : Nat) : Array Bool :=
  let next := distancesWith bestExec fn flow tree ls
  (planWith next.outs.get ls tree ⟨fn,flow,k,k,true,false,afterUseExec⟩).cold

def planUsing (ls : Loops) (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k callLimit : Nat) (fixedHomes : Bool := false) : Plan :=
  let next := distancesWith bestExec fn flow tree ls
  planFrom next fn flow tree k callLimit fixedHomes

def plan (fn : SinterFunc) (flow : TreeScan.FlowFlat) (tree : TreeScan.Tree)
    (k callLimit : Nat) (fixedHomes : Bool := false) : Plan :=
  planUsing (loops flow tree) fn flow tree k callLimit fixedHomes

/-- Index the pressure points a name occupies, including points in
different arms of a branch. Only oversubscribed rows matter. An empty
column therefore never needs a home on the stack. -/
private def columns (n : Nat) (peaks : Array (Array VReg)) :
    Array (List Nat) × Array Nat := Id.run do
  let mut rows := Array.replicate n []
  let mut lengths := Array.replicate n 0
  for peak in peaks, j in [:peaks.size] do
    for r in peak do
      rows := rows.modify r.toNat (j :: ·)
      lengths := lengths.modify r.toNat (· + 1)
  return (rows,lengths)

/-- Reserve the densest live ranges first. Charge a fixed cost per
stack home in addition to the loop-weighted references. Length counts
instructions under pressure, without multiplying by loop frequency a
second time. The same assignment must fit every arm on which it lives.
Once a row is full all later candidates in that row must go to memory,
so no final eviction can be redundant. Ties prefer the older name. -/
def pressureHomes (peaks : Array (Array VReg)) (k : Nat) (refs : Array Nat)
    (setup : Nat) : Array Bool := Id.run do
  let (rows,lengths) := columns refs.size peaks
  let names := (List.range refs.size).filter fun i => lengths[i]! != 0
  let before : Nat → Nat → Bool := fun i j =>
    (refs[i]! + setup) * lengths[j]! >= (refs[j]! + setup) * lengths[i]!
  let order := if names.length ≤ 16 then
      (names.toArray.insertionSort fun i j => !before j i).toList
    else List.MergeSort.Internal.mergeSortTR₂ names before
  let mut room := Array.replicate peaks.size k
  let mut cold := Array.replicate refs.size false
  for i in order do
    let points := rows[i]!
    if points.any (fun j => room[j]! == 0) then
      cold := cold.set! i true
    else
      for j in points do room := room.set! j (room[j]! - 1)
  return cold

-- One outer live-through frees both peaks. The loop-carried names
-- occupy one each, but both are read on every trip around the loop.
set_option maxRecDepth 32768 in
theorem pressureHomes_crossing :
    pressureHomes #[#[0,1],#[0,2]] 1 #[2,10,10] 8 = #[true,false,false] := by
  decide +kernel

-- Only the endpoints of unresolved copies need adjacency lists. In SSA
-- a definition interferes with the other live values at its write phase.
-- Add both directions: an earlier definition can be the cheaper end of a
-- back edge to recolor. A dying read belongs only to the preceding phase.
private def connect (wanted : Array Bool) (edges : TreeScan.RegRows)
    (live : Array VReg) (r : VReg) : TreeScan.RegRows := Id.run do
  let mut edges := edges
  let keep := wanted[r.toNat]?.getD false
  for s in live do
    if r == s then continue
    if keep then edges := edges.modify r.toNat (·.push s)
    if wanted[s.toNat]?.getD false then edges := edges.modify s.toNat (·.push r)
  return edges

def copyInterference (f : TreeScan.FlowFlat) (wanted : Array Bool) : TreeScan.RegRows := Id.run do
  let a := f.operands
  let mut edges := Array.replicate wanted.size #[]
  for b in [:f.bodies.size] do
    let mut live := (f.liveOut b).foldSetBits Array.push #[]
    let stop := a.blocks[b+1]!
    for j in [:stop - a.blocks[b]!] do
      let pc := stop-1-j
      -- All stored results (including both halves of a wide multiply)
      -- are simultaneous. Dead results have no location.
      for i in [a.writes pc:a.reads (pc+1)] do
        edges := connect wanted edges live a.regs[i]!
      for i in [a.writes pc:a.reads (pc+1)] do live := live.erase a.regs[i]!
      for i in [a.reads pc:a.writes pc] do
        let r := a.regs[i]!
        if !live.contains r then live := live.push r
    for r in f.params[b]! do edges := connect wanted edges live r
  return edges

end Sinter.Opt.Min
