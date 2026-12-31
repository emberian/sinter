/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SsaCore
import Sinter.Refine.BitSet

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir Sinter.Refine

/-- Extract value registers *used* (read) by a `SinterSlot` (excluding erased linear tokens/guards). -/
def slotUses (fn : SinterFunc) (s : SinterSlot) : List VReg :=
  match s with
  | .const64 .. | .viewLen .. | .observePt .. | .trap .. => []
  | .mov _ _ src => [src]
  | .alu _ _ s1 s2 => [s1, s2]
  | .aluImm _ _ s1 _ => [s1]
  | .wide _ _ _ s1 s2 s3 => if s3 == noReg then [s1, s2] else [s1, s2, s3]
  | .cmp _ _ _ s1 s2 => [s1, s2]
  | .select _ _ c vt vf => [c, vt, vf]
  | .sliceLoad _ _ _ _ idx _ _ => [idx]
  | .sliceStore _ _ _ idx valReg _ _ => [idx, valReg]
  | .atomicOr64 _ _ val _ => [val]
  | .atomicLoad64 _ _ _ _ i .. => [i]
  | .atomicStore64 _ _ _ i x .. | .atomicRmw64 _ _ _ _ _ i x .. => [i,x]
  | .atomicCas64 _ _ _ _ i x y .. => [i,x,y]
  | .atomicFence .. => []
  | .call _ _ _ _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .fpSimd _ _ s1 s2 s3 _ =>
    [s1] ++ (if s2 == noReg then [] else [s2]) ++ (if s3 == noReg then [] else [s3])
  | .shapeGuard _ obj _ _ => [obj]
  | .shapeLoad _ obj _ _ _ => [obj]
  | .shapeStore _ obj valReg _ _ _ => [obj, valReg]
  | .br _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .brTable r .. => [r]
  | .brCond cond _ tOff tCnt _ fOff fCnt _ =>
    [cond] ++ (fn.getArgs tOff tCnt).getD [] ++ (fn.getArgs fOff fCnt).getD []
  | .tailCall _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .ret _ valReg _ => [valReg]

/-- Extract non-erased value registers *defined* by a `SinterSlot`. -/
def slotDefs (s : SinterSlot) : List VReg :=
  match s with
  | .const64 _ d _ | .mov _ d _ | .alu _ d _ _ | .aluImm _ d _ _
  | .cmp _ _ d _ _ | .select _ d _ _ _ | .sliceLoad _ _ d _ _ _ _
  | .viewLen d _ _ | .call _ d _ _ _ _ _ | .fpSimd _ d _ _ _ _
  | .atomicLoad64 d .. | .atomicCas64 d .. | .atomicRmw64 _ d ..
  | .shapeLoad d _ _ _ _ => [d]
  | .wide _ dLo dHi _ _ _ => [dLo, dHi]
  | .atomicStore64 .. | .atomicFence ..
  | .sliceStore .. | .atomicOr64 .. | .observePt .. | .shapeGuard .. | .shapeStore ..
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => []

namespace TreeScan

abbrev RegRows := Array (Array VReg)
abbrev Obs := UInt32 × UInt16 × UInt32 × List VReg

structure Tree where
  rpo : Array UInt32
  idom : Array UInt32
  order : Array UInt32

/-- One operand stream shared by the two targets and all coloring trials.
    Each slot has two adjacent ranges, reads then writes. The last offset
    doubles as the beginning of the next slot. Use the supplied slices
    even if they are noncontiguous in the source instruction slab. -/
structure Operands where
  blocks : Array Nat := #[]
  offsets : Array Nat := #[0]
  regs : Array VReg := #[]
  deriving Inhabited

@[inline] def Operands.reads (a : Operands) (pc : Nat) := a.offsets[2*pc]!
@[inline] def Operands.writes (a : Operands) (pc : Nat) := a.offsets[2*pc+1]!

private def Operands.startBlock (a : Operands) : Operands :=
  { a with blocks := a.blocks.push (a.offsets.size / 2) }

private def Operands.append (a : Operands) (uses defs : List VReg) : Operands :=
  let rs := uses.foldl Array.push a.regs
  let split := rs.size
  let rs := defs.foldl Array.push rs
  ⟨a.blocks,(a.offsets.push split).push rs.size,rs⟩

structure GraphData extends Tree where
  bodies : Array (List SinterSlot)
  params : RegRows
  pred : Array (List Nat)
  succ : Array (List Nat)
  defs : Array UInt32
  used : Array Bool
  partners : RegRows
  operands : Operands

structure FlowFlat extends GraphData where
  width : Nat
  widthOk : width ≤ 1024
  ins : Array (BitSet width)
  outs : Array (BitSet width)

-- The ordinary get! takes an eager Inhabited argument. For a dependent
-- row that would allocate a full zero bitmap even on a successful read.
@[inline] def liveRow {w : Nat} (rows : Array (BitSet w)) (i : Nat) : BitSet w :=
  if h : i < rows.size then rows[i] else rows[i]!

@[inline] def FlowFlat.liveIn (f : FlowFlat) (b : Nat) := liveRow f.ins b
@[inline] def FlowFlat.liveOut (f : FlowFlat) (b : Nat) := liveRow f.outs b

def successors (fn : SinterFunc) (nb : Nat) (body : List SinterSlot) : List Nat :=
  let edges := match body.getLast? with
    | some (.br t ..) => [t.toNat]
    | some (.brTable _ o n d _) => fn.tableEdges o n d
    | some (.brCond _ t _ _ f ..) => if t == f then [t.toNat] else [t.toNat,f.toNat]
    | _ => []
  edges.filter (· < nb)

private def link (a : RegRows) (x y : VReg) : RegRows :=
  if x == y || x.toNat >= a.size || y.toNat >= a.size then a else
    let a := a.modify x.toNat (·.push y)
    a.modify y.toNat (·.push x)

private def edge (fn : SinterFunc) (ps a : RegRows) (b o : UInt16) (c : UInt8) :=
  let targets := ps[b.toNat]?.getD #[]
  Id.run do
    let mut acc := a
    for x in (fn.getArgs o c).getD [], y in targets do
      acc := link acc x y
    return acc

/-- Iterative DFS. Finish events give reverse postorder without a
recursive call per successor on the native stack. -/
private def dfs (succ : Array (List Nat)) :
    Nat → List (Nat × Bool) → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, seen, acc | _, [], seen, acc => (seen,acc)
  | n+1, (b,exit) :: todo, seen, acc =>
    if exit then dfs succ n todo seen (b :: acc)
    else if seen[b]! then dfs succ n todo seen acc
    else dfs succ n ((succ[b]!.map (·,false)) ++ (b,true) :: todo) (seen.set! b true) acc

-- One row per block. Input is the union of local and successor demand
-- with the block's definitions removed. Outgoing edge arguments count
-- as local reads, and parameter definitions stop propagation on re-entry.
private abbrev Matrix (w : Nat) := Array (BitSet w)
private abbrev Transfer := {w : Nat} → List Nat → Fin w → Matrix w →
  UInt64 → UInt64 → UInt64 × UInt64

-- Avoid constructing a full-width default row at every successor word.
@[inline] private def incoming {w : Nat} (ins : Matrix w) (q : Nat) (j : Fin w) :=
  if h : q < ins.size then ins[q].word j j.isLt else 0

private def transfer : Transfer := fun succ j ins uses defs =>
  let out := (succ.map (fun q => incoming ins q j)).foldl (· ||| ·) 0
  ((uses &&& ~~~defs) ||| (out &&& ~~~defs), out)

@[inline] private def transferExec : Transfer := fun succ j ins uses defs =>
  let out := succ.foldl (fun w q => w ||| incoming ins q j) 0
  ((uses ||| out) &&& ~~~defs, out)

private theorem transfer_eq : @transfer = @transferExec := by
  funext width succ j ins uses defs
  simp only [transfer, transferExec, List.foldl_map, Prod.mk.injEq, and_true]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_or]
  generalize (uses.toBitVec.getLsbD i) = u
  generalize ((~~~defs).toBitVec.getLsbD i) = d
  cases u <;> cases d <;> simp

private structure LiveWork (width : Nat) where
  ins : Matrix width
  outs : Matrix width
  dirty : Array Bool

private def solveLive (step : Transfer) (pred succ : Array (List Nat))
    {width : Nat} (uses defs : Matrix width) (words : List (Fin width)) (order : List Nat) :
    Nat → LiveWork width → LiveWork width
  | 0, state => state
  | n+1, state =>
    let (state,again) := order.foldl (init := (state,false)) fun (st,again) b =>
      if !st.dirty[b]! then (st,again) else
      let use := liveRow uses b
      let kill := liveRow defs b
      let (inRow,outRow,change) := words.foldl (init := (liveRow st.ins b,liveRow st.outs b,false))
          fun (input,output,change) j =>
        let (x,y) := step succ[b]! j st.ins (use.word j j.isLt) (kill.word j j.isLt)
        let diff := input.word j j.isLt != x
        (if diff then input.put j j.isLt x else input, output.put j j.isLt y, change || diff)
      let ins := if change then st.ins.set! b inRow else st.ins
      let outs := st.outs.set! b outRow
      let dirty := st.dirty.set! b false
      if change then
        let dirty := pred[b]!.foldl (fun a p => a.set! p true) dirty
        (⟨ins,outs,dirty⟩,again || !pred[b]!.isEmpty)
      else (⟨ins,outs,dirty⟩,again)
    if again then solveLive @step pred succ uses defs words order n state else state

-- Block identifiers in the IR are 16 bits. Use one extra word of
-- range for the unreachable sentinel and dense reverse-postorder ranks.
def ranks (n : Nat) (order : List Nat) :=
  order.zipIdx.foldl (fun a (b,i) => a.set! b i.toUInt32) (Array.replicate n n.toUInt32)

private def number : List Nat → Nat → Array UInt32 → Array UInt32
  | [], _, a => a
  | b :: bs, i, a => number bs (i+1) (a.set! b i.toUInt32)

def ranksExec (n : Nat) (order : List Nat) :=
  number order 0 (Array.replicate n n.toUInt32)

theorem ranks_eq : ranks = ranksExec := by
  have aux (bs : List Nat) (i : Nat) (a : Array UInt32) :
      (bs.zipIdx i).foldl (fun a (b,j) => a.set! b j.toUInt32) a = number bs i a := by
    induction bs generalizing i a with
    | nil => rfl
    | cons b bs ih => rw [List.zipIdx_cons, List.foldl_cons, number, ih]
  funext n order
  exact aux order 0 _

-- A reverse-RPO walk contracts inner natural loops first. The owner
-- links form the nesting forest. A separate representative table is
-- compressed on lookup, so contracting an outer loop never scans the
-- predecessors of an already contracted inner body.
private structure Forest where
  owner : Array UInt32
  repr : Array UInt32
  head : Array Bool

private def root (n : Nat) : Nat → Array UInt32 → Nat → Nat × Array UInt32
  | 0, a, _ => (n,a)
  | fuel+1, a, b =>
    let p := a[b]!.toNat
    if p == b then (b,a) else
    let (r,a) := root n fuel a p
    (r,a.set! b r.toUInt32)

private def contract (pred : Array (List Nat)) (rank : Array UInt32) (h : Nat) :
    Nat → List Nat → Forest → Option Forest
  | _, [], f => some f
  | 0, _ :: _, _ => none
  | fuel+1, p :: ps, f =>
    let n := pred.size
    let (b,repr) := root n (n+1) f.repr p
    -- A predecessor before the header witnesses a side entry.
    if b >= n || rank[b]! < rank[h]! then none else
    if b == h then contract pred rank h fuel ps {f with repr} else
    contract pred rank h fuel (pred[b]! ++ ps)
      ⟨f.owner.set! b h.toUInt32,repr.set! b h.toUInt32,f.head⟩

private def forest? (pred : Array (List Nat)) (post : List Nat) (rank : Array UInt32)
    (fuel : Nat) : Option Forest := do
  let n := pred.size
  let mut f : Forest := ⟨Array.replicate n n.toUInt32, (Array.range n).map Nat.toUInt32,
    Array.replicate n false⟩
  for h in post do
    let latches := pred[h]!.filter fun b => rank[b]! >= rank[h]!
    if !latches.isEmpty then
      f ← contract pred rank h fuel latches {f with head := f.head.set! h true}
  return f

-- First solve without back edges in postorder. A value live on entry
-- to the header is live around every path returning to it. Propagate
-- those words from outer to inner loops. Check for a conflicting local
-- definition before relying on the SSA dominance property.
private def around {width : Nat} (forest : Forest) (rpo : List Nat)
    (words : List (Fin width)) (defs : Matrix width)
    (w : LiveWork width) : Option (LiveWork width) := do
  let mut ins := w.ins
  let mut outs := w.outs
  for b in rpo do
    let h := forest.owner[b]!.toNat
    let head := forest.head[b]!
    if h == forest.owner.size && !head then continue
    let mut input := liveRow ins b
    let mut output := liveRow outs b
    if h != forest.owner.size then
      let inherited := liveRow ins h
      let kill := liveRow defs b
      for j in words do
        if inherited.word j j.isLt &&& kill.word j j.isLt != 0 then return ← none
      input := input.union inherited
      if !head then output := output.union inherited
      ins := ins.set! b input
    if head then output := output.union input
    outs := outs.set! b output
  return ⟨ins,outs,#[]⟩

private def solveGraph (step : Transfer) (pred succ : Array (List Nat)) {width : Nat}
    (uses defs : Matrix width) (forward : Bool) : LiveWork width := Id.run do
  let nb := pred.size
  let words := List.finRange width
  let empty := Array.replicate nb (BitSet.empty width)
  let init : LiveWork width := ⟨empty,empty,Array.replicate nb true⟩
  if nb == 0 || width == 0 then return init
  let solve := solveLive @step pred succ uses defs words
  -- A single sweep from empty rows visits every block exactly once.
  -- Only the iterative fallback needs to mark changed predecessors.
  let sweep (order : List Nat) : LiveWork width := Id.run do
    let mut ins := empty
    let mut outs := empty
    for b in order do
      let use := liveRow uses b
      let kill := liveRow defs b
      let mut input := BitSet.empty width
      let mut output := BitSet.empty width
      for j in words do
        let (x,y) := step succ[b]! j ins (use.word j j.isLt) (kill.word j j.isLt)
        input := input.put j j.isLt x
        output := output.put j j.isLt y
      ins := ins.set! b input
      outs := outs.set! b output
    return ⟨ins,outs,#[]⟩
  if forward then return sweep (List.range nb).reverse
  let fuel := succ.foldl (fun n es => n + es.length) (2*nb+1)
  let (_,rpo) := dfs succ fuel [(0,false)] (Array.replicate nb false) []
  if rpo.length != nb then return solve (List.range nb).reverse (nb+1) init
  let post := rpo.reverse
  let some forest := forest? pred post (ranksExec nb rpo) fuel | return solve post (nb+1) init
  let some live := around forest rpo words defs (sweep post)
    | return solve post (nb+1) init
  return live

private def meet (rank parent : Array UInt32) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | n+1, x, y =>
    if x == y then x
    else if rank[x]! > rank[y]! then meet rank parent n parent[x]!.toNat y
    else meet rank parent n x parent[y]!.toNat

-- Cooper, Harvey and Kennedy. Only reachable predecessors participate.
private def solveDom (pred : Array (List Nat)) (rpo : List Nat) (rank : Array UInt32) :
    Nat → Array UInt32 → Array UInt32
  | 0, p => p
  | n+1, p =>
    let (p,changed) := rpo.foldl (init := (p,false)) fun (ps,changed) b =>
      if b == 0 then (ps,changed) else
      let idom := pred[b]!.foldl (init := ps.size) fun best q =>
        if ps[q]!.toNat == ps.size then best
        else if best == ps.size then q
        else meet rank ps (2*ps.size) best q
      if ps[b]!.toNat == idom then (ps,changed) else (ps.set! b idom.toUInt32,true)
    if changed then solveDom pred rpo rank n p else p

private def preorder (children : Array (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc | _, [], acc => acc.reverse
  | n+1, b :: todo, acc => preorder children n (children[b]! ++ todo) (b :: acc)

def buildTree (pred succ : Array (List Nat)) : Tree := Id.run do
  let n := succ.size
  if n <= 1 then return ⟨Array.replicate n 0,Array.replicate n 0,Array.replicate n 0⟩
  let fuel := succ.foldl (fun k es => k + es.length) (2*n+1)
  let (seen,rpo) := dfs succ fuel [(0,false)] (Array.replicate n false) []
  let rank := ranksExec n rpo
  let parent := (solveDom pred rpo rank n ((Array.replicate n n.toUInt32).set! 0 0))
  let mut children := Array.replicate n ([] : List Nat)
  for b in rpo.reverse do
    let p := parent[b]!.toNat
    if b != p && p < n then children := children.set! p (b :: children[p]!)
  let mut seenAll := seen
  let mut restRpo : List Nat := []
  -- Order unreachable components in reverse postorder (starting from roots
  -- with no predecessors first, then any remaining cyclic components) so
  -- every defining block precedes blocks it dominates even when unreachable.
  for b in [:n] do
    if !seenAll[b]! && pred[b]!.isEmpty then
      let (s', r') := dfs succ fuel [(b,false)] seenAll []
      seenAll := s'
      restRpo := restRpo ++ r'
  for b in [:n] do
    if !seenAll[b]! then
      let (s', r') := dfs succ fuel [(b,false)] seenAll []
      seenAll := s'
      restRpo := restRpo ++ r'
  let indices := fun (xs : List Nat) => xs.foldl (fun a i => a.push i.toUInt32) (Array.emptyWithCapacity n)
  return ⟨indices (rpo ++ restRpo),parent,indices (preorder children n [0] [] ++ restRpo)⟩

@[inline] def dominators (flow : FlowFlat) : Tree := flow.toTree

-- The block walk owns the operand stream and both liveness matrices.
-- Keep graph edges and solver state out of the per-instruction loop.
private structure Facts (width : Nat) where
  defs : Array UInt32
  used : Array Bool
  partners : RegRows
  operands : Operands
  uses : Matrix width
  kills : Matrix width

private def scanBody {width : Nat} (fn : SinterFunc) (params : RegRows) (b : Nat)
    (body : List SinterSlot) (facts : Facts width) : Facts width := Id.run do
  let nr := facts.defs.size
  let site := b.toUInt32
  let mut defs := facts.defs
  let mut used := facts.used
  let mut partners := facts.partners
  let mut operands := facts.operands.startBlock
  let mut kill := BitSet.empty width
  let mut use := BitSet.empty width
  for r in params[b]! do
    if r.toNat < nr then
      defs := defs.set! r.toNat site
      kill := kill.insert r
  for sl in body do
    let ds := slotDefs sl
    let us := slotUses fn sl
    operands := operands.append us ds
    for r in ds do
      if r.toNat < nr then
        defs := defs.set! r.toNat site
        kill := kill.insert r
    for r in us do
      if r.toNat < nr then
        use := use.insert r
        used := used.set! r.toNat true
    partners := match sl with
      | .mov _ x y => link partners x y
      | .br t o c _ => edge fn params partners t o c
      | .brCond _ t o c f p k _ => edge fn params (edge fn params partners t o c) f p k
      | _ => partners
  return ⟨defs,used,partners,operands,facts.uses.push use,facts.kills.push kill⟩

private def analyzeBy (step : Transfer) (fn : SinterFunc) (bodies : Array (List SinterSlot)) : FlowFlat := Id.run do
  let nb := fn.blocks.size
  let nr := fn.numRegs.toNat
  let width := (nr+63)/64
  let params := fn.blocks.map fun b => ((fn.getArgs b.paramsOff b.paramsCnt).getD []).toArray
  let count := min fn.numOps.toNat (fn.opsSlab.size / 16)
  let operands : Operands := ⟨Array.emptyWithCapacity (nb+1),
    (Array.emptyWithCapacity (2*count+1)).push 0, Array.emptyWithCapacity (3*count)⟩
  let mut facts : Facts width := ⟨Array.replicate nr nb.toUInt32,Array.replicate nr false,
    Array.replicate nr #[],operands,Array.emptyWithCapacity nb,Array.emptyWithCapacity nb⟩
  let mut pred : Array (List Nat) := Array.replicate nb []
  let mut succ := Array.emptyWithCapacity nb
  let mut forward := true
  for b in [:nb] do
    let body := bodies[b]!
    let es := successors fn nb body
    succ := succ.push es
    for t in es do
      if t ≤ b then forward := false
      pred := pred.set! t (b :: pred[t]!)
    facts := scanBody fn params b body facts
  let w := solveGraph @step pred succ facts.uses facts.kills forward
  have bound : width ≤ 1024 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr
    (Nat.lt_trans (Nat.add_lt_add_right fn.numRegs.toNat_lt 63) (by decide)))
  return ⟨⟨buildTree pred succ,bodies,params,pred,succ,facts.defs,facts.used,
    facts.partners,facts.operands.startBlock⟩,width,bound,w.ins,w.outs⟩

def analyzeWithSlices := analyzeBy @transferExec
def analyzeReference := analyzeBy @transfer

theorem analyzeWithSlices_eq : analyzeReference = analyzeWithSlices := by
  rw [analyzeReference,analyzeWithSlices,transfer_eq]

def analyze (fn : SinterFunc) : FlowFlat :=
  analyzeWithSlices fn (fn.blockSlices.getD (Array.replicate fn.blocks.size []))

end TreeScan
end Sinter.Backend
