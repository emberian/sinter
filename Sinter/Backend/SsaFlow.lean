/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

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

abbrev LiveSets := Array (List VReg)
abbrev Obs := UInt32 × UInt16 × UInt32 × List VReg

structure Flow where
  bodies : Array (List SinterSlot)
  params : LiveSets
  pred : Array (List Nat)
  succ : Array (List Nat)
  ins : LiveSets
  outs : LiveSets
  used : Array Bool
  partners : LiveSets

def successors (fn : SinterFunc) (nb : Nat) (body : List SinterSlot) : List Nat :=
  let edges := match body.getLast? with
    | some (.br t ..) => [t.toNat]
    | some (.brTable _ o n d _) => fn.tableEdges o n d
    | some (.brCond _ t _ _ f ..) => if t == f then [t.toNat] else [t.toNat,f.toNat]
    | _ => []
  edges.filter (· < nb)

private def link (a : LiveSets) (x y : VReg) : LiveSets :=
  if x == y || x.toNat >= a.size || y.toNat >= a.size then a else
    let a := a.set! x.toNat (y :: a[x.toNat]!)
    a.set! y.toNat (x :: a[y.toNat]!)

private def edge (fn : SinterFunc) (ps a : LiveSets) (b o : UInt16) (c : UInt8) :=
  ((fn.getArgs o c).getD [] |>.zip (ps[b.toNat]?.getD [])).foldl
    (fun acc (x,y) => link acc x y) a

private structure LiveWork where
  ins : LiveSets
  outs : LiveSets
  seen : Array Nat
  sent : Array Nat

-- Each non-local use seeds a backwards search. Stop at the defining
-- block, even on a back edge. A stamp avoids clearing a bitmap per value.
private def propagate (pred : Array (List Nat)) (d r : Nat) :
    Nat → List Nat → LiveWork → LiveWork
  | 0, _, w | _, [], w => w
  | n+1, b :: todo, w =>
    if b == d || w.seen[b]! == r then propagate pred d r n todo w else
    let w := { w with seen := w.seen.set! b r, ins := w.ins.set! b (r.toUInt16 :: w.ins[b]!) }
    let (todo,w) := pred[b]!.foldl (init := (todo,w)) fun (ts,s) p =>
      if s.sent[p]! == r then (ts,s) else
      (p :: ts, { s with sent := s.sent.set! p r, outs := s.outs.set! p (r.toUInt16 :: s.outs[p]!) })
    propagate pred d r n todo w

def analyzeWithSlices (fn : SinterFunc) (bodies : Array (List SinterSlot)) : Flow := Id.run do
  let nb := fn.blocks.size
  let nr := fn.numRegs.toNat
  let params := (fn.blocks.toList.map fun b => (fn.getArgs b.paramsOff b.paramsCnt).getD []).toArray
  let mut defs := Array.replicate nr nb
  let mut uses : Array (List Nat) := Array.replicate nr []
  let mut partners : LiveSets := Array.replicate nr []
  let mut pred : Array (List Nat) := Array.replicate nb []
  let mut succ := #[]
  for b in List.range nb do
    let es := successors fn nb bodies[b]!
    succ := succ.push es
    for t in es do pred := pred.set! t (b :: pred[t]!)
    for r in params[b]! do
      if r.toNat < nr then defs := defs.set! r.toNat b
    for sl in bodies[b]! do
      for r in slotDefs sl do
        if r.toNat < nr then defs := defs.set! r.toNat b
      for r in slotUses fn sl do
        if r.toNat < nr then
          let xs := uses[r.toNat]!
          if xs.head? != some b then uses := uses.set! r.toNat (b :: xs)
      partners := match sl with
        | .mov _ x y => link partners x y
        | .br t o c _ => edge fn params partners t o c
        | .brCond _ t o c f p k _ => edge fn params (edge fn params partners t o c) f p k
        | _ => partners
  let mut w : LiveWork := ⟨Array.replicate nb [],Array.replicate nb [],
    Array.replicate nb nr,Array.replicate nb nr⟩
  for r in List.range nr do
    -- At most nb different seeds and nb predecessor insertions.
    w := propagate pred defs[r]! r (2*nb) uses[r]! w
  return ⟨bodies,params,pred,succ,w.ins,w.outs,(uses.toList.map (!·.isEmpty)).toArray,partners⟩

def analyze (fn : SinterFunc) : Flow :=
  analyzeWithSlices fn (fn.blockSlices.getD (Array.replicate fn.blocks.size []))

/-- Iterative DFS. Finish events give reverse postorder without a
recursive call per successor on the native stack. -/
private def dfs (succ : Array (List Nat)) :
    Nat → List (Nat × Bool) → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, seen, acc | _, [], seen, acc => (seen,acc)
  | n+1, (b,exit) :: todo, seen, acc =>
    if exit then dfs succ n todo seen (b :: acc)
    else if seen[b]! then dfs succ n todo seen acc
    else dfs succ n ((succ[b]!.map (·,false)) ++ (b,true) :: todo) (seen.set! b true) acc

private def meet (rank parent : Array Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | n+1, x, y =>
    if x == y then x
    else if rank[x]! > rank[y]! then meet rank parent n parent[x]! y
    else meet rank parent n x parent[y]!

-- Cooper, Harvey and Kennedy. Only reachable predecessors participate.
private def solveDom (flow : Flow) (rpo : List Nat) (rank : Array Nat) :
    Nat → Array Nat → Array Nat
  | 0, p => p
  | n+1, p =>
    let (p,changed) := rpo.foldl (init := (p,false)) fun (ps,changed) b =>
      if b == 0 then (ps,changed) else
      let idom := flow.pred[b]!.foldl (init := ps.size) fun best q =>
        if ps[q]! == ps.size then best
        else if best == ps.size then q
        else meet rank ps (2*ps.size) best q
      if ps[b]! == idom then (ps,changed) else (ps.set! b idom,true)
    if changed then solveDom flow rpo rank n p else p

private def preorder (children : Array (List Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc | _, [], acc => acc.reverse
  | n+1, b :: todo, acc => preorder children n (children[b]! ++ todo) (b :: acc)

structure Tree where
  rpo : List Nat
  parent : Array Nat
  order : List Nat

def dominators (flow : Flow) : Tree := Id.run do
  let n := flow.succ.size
  if n <= 1 then return ⟨List.range n,#[0],List.range n⟩
  let (seen,rpo) := dfs flow.succ (4*n) [(0,false)] (Array.replicate n false) []
  let rank := rpo.zipIdx.foldl (fun a (b,i) => a.set! b i) (Array.replicate n n)
  let parent := solveDom flow rpo rank n ((Array.replicate n n).set! 0 0)
  let mut children := Array.replicate n ([] : List Nat)
  for b in rpo.reverse do
    let p := parent[b]!
    if b != p && p < n then children := children.set! p (b :: children[p]!)
  let mut seenAll := seen
  let mut restRpo : List Nat := []
  -- Order unreachable components in reverse postorder (starting from roots
  -- with no predecessors first, then any remaining cyclic components) so
  -- every defining block precedes blocks it dominates even when unreachable.
  for b in List.range n do
    if !seenAll[b]! && flow.pred[b]!.isEmpty then
      let (s', r') := dfs flow.succ (4*n) [(b,false)] seenAll []
      seenAll := s'
      restRpo := restRpo ++ r'
  for b in List.range n do
    if !seenAll[b]! then
      let (s', r') := dfs flow.succ (4*n) [(b,false)] seenAll []
      seenAll := s'
      restRpo := restRpo ++ r'
  return ⟨rpo ++ restRpo,parent,preorder children n [0] [] ++ restRpo⟩

end TreeScan
end Sinter.Backend
