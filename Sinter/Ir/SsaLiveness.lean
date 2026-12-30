/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaMin
import Std.Data.HashSet.Lemmas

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

namespace Sinter.Ir.WfFast

/-- Use the kernel's limb operations on arbitrary-precision naturals.
    The highest possible bit is 65535, even for malformed input. -/
def insert (set : Nat) (r : VReg) := set ||| (1 <<< r.toNat)
def has (set : Nat) (r : VReg) := set.testBit r.toNat
def bits : List VReg → Nat
  | [] => 0
  | x :: xs => insert (bits xs) x

theorem has_bits (xs : List VReg) : has (bits xs) = xs.contains := by
  funext r
  induction xs with
  | nil => simp [has, bits]
  | cons x xs ih =>
    unfold has at *
    simp [bits, insert, Nat.shiftLeft_eq, Nat.testBit_two_pow, ih, UInt16.toNat_inj,
          Bool.or_comm, eq_comm]

end Sinter.Ir.WfFast

namespace Sinter.Ir.Liveness
open Sinter.Backend Sinter.Cert

structure Flow where
  params : RegSet
  slots : List SinterSlot
  uses : RegSet
  defs : RegSet
  succs : List Nat

/-- Keep replay order alongside the membership index. A register number
is a UInt16, so even invalid input cannot request an unbounded shift. -/
private structure Indexed where
  regs : RegSet
  mask : Nat
  exactMask : mask = WfFast.bits regs

private def indexRegs (xs : RegSet) : Indexed := ⟨xs,WfFast.bits xs,rfl⟩

private def Indexed.add (s : Indexed) (r : VReg) : Indexed :=
  if WfFast.has s.mask r then s else
    ⟨r :: s.regs, WfFast.insert s.mask r, by rw [s.exactMask,WfFast.bits]⟩

private def Indexed.join (s : Indexed) (xs : RegSet) := xs.foldl Indexed.add s

private theorem Indexed.join_eq (s : Indexed) (xs : RegSet) :
    s.join xs = indexRegs (joinRegs s.regs xs) := by
  induction xs generalizing s with
  | nil => cases s with | mk rs m h => subst m; rfl
  | cons x xs ih =>
    rw [Indexed.join,List.foldl_cons,← Indexed.join,ih]
    simp only [Indexed.add,joinRegs,List.foldl_cons,s.exactMask,WfFast.has_bits]
    split <;> rfl

private def scan (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :=
  let (uses,defs) := slots.foldl (init := (indexRegs [],indexRegs params)) fun (u,d) sl =>
    (u.join ((slotUses fn sl).filter fun r => !WfFast.has d.mask r), d.join (slotDefs sl))
  (uses.regs,defs.regs)

private def scanList (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :=
  slots.foldl (init := (([] : RegSet), params)) fun (u,d) sl =>
    (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl))

private theorem scan_eq (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :
    scan fn params slots = scanList fn params slots := by
  suffices h : ∀ us ds : RegSet,
      slots.foldl (init := (indexRegs us,indexRegs ds)) (fun (u,d) sl =>
        (u.join ((slotUses fn sl).filter fun r => !WfFast.has d.mask r), d.join (slotDefs sl))) =
      (let p := slots.foldl (init := (us,ds)) (fun (u,d) sl =>
        (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl)))
       (indexRegs p.1,indexRegs p.2)) by
    unfold scan scanList
    rw [h]; rfl
  induction slots with
  | nil => intros; rfl
  | cons sl rest ih =>
    intro us ds
    simpa only [List.foldl_cons,Indexed.join_eq,indexRegs,WfFast.has_bits] using
      ih (joinRegs us ((slotUses fn sl).filter fun r => !ds.contains r)) (joinRegs ds (slotDefs sl))

def flowOf (fn : SinterFunc) (blk : SinterBlock) (slots : List SinterSlot) : Flow :=
  let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
  let (uses, defs) := if slots.length ≤ 32 then scanList fn params slots else scan fn params slots
  let succs := match slots.getLast? with
    | some (.br b ..) => [b.toNat]
    | some (.brTable _ off n d _) => fn.tableEdges off n d
    | some (.brCond _ t _ _ f ..) => [t.toNat, f.toNat]
    | _ => []
  ⟨params, slots, uses, defs, succs⟩

def liveOut (ins : List RegSet) (b : Flow) : RegSet :=
  b.succs.foldl (fun acc i => joinRegs acc (ins[i]?.getD [])) []

private def lowRegs (xs : RegSet) := xs.all fun r => r < 1024

/-- Live-through rows are often sparse even in very wide functions. A
    new dense mask per successor and round would repeatedly allocate up
    to 8 KiB per insertion. Store an explicit index so arity expansion
    cannot move the construction inside a filter or an all predicate. -/
private inductive Membership where
  | short (xs : RegSet)
  | dense (mask : Nat)
  | sparse (set : Std.HashSet VReg)

private def Membership.has (s : Membership) (r : VReg) : Bool :=
  match s with
  | .short xs => xs.contains r
  | .dense m => WfFast.has m r
  | .sparse t => t.contains r

private def membership (xs : RegSet) : Membership :=
  if (xs.drop 16).isEmpty then .short xs
  else if lowRegs xs then .dense (WfFast.bits xs)
  else .sparse (Std.HashSet.ofList xs)

private theorem membership_eq (xs : RegSet) : (membership xs).has = xs.contains := by
  funext r
  unfold membership
  split
  · rfl
  · split
    · simp [Membership.has,WfFast.has_bits]
    · exact Std.HashSet.contains_ofList

private def extend (acc : RegSet) (seen : Std.HashSet VReg) : RegSet → RegSet
  | [] => acc
  | r :: rs => if seen.contains r then extend acc seen rs
               else extend (r :: acc) (seen.insert r) rs

private theorem extend_eq (xs ys : RegSet) (s : Std.HashSet VReg)
    (eq : ∀ r, s.contains r = xs.contains r) : extend xs s ys = joinRegs xs ys := by
  induction ys generalizing xs s with
  | nil => rfl
  | cons r rs ih =>
    rw [extend,eq,joinRegs,List.foldl_cons]
    split
    · exact ih _ _ eq
    · apply ih
      intro k
      rw [Std.HashSet.contains_insert,List.contains_cons,eq,BEq.comm]

private def merge (xs ys : RegSet) :=
  if (xs.drop 16).isEmpty && (ys.drop 16).isEmpty then joinRegs xs ys
  else if lowRegs xs && lowRegs ys then ((indexRegs xs).join ys).regs
  else extend xs (Std.HashSet.ofList xs) ys

private theorem merge_eq : merge = joinRegs := by
  funext xs ys
  unfold merge
  split
  · rfl
  · split
    · simp [Indexed.join_eq,indexRegs]
    · exact extend_eq _ _ _ (fun _ => Std.HashSet.contains_ofList)

-- Each round propagates along one more CFG edge. A shortest path has fewer
-- edges than blocks. Fail closed if the sets have not stabilized by then.
def solveList (blocks : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0, _ => none
  | fuel + 1, ins =>
    let indexed := ins.toArray
    let next := blocks.map fun b =>
      let out := b.succs.foldl (fun acc i => joinRegs acc (indexed[i]?.getD [])) []
      joinRegs b.uses (out.filter fun r => !b.defs.contains r)
    if (next.zip ins).all (fun (n, old) => n.length == old.length && n.all old.contains)
    then some ins else solveList blocks fuel next

/-- A cached transfer depends on the ordered list of successor inputs.
Reuse only if every input is unchanged. Sharing a list is an equality
shortcut, with structural comparison on distinct objects. -/
private def gatherInputs (a : Array RegSet) (b : Flow) :=
  b.succs.map fun i => a[i]?.getD []

private def transferFrom (b : Flow) (xs : List RegSet) :=
  let out := xs.foldl merge []
  let defined := membership b.defs
  merge b.uses (out.filter fun r => !defined.has r)

private def sameRows (x y : RegSet) : Bool :=
  x.length == y.length && x.all (membership y).has

private structure CachedRow where
  flow : Flow
  deps : List RegSet
  regs : RegSet
  ok : regs = transferFrom flow deps

private def initial (a : Array RegSet) (b : Flow) : CachedRow :=
  let xs := gatherInputs a b
  ⟨b,xs,transferFrom b xs,rfl⟩

private def sameInputs : List RegSet → List RegSet → Bool
  | [], [] => true
  | x::xs,y::ys =>
    withPtrEq x y (fun _ => x == y) (by rintro rfl; simp) && sameInputs xs ys
  | _,_ => false

private theorem sameInputs_eq (xs ys : List RegSet) : sameInputs xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [sameInputs]
  | cons x xs ih => cases ys <;> simp [sameInputs,withPtrEq,ih]

private def refresh (a : Array RegSet) (r : CachedRow) : CachedRow × Bool :=
  let xs := gatherInputs a r.flow
  if sameInputs xs r.deps then (r,true)
  else
    let out := transferFrom r.flow xs
    (⟨r.flow, xs, out, rfl⟩, sameRows out r.regs)

private def step (a : Array RegSet) (rows : List CachedRow) :=
  rows.map (refresh a)

private def repeatRows : Nat → List CachedRow → Option (List RegSet)
  | 0,_ => none
  | n+1,rows =>
    let ins := rows.map CachedRow.regs
    let updated := step ins.toArray rows
    if updated.all Prod.snd then some ins else repeatRows n (updated.map Prod.fst)

private theorem agreeSelf (xs : RegSet) : sameRows xs xs = true := by
  simp [sameRows, membership_eq, List.all_eq_true]

private theorem step_exact (a : Array RegSet) (rows : List CachedRow) :
    let next := (rows.map CachedRow.flow).map (fun b => transferFrom b (gatherInputs a b))
    (step a rows).map Prod.fst = (rows.map CachedRow.flow).map (initial a) ∧
    (step a rows).all Prod.snd = (next.zip (rows.map CachedRow.regs)).all (fun (n,o) => sameRows n o) := by
  induction rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    simp only [step,List.map_cons,List.zip_cons_cons,List.all_cons] at *
    rw [ih.1,ih.2]
    rcases r with ⟨b,xs,out,ok⟩
    subst out
    simp only [refresh,initial]
    split
    · next h => simp [sameInputs_eq _ _ |>.mp h,agreeSelf]
    · exact ⟨rfl,rfl⟩

private theorem repeat_exact (fuel : Nat) (rows : List CachedRow) :
    repeatRows fuel rows = solveList (rows.map CachedRow.flow) fuel (rows.map CachedRow.regs) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ n ih =>
    rw [repeatRows,solveList]
    dsimp only
    rw [(step_exact ..).2]
    simp only [gatherInputs,transferFrom,List.foldl_map,sameRows,merge_eq,membership_eq]
    split
    · rfl
    · rw [ih,(step_exact ..).1]
      simp only [List.map_map,Function.comp_def,initial,transferFrom,gatherInputs,List.foldl_map,merge_eq,membership_eq]

private def solveCached (blocks : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0,_ => none
  | n+1,ins =>
    let rows := blocks.map (initial ins.toArray)
    let next := rows.map CachedRow.regs
    if (next.zip ins).all (fun (r,old) => sameRows r old)
    then some ins else repeatRows n rows

private theorem solveCached_eq (blocks : List Flow) (n : Nat) (ins : List RegSet) :
    solveCached blocks n ins = solveList blocks n ins := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [solveCached,solveList]
    dsimp only
    rw [repeat_exact]
    simp only [List.map_map,Function.comp_def,initial,transferFrom,gatherInputs,List.foldl_map,sameRows,merge_eq,membership_eq]
    simp

/-- Keep small reductions simple. The large-graph solver reuses transfers
without changing the order of rows, convergence predicate, or fuel. -/
def solveLive (blocks : List Flow) (fuel : Nat) (ins : List RegSet) :=
  if blocks.length ≤ 128 && blocks.all (fun b => (b.defs.drop 32).isEmpty && (b.uses.drop 32).isEmpty)
    then solveList blocks fuel ins else solveCached blocks fuel ins

theorem solveLive_eq (blocks : List Flow) (fuel : Nat) (ins : List RegSet) :
    solveLive blocks fuel ins = solveList blocks fuel ins := by
  unfold solveLive
  split
  · rfl
  · exact solveCached_eq _ _ _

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
  let blocks := flows fn slices
  match fn.decodeAllSlots, inputs blocks with
  | some slots, some ins =>
    let bound (r : VReg) := decide (r.toNat < fn.numRegs.toNat)
    slots.all (fun sl => (slotUses fn sl).all bound && (slotDefs sl).all bound) &&
    !(slots.any (fun | .call .. => true | _ => false) &&
      !checkCallRows fn blocks ins
        (indexCallLive fn.numRegs.toNat (TreeScan.points fn (TreeScan.analyzeWithSlices fn slices)).calls))
  | _, _ => false

end Sinter.Ir.Liveness
