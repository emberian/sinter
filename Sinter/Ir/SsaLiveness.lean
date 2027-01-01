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
private structure Indexed (w : Nat) where
  regs : RegSet
  mask : WfFast.RegMask w
  exactMask : mask = WfFast.bits w regs

private def indexRegs (w : Nat) (xs : RegSet) : Indexed w := ⟨xs,WfFast.bits w xs,rfl⟩

variable {w : Nat}

private def Indexed.add (s : Indexed w) (r : VReg) : Indexed w :=
  if WfFast.has s.mask r then s else
    ⟨r :: s.regs, WfFast.insert s.mask r, by rw [s.exactMask,WfFast.bits]⟩

private def Indexed.join (s : Indexed w) (xs : RegSet) := xs.foldl Indexed.add s

private theorem Indexed.join_eq (s : Indexed w) (xs : RegSet) :
    s.join xs = indexRegs w (joinRegs s.regs xs) := by
  induction xs generalizing s with
  | nil => cases s with | mk rs m h => subst m; rfl
  | cons x xs ih =>
    rw [Indexed.join,List.foldl_cons,← Indexed.join,ih]
    simp only [Indexed.add,joinRegs,List.foldl_cons,s.exactMask,WfFast.has_bits]
    split <;> rfl

private def width (fn : SinterFunc) := (fn.numRegs.toNat + 63) / 64

private def scan (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :=
  let (uses,defs) := slots.foldl (init := (indexRegs (width fn) [],indexRegs (width fn) params)) fun (u,d) sl =>
    (u.join ((slotUses fn sl).filter fun r => !WfFast.has d.mask r), d.join (slotDefs sl))
  (uses.regs,defs.regs)

private def scanList (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :=
  slots.foldl (init := (([] : RegSet), params)) fun (u,d) sl =>
    (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl))

private theorem scan_eq (fn : SinterFunc) (params : RegSet) (slots : List SinterSlot) :
    scan fn params slots = scanList fn params slots := by
  suffices h : ∀ us ds : RegSet,
      slots.foldl (init := (indexRegs (width fn) us,indexRegs (width fn) ds)) (fun (u,d) sl =>
        (u.join ((slotUses fn sl).filter fun r => !WfFast.has d.mask r), d.join (slotDefs sl))) =
      (let p := slots.foldl (init := (us,ds)) (fun (u,d) sl =>
        (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl)))
       (indexRegs (width fn) p.1,indexRegs (width fn) p.2)) by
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
  | dense (mask : WfFast.RegMask 16)
  | sparse (set : Std.HashSet VReg)

private def Membership.has (s : Membership) (r : VReg) : Bool :=
  match s with
  | .short xs => xs.contains r
  | .dense m => WfFast.has m r
  | .sparse t => t.contains r

private def membership (xs : RegSet) : Membership :=
  if (xs.drop 16).isEmpty then .short xs
  else if lowRegs xs then .dense (WfFast.bits 16 xs)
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
  else if lowRegs xs && lowRegs ys then ((indexRegs 16 xs).join ys).regs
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

/-- The union of successor rows is duplicate-free. Removing definitions
and local reads therefore needs only two fixed membership tests. No
growing index is needed for the second union. -/
private def transfer (a : Array RegSet) (b : Flow) :=
  let out := (b.succs.map (fun i => a[i]?.getD [])).foldl merge []
  let defined := membership b.defs
  let used := membership b.uses
  out.foldl (fun rs r => if defined.has r || used.has r then rs else r :: rs) b.uses

private theorem join_nodup (xs : RegSet) (h : xs.Nodup) (ys : RegSet) : (joinRegs xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    apply ih
    dsimp only
    split
    · exact h
    next hy => exact List.nodup_cons.mpr ⟨by simpa using hy,h⟩

private theorem transfer_eq (a : Array RegSet) :
    transfer a = fun b =>
      let out := b.succs.foldl (fun acc i => joinRegs acc (a[i]?.getD [])) []
      joinRegs b.uses (out.filter fun r => !b.defs.contains r) := by
  funext b
  have distinct (rows : List RegSet) (acc : RegSet) (h : acc.Nodup) :
      (rows.foldl joinRegs acc).Nodup := by
    induction rows generalizing acc with
    | nil => exact h
    | cons r rows ih => exact ih _ (join_nodup _ h r)
  have fuse (out rs : RegSet) (h : out.Nodup)
      (eq : ∀ r ∈ out, rs.contains r = b.uses.contains r) :
      out.foldl (fun xs r => if b.defs.contains r || b.uses.contains r then xs else r :: xs) rs =
        joinRegs rs (out.filter fun r => !b.defs.contains r) := by
    induction out generalizing rs with
    | nil => rfl
    | cons x xs ih =>
      have tail := fun r hr => eq r (List.mem_cons_of_mem _ hr)
      obtain ⟨fresh,h⟩ := List.nodup_cons.mp h
      have more (r : VReg) (hr : r ∈ xs) : (x :: rs).contains r = b.uses.contains r := by
        have ne : x ≠ r := by rintro rfl; contradiction
        simpa [ne,Ne.symm ne] using tail r hr
      cases hd : b.defs.contains x <;> cases hu : b.uses.contains x <;>
        simp only [List.foldl_cons,List.filter_cons,hd,hu,Bool.false_or,Bool.true_or,
          Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true,joinRegs,
          eq x (List.mem_cons_self ..)] <;>
        first | exact ih _ h tail | exact ih _ h more
  simp only [transfer,membership_eq,merge_eq]
  rw [fuse _ _ (distinct _ _ .nil) (fun _ _ => rfl),List.foldl_map]

private def sameRows (x y : RegSet) : Bool :=
  x.length == y.length && x.all (membership y).has

private theorem agreeSelf (xs : RegSet) : sameRows xs xs = true := by
  simp [sameRows, membership_eq, List.all_eq_true]

/- Synchronous sparse propagation. Every round reads one immutable snapshot,
then installs exactly its changed rows together. A row that merely changed
order must still wake its predecessors if the round continues. -/
private abbrev Parents := Array (List Nat)
private abbrev Changes := List (Nat × RegSet)

private def parents (bs : Array Flow) : Parents :=
  let edges := bs.toList.zipIdx.flatMap fun (b,i) => b.succs.map (·,i)
  edges.foldl (fun p e => p.modify e.1 (e.2 :: ·)) (Array.replicate bs.size [])

private def wake (p : Parents) (ds : Changes) : List Nat :=
  (Std.HashSet.ofList (ds.flatMap fun d => p[d.1]?.getD [])).toList

@[specialize] private def collectChanges {α : Type} (step : Array RegSet → α → RegSet)
    (bs : Array α) (a : Array RegSet) (todo : List Nat) : Changes :=
  todo.filterMap fun i => do
    let b ← bs[i]?
    let old := a[i]?.getD []
    let new := step a b
    if withPtrEq new old (fun _ => new == old) (by intro h; simp [h]) then none
    else some (i,new)

private abbrev changes := collectChanges transfer

private def install (a : Array RegSet) (ds : Changes) :=
  ds.foldl (fun t d => t.setIfInBounds d.1 d.2) a

@[specialize] private def iterate {α : Type} (step : Array RegSet → α → RegSet) (bs : Array α) (p : Parents) :
    Nat → Array RegSet → List Nat → Option (List RegSet)
  | 0,_,_ => none
  | n+1,a,todo =>
    let ds := collectChanges step bs a todo
    if ds.all (fun d => sameRows d.2 (a[d.1]?.getD [])) then some a.toList
    else iterate step bs p n (install a ds) (wake p ds)

@[specialize] private def sparseWith {α : Type} (step : Array RegSet → α → RegSet)
    (plan : Array Flow → Array α) (blocks : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0,_ => none
  | n+1,ins =>
    let next := blocks.map (transfer ins.toArray)
    if (next.zip ins).all (fun (r,old) => sameRows r old)
    then some ins
    else iterate step (plan blocks.toArray) (parents blocks.toArray) n next.toArray (List.range blocks.length)

private abbrev solveSparse := sparseWith transfer id

private theorem parents_mem (bs : Array Flow) {i j : Nat} {b : Flow}
    (hi : bs[i]? = some b) (hj : j ∈ b.succs) (lt : j < bs.size) :
    i ∈ (parents bs)[j]?.getD [] := by
  have aux (edges : List (Nat × Nat)) (p : Parents) (h : j < p.size)
      (hm : i ∈ p[j]?.getD [] ∨ (j,i) ∈ edges) :
      i ∈ (edges.foldl (fun a e => a.modify e.1 (e.2 :: ·)) p)[j]?.getD [] := by
    induction edges generalizing p with
    | nil => simpa using hm
    | cons e es ih =>
      rw [List.foldl_cons]
      apply ih _ (by simpa)
      by_cases he : e.1 = j
      · rcases e with ⟨k,r⟩
        change k = j at he
        subst k
        simp [Array.getElem?_modify,Array.getElem?_eq_getElem h] at hm ⊢
        grind
      · simp [Array.getElem?_modify,he]
        grind
  apply aux _ _ (by simpa)
  right
  exact List.mem_flatMap.mpr ⟨(b,i),List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa),
    List.mem_map.mpr ⟨j,hj,rfl⟩⟩

-- Missing entries are already exact fixed points of the current snapshot.
private def Covers (bs : Array Flow) (a : Array RegSet) (todo : List Nat) :=
  ∀ i b, bs[i]? = some b → transfer a b ≠ a[i]?.getD [] → i ∈ todo

private theorem changes_mem {bs : Array Flow} {a : Array RegSet} {todo : List Nat}
    (cov : Covers bs a todo) (i : Nat) (x : RegSet) :
    (i,x) ∈ changes bs a todo ↔
    ∃ b, bs[i]? = some b ∧ transfer a b = x ∧ x ≠ a[i]?.getD [] := by
  rw [changes,collectChanges,List.mem_filterMap]
  constructor
  · rintro ⟨j,_,h⟩
    cases e : bs[j]? with
    | none => simp [e] at h
    | some b =>
      simp [e,withPtrEq] at h
      grind
  · rintro ⟨b,hi,rfl,ne⟩
    exact ⟨i,cov i b hi ne,by simp [hi,withPtrEq,ne]⟩

private theorem install_eq {bs : Array Flow} {a : Array RegSet} {todo : List Nat}
    (size : a.size = bs.size) (cov : Covers bs a todo) :
    install a (changes bs a todo) = bs.map (transfer a) := by
  have sz (ds : Changes) (u : Array RegSet) : (install u ds).size = u.size := by
    induction ds generalizing u with
    | nil => rfl
    | cons d ds ih => rw [show install u (d::ds) = install (u.setIfInBounds d.1 d.2) ds from rfl,ih]; simp
  apply Array.ext (by simp [sz,size])
  intro i hi _
  rw [sz,size] at hi
  let t := transfer a bs[i]
  have get : bs[i]? = some bs[i] := Array.getElem?_eq_getElem hi
  have aux (ds : Changes) (u : Array RegSet) (lt : i < u.size)
      (sound : ∀ x, (i,x) ∈ ds → x = t) (covered : u[i]? = some t ∨ (i,t) ∈ ds) :
      (install u ds)[i]? = some t := by
    induction ds generalizing u with
    | nil => simpa [install] using covered
    | cons d ds ih =>
      rw [show install u (d::ds) = install (u.setIfInBounds d.1 d.2) ds from rfl]
      apply ih _ (by simpa) (fun x hx => sound x (List.mem_cons_of_mem _ hx))
      rw [Array.getElem?_setIfInBounds]
      rcases d with ⟨j,y⟩
      by_cases eq : j = i
      · subst j
        have e := sound y (List.mem_cons_self ..)
        simp [e,lt]
      · simp [eq,Ne.symm eq] at covered ⊢
        exact covered
  have lt : i < a.size := by omega
  have h := aux (changes bs a todo) a lt (by simp [changes_mem cov,get,t]) (by
    by_cases eq : t = a[i]
    · left; rw [Array.getElem?_eq_getElem lt,eq]
    · right; rw [changes_mem cov]; exact ⟨_,get,rfl,by simpa [Array.getElem?_eq_getElem lt]⟩)
  simpa [t,Array.getElem?_eq_getElem (show i < (install a (changes bs a todo)).size by rwa [sz])] using h

private theorem wake_covers {bs : Array Flow} {a : Array RegSet} {todo : List Nat}
    (size : a.size = bs.size) (cov : Covers bs a todo) :
    Covers bs (bs.map (transfer a)) (wake (parents bs) (changes bs a todo)) := by
  intro i b hi ne
  apply Classical.byContradiction
  intro miss
  apply ne
  have same (j : Nat) (mem : j ∈ b.succs) :
      (bs.map (transfer a))[j]?.getD [] = a[j]?.getD [] := by
    rw [Array.getElem?_map]
    cases h : bs[j]? with
    | none =>
      have lt := Array.getElem?_eq_none_iff.mp h
      simp [Array.getElem?_eq_none (show a.size ≤ j by omega)]
    | some c =>
      simp only [Option.map_some,Option.getD_some]
      apply Classical.byContradiction
      intro ne
      have lt := (Array.getElem?_eq_some_iff.mp h).choose
      exact miss (by
        simp only [wake,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem]
        exact List.mem_flatMap.mpr ⟨(j,transfer a c),(changes_mem cov ..).mpr ⟨_,h,rfl,ne⟩,
          parents_mem bs hi mem lt⟩)
  rw [Array.getElem?_map,hi]
  simp only [Option.map_some,Option.getD_some,transfer]
  rw [List.map_congr_left (f := fun i => (bs.map (transfer a))[i]?.getD [])
    (g := fun i => a[i]?.getD []) same]

-- A changed order alone does not keep the global iteration alive.
private theorem stable_iff {bs : Array Flow} {a : Array RegSet} {todo : List Nat}
    (size : a.size = bs.size) (cov : Covers bs a todo) :
    (changes bs a todo).all (fun d => sameRows d.2 (a[d.1]?.getD [])) = true ↔
      (((bs.toList.map (transfer a)).zip a.toList).all fun (r,o) => sameRows r o) = true := by
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro p z hz
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp hz
    simp [size] at lt
    simp only [List.getElem_zip,List.getElem_map,Array.getElem_toList]
    have ha := Array.getElem?_eq_getElem (xs := a) (show i < a.size by omega)
    by_cases h : transfer a bs[i] = a[i]
    · simp [h,agreeSelf]
    · simpa [ha] using p (i,transfer a bs[i]) ((changes_mem cov ..).mpr
        ⟨_,Array.getElem?_eq_getElem lt,rfl,by simpa [ha]⟩)
  · rintro p ⟨i,x⟩ hm
    obtain ⟨b,h,rfl,_⟩ := (changes_mem cov ..).mp hm
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    have l : i < ((bs.toList.map (transfer a)).zip a.toList).length := by simp [size,lt]
    simpa [Array.getElem?_eq_getElem (show i < a.size by omega)] using p _ (List.getElem_mem l)

private theorem iterate_eq (bs : Array Flow) (n : Nat) (a : Array RegSet) (todo : List Nat)
    (size : a.size = bs.size) (cov : Covers bs a todo) :
    iterate transfer bs (parents bs) n a todo = solveList bs.toList n a.toList := by
  induction n generalizing a todo with
  | zero => rfl
  | succ n ih =>
    rw [iterate,solveList]
    dsimp only
    rw [Bool.eq_iff_iff.mpr (stable_iff size cov),install_eq size cov,
      ih _ _ (by simp) (wake_covers size cov)]
    simp only [transfer_eq,Array.toList_map,Array.toArray_toList,sameRows,membership_eq]

private theorem solveSparse_eq (bs : List Flow) (n : Nat) (ins : List RegSet) :
    solveSparse bs n ins = solveList bs n ins := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [solveSparse,sparseWith,solveList]
    dsimp only [id_eq]
    rw [iterate_eq _ _ _ _ (by simp) (by
      intro i b h _
      simpa using (Array.getElem?_eq_some_iff.mp h).choose)]
    simp only [transfer_eq,sameRows,membership_eq]

-- One successor makes the first union a reversal when the live row is
-- distinct. The second union reverses it back, excluding the current
-- block's definitions and uses. Fuse both operations without constructing
-- either intermediate list. For two successors, append only the fresh
-- registers from the second row, in their original order, before the
-- local uses. A larger fan-out takes the ordinary merge path.
private def retain (defs uses tail : RegSet) : RegSet → RegSet
  | [] => tail
  | x :: xs =>
    if defs.contains x || uses.contains x then retain defs uses tail xs
    else x :: retain defs uses tail xs

private theorem retain_eq (defs uses tail xs : RegSet) :
    retain defs uses tail xs = xs.reverse.foldl
      (fun rs r => if defs.contains r || uses.contains r then rs else r :: rs) tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [retain,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

private theorem join_distinct (xs ys : RegSet) (nd : ys.Nodup) :
    joinRegs xs ys = (ys.filter fun r => !xs.contains r).reverse ++ xs := by
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    rw [joinRegs,List.foldl_cons,List.filter_cons]
    have rest := (List.nodup_cons.mp nd).2
    by_cases h : y ∈ xs
    · simpa [h,joinRegs] using ih xs rest
    have skip : (ys.filter fun r => !(y::xs).contains r) =
        (ys.filter fun r => !xs.contains r) := by
      apply List.filter_congr
      intro r hr
      have ne : r ≠ y := by rintro rfl; exact (List.nodup_cons.mp nd).1 hr
      simp [ne]
    have e := ih (y::xs) rest
    rw [skip] at e
    simpa [h,joinRegs,List.reverse_cons] using e

private theorem join_empty (xs : RegSet) (nd : xs.Nodup) : joinRegs [] xs = xs.reverse := by
  have all : (xs.filter fun r => !([].contains r)) = xs :=
    List.filter_eq_self.mpr (by simp)
  rw [join_distinct _ _ nd,all,List.append_nil]

private def narrow (a : Array RegSet) (b : Flow) : RegSet :=
  match b.succs with
  | [] => b.uses
  | [j] => retain b.defs b.uses b.uses (a[j]?.getD [])
  | [i,j] =>
    let x := a[i]?.getD []
    let y := a[j]?.getD []
    let extra := y.filter fun r => !x.contains r
    retain b.defs b.uses (retain b.defs b.uses b.uses extra) x
  | _ =>
    let out := b.succs.foldl (fun acc i => joinRegs acc (a[i]?.getD [])) []
    out.foldl (fun rs r => if b.defs.contains r || b.uses.contains r then rs else r :: rs) b.uses

private theorem narrow_eq (a : Array RegSet) (ok : ∀ xs ∈ a, xs.Nodup) :
    narrow a = transfer a := by
  funext b
  simp only [narrow,transfer,merge_eq,membership_eq,List.foldl_map]
  have nd (j : Nat) : (a[j]?.getD []).Nodup := by
    cases hj : a[j]? with
    | none => exact .nil
    | some xs =>
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hj
      exact ok _ (Array.getElem_mem lt)
  split
  next h => rw [h]; rfl
  next j h =>
    simp only [h,List.foldl_cons,List.foldl_nil,join_empty _ (nd j),retain_eq]
  next i j h =>
    simp only [h,List.foldl_cons,List.foldl_nil,join_empty _ (nd i),retain_eq]
    rw [join_distinct _ _ (nd j),List.foldl_append]
    simp only [List.contains_reverse]
  · rfl

private theorem nodupTransfer (a : Array RegSet) (b : Flow) (ok : b.uses.Nodup) :
    (transfer a b).Nodup := by
  simp only [transfer_eq]
  exact join_nodup _ ok _

-- Keep the two static exclusion sets together. They are attached to a
-- block once, independently of how often its successors wake it up.
private structure Prepared where
  block : Flow
  blocked : Membership

private def prepare (b : Flow) : Prepared :=
  let xs := b.defs ++ b.uses
  let blocked := if lowRegs xs then Membership.dense (WfFast.bits 16 xs)
    else Membership.sparse (Std.HashSet.ofList xs)
  ⟨b,blocked⟩

private theorem blocked_eq (b : Flow) (x : VReg) :
    (prepare b).blocked.has x = (b.defs.contains x || b.uses.contains x) := by
  simp only [prepare]
  split
  · simp [Membership.has,WfFast.has_bits]
  · simp [Membership.has]

private def keep (denied : Membership) (xs tail : RegSet) :=
  xs.foldr (fun r acc => if denied.has r then acc else r :: acc) tail

private theorem keep_eq (b : Flow) (xs tail : RegSet) :
    keep (prepare b).blocked xs tail = retain b.defs b.uses tail xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [keep, List.foldr_cons, blocked_eq, retain] at *
    rw [ih]

-- Successor rows are duplicate-free after the initial transfer.
-- Stable union puts the first row before fresh entries in the second.
-- Preserve exactly that order and the original order of local uses.
private def applyPlan (a : Array RegSet) (p : Prepared) : RegSet :=
  match p.block.succs with
  | [] => p.block.uses
  | [i] => keep p.blocked (a[i]?.getD []) p.block.uses
  | [i,j] =>
    let x := a[i]?.getD []
    let y := a[j]?.getD []
    let seen := membership x
    let extra := y.foldr (fun r acc =>
      if seen.has r || p.blocked.has r then acc else r :: acc) p.block.uses
    keep p.blocked x extra
  | _ => transfer a p.block

private theorem second_eq (b : Flow) (x y : RegSet) :
    y.foldr (fun r acc =>
      if (membership x).has r || (prepare b).blocked.has r then acc else r :: acc) b.uses =
    retain b.defs b.uses b.uses (y.filter fun r => !x.contains r) := by
  induction y with
  | nil => rfl
  | cons r ys ih =>
    rw [List.foldr_cons,ih,membership_eq,blocked_eq,List.filter_cons]
    cases x.contains r <;> simp [retain]

private theorem applyPlan_eq (a : Array RegSet) (ok : ∀ xs ∈ a, xs.Nodup) (b : Flow) :
    applyPlan a (prepare b) = transfer a b := by
  have block : (prepare b).block = b := rfl
  unfold applyPlan
  split
  next h =>
    change b.succs = _ at h
    rw [← narrow_eq a ok]
    simp only [narrow,h,block]
  next h =>
    change b.succs = _ at h
    rw [← narrow_eq a ok,keep_eq]
    simp only [narrow,h,block]
  next h =>
    change b.succs = _ at h
    rw [← narrow_eq a ok,keep_eq]
    simp only [narrow,h,block,second_eq]
  · rfl

private theorem preparedChanges_eq (bs : Array Flow) (a : Array RegSet) (todo : List Nat)
    (rows : ∀ xs ∈ a, xs.Nodup) :
    collectChanges applyPlan (bs.map prepare) a todo = changes bs a todo := by
  unfold changes collectChanges
  congr 1
  funext i
  rw [Array.getElem?_map]
  cases bs[i]? <;> simp [applyPlan_eq a rows]

-- Installation is extensionally equal to updating every block, so
-- every new successor row is distinct. Incoming seeds need not be.
private theorem runPrepared_eq (bs : Array Flow) (uses : ∀ b ∈ bs, b.uses.Nodup)
    (n : Nat) (a : Array RegSet) (todo : List Nat)
    (size : a.size = bs.size) (cov : Covers bs a todo) (rows : ∀ xs ∈ a, xs.Nodup) :
    iterate applyPlan (bs.map prepare) (parents bs) n a todo = iterate transfer bs (parents bs) n a todo := by
  induction n generalizing a todo with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,preparedChanges_eq bs a todo rows]
    dsimp only
    rw [install_eq size cov]
    have next : ∀ xs ∈ bs.map (transfer a), xs.Nodup := by
      intro xs hx
      obtain ⟨b,h,rfl⟩ := Array.mem_map.mp hx
      exact nodupTransfer _ _ (uses b h)
    rw [ih _ _ (by simp) (wake_covers size cov) next]

private abbrev solvePrepared := sparseWith applyPlan (Array.map prepare)

private theorem solvePrepared_eq (bs : List Flow) (uses : ∀ b ∈ bs, b.uses.Nodup)
    (fuel : Nat) (ins : List RegSet) :
    solvePrepared bs fuel ins = solveSparse bs fuel ins := by
  cases fuel with
  | zero => rfl
  | succ n =>
    rw [solvePrepared,solveSparse,sparseWith,sparseWith]
    dsimp only [id_eq]
    rw [runPrepared_eq _ (by simpa using uses) _ _ _ (by simp) (by
      intro i b h _
      simpa using (Array.getElem?_eq_some_iff.mp h).choose) (by
      simp only [List.mem_toArray]
      intro xs hx
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp hx
      exact nodupTransfer _ _ (uses b h))]

private def solveNarrow (bs : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0,_ => none
  | k+1,a =>
    let next := bs.map (narrow a.toArray)
    if (next.zip a).all (fun (n, old) => n.length == old.length && n.all old.contains)
    then some a else solveNarrow bs k next

private theorem narrow_ok (bs : List Flow) (fuel : Nat) (a : List RegSet)
    (rows : ∀ xs ∈ a, xs.Nodup) (uses : ∀ b ∈ bs, b.uses.Nodup) :
    solveNarrow bs fuel a = solveList bs fuel a := by
  induction fuel generalizing a with
  | zero => rfl
  | succ k ih =>
    have ok : ∀ xs ∈ a.toArray, xs.Nodup := by simpa using rows
    have ihStep := ih (bs.map (transfer a.toArray)) (by
      intro xs mem
      obtain ⟨b,inB,rfl⟩ := List.mem_map.mp mem
      exact nodupTransfer _ _ (uses b inB))
    rw [solveNarrow,solveList]
    simp only [narrow_eq _ ok,ihStep]
    simp only [transfer_eq]

-- Only the seeds and local uses need checking. Every subsequent
-- output row is a union into local uses, so it is distinct by induction.
-- Bound the seed check even for malformed external inputs.
private def simple (bs : List Flow) (a : List RegSet) :=
  bs.all (fun b => decide b.uses.Nodup) &&
    a.all (fun xs => (xs.drop 32).isEmpty && decide xs.Nodup)

/-- Keep small reductions simple. The large-graph solver propagates changes
without changing the order of rows, convergence predicate, or fuel. -/
def solveLive (blocks : List Flow) (fuel : Nat) (ins : List RegSet) :=
  if blocks.length ≤ 128 && blocks.all (fun b => (b.defs.drop 32).isEmpty && (b.uses.drop 32).isEmpty)
    then if simple blocks ins then solveNarrow blocks fuel ins else solveList blocks fuel ins
    else if blocks.all (fun b => decide b.uses.Nodup) then solvePrepared blocks fuel ins
    else solveSparse blocks fuel ins

theorem solveLive_eq (blocks : List Flow) (fuel : Nat) (ins : List RegSet) :
    solveLive blocks fuel ins = solveList blocks fuel ins := by
  unfold solveLive
  split
  · split
    next h =>
      simp [simple,List.all_eq_true] at h
      exact narrow_ok _ _ _ (fun xs hx => (h.2 xs hx).2) h.1
    · rfl
  · split
    next h =>
      simp [List.all_eq_true] at h
      exact (solvePrepared_eq _ h _ _).trans (solveSparse_eq ..)
    · exact solveSparse_eq ..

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

private def isCall : SinterSlot → Bool
  | .call .. => true
  | _ => false

-- A block without a call cannot change the check result. Its transfer
-- still participates in the independent live-in solution for all blocks.
private def callsOnly (fn : SinterFunc) (blocks : List Flow) (ins : List RegSet)
    (rows : TreeScan.RegRows) : Bool :=
  blocks.all fun b => !b.slots.any isCall || checkCallRows fn [b] ins rows

private theorem callsOnly_eq (fn : SinterFunc) (blocks : List Flow) (ins : List RegSet)
    (rows : TreeScan.RegRows) : callsOnly fn blocks ins rows = checkCallRows fn blocks ins rows := by
  have skip (xs : List SinterSlot) (state : RegSet × Bool)
      (step : RegSet × Bool → SinterSlot → RegSet × Bool)
      (no : ∀ x ∈ xs, isCall x = false)
      (ok : ∀ s x, isCall x = false → (step s x).2 = s.2) :
      (xs.foldl step state).2 = state.2 := by
    induction xs generalizing state with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih _ (fun y hy => no y (List.mem_cons_of_mem _ hy))]
      exact ok _ _ (no x (List.mem_cons_self ..))
  unfold callsOnly checkCallRows
  congr 1
  funext b
  simp only [List.all_cons,List.all_nil,Bool.and_true]
  cases hc : b.slots.any isCall with
  | true => rfl
  | false =>
    have no : ∀ x ∈ b.slots.reverse, isCall x = false := by simpa using hc
    rw [skip _ _ _ no]
    · rfl
    intro s x off
    cases x <;> simp [isCall] at off ⊢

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

/-- The independent solver's result, including failure. Its input blocks
    are also the allocator's phase boundaries. -/
structure Solution where
  blocks : List Flow
  ins : Option (List RegSet)

def solveSlices (fn : SinterFunc) (slices : Array (List SinterSlot)) : Solution :=
  let bs := flows fn slices
  ⟨bs, inputs bs⟩

def checkSolution (fn : SinterFunc) (solution : Solution)
    (decoded : Option (List SinterSlot)) (hasCalls : Bool)
    (calls : Unit → List (VReg × Array VReg)) : Bool :=
  match decoded, solution.ins with
  | some slots, some ins =>
    let bound (r : VReg) := decide (r.toNat < fn.numRegs.toNat)
    slots.all (fun sl => (slotUses fn sl).all bound && (slotDefs sl).all bound) &&
    !(hasCalls && !callsOnly fn solution.blocks ins (indexCallLive fn.numRegs.toNat (calls ())))
  | _, _ => false

/-- Replay may supply the same decoded slots and candidate call rows
    it will later use for allocation. Preserve the complete reference
    scan, including bounds for slots outside block windows. -/
def validateReplay (fn : SinterFunc) (slices : Array (List SinterSlot)) :=
  checkSolution fn (solveSlices fn slices)

theorem validateReplay_eq (fn : SinterFunc) (slices : Array (List SinterSlot)) :
    validateReplay fn slices fn.decodeAllSlots
      ((fn.decodeAllSlots.getD []).any fun | .call .. => true | _ => false)
      (fun _ => (TreeScan.points fn (TreeScan.analyzeWithSlices fn slices)).calls) =
      valid fn slices := by
  simp only [validateReplay,solveSlices,checkSolution,valid,callsOnly_eq]
  cases fn.decodeAllSlots <;> cases inputs (flows fn slices) <;> rfl

end Sinter.Ir.Liveness
