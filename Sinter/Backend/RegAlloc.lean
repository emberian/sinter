/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet.Lemmas
import Sinter.Opt.SsaMin
import Sinter.Backend.CodeBuf
import Sinter.Ir.WfFast
import Sinter.Ir.Sem
import Sinter.Core.IsleFusion
import Sinter.Core.Packed

/-! SSA tree-scan allocation with separate GPR, SIMD and spill banks.
Tokens and shape guards erase. Copy preferences never merge interfering
live ranges. See Hack, Grund and Goos (2006), sections 3 and 4. -/

set_option autoImplicit false

namespace Sinter.Backend

open Sinter.Ir

/-- Physical storage assigned to a virtual SSA register (`erased` for `ValTy.tok` & `ValTy.shapeGuard`). -/
inductive RegLoc where
  | physGpr  (idx : UInt8)
  | physSimd (idx : UInt8)
  | spill    (slot : UInt16)
  | spill128 (slot : UInt16)
  | erased
  deriving DecidableEq, Repr, Inhabited

namespace RegLoc

-- Compare the indices directly. Reducing a dependent equality proof on
-- two coalesced colors otherwise expands the entire coloring twice.
instance : BEq RegLoc where
  beq
    | .physGpr a, .physGpr b | .physSimd a, .physSimd b => a == b
    | .spill a, .spill b | .spill128 a, .spill128 b => a == b
    | .erased, .erased => true
    | _, _ => false

instance : LawfulBEq RegLoc where
  rfl := by intro l; cases l <;> simp [BEq.beq, instBEq]
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp [BEq.beq, instBEq] at * <;> assumption

@[inline] def isSimd : RegLoc → Bool
  | .physSimd _ | .spill128 _ => true
  | _                         => false

end RegLoc

/-- Complete register-allocation plan for one `SinterFunc`. -/
structure AllocPlan where
  numPhysUsed : UInt8
  numSimdUsed : UInt8 := 0
  numSpills   : UInt16
  numSpill128 : UInt16 := 0
  locs        : Array RegLoc
  liveAtObs   : List (UInt32 × UInt16 × UInt32 × List (VReg × RegLoc))
  deriving Repr, Inhabited

namespace AllocPlan

@[inline] def locOf (plan : AllocPlan) (r : VReg) : RegLoc :=
  if h : r.toNat < plan.locs.size then plan.locs[r.toNat] else .erased

end AllocPlan

/-- A parallel copy uses one reserved temporary per register bank. Spill-to-spill
    copies must use a different temporary while a cycle is being rotated. -/
inductive ParallelMove where
  | copy (src dst : VReg)
  | save (src : VReg)
  | restore (dst : VReg)
  deriving Repr, DecidableEq

/-- Schedule one bank of block arguments by physical location, including spills.
    Emit a copy only when its destination has no pending readers. If none is ready,
    distinct destinations imply that the remaining graph consists of cycles. Save
    one source, redirect its readers to the temporary, then drain that cycle before
    breaking another. Each copy needs at most one additional save. -/
def scheduleParallelMovesSpec (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg)
    (simd : Bool) : List ParallelMove :=
  let pairs := (actuals.zip formals).filterMap fun (a, f) =>
    let dst := dstPlan.locOf f
    if dst.isSimd == simd && dst != .erased && srcPlan.locOf a != dst then
      some (some a, f)
    else none
  let rec loop : Nat → List (Option VReg × VReg) → List ParallelMove
    | 0, _ | _, [] => []
    | fuel + 1, pending@((first, _) :: _) =>
      let ready := pending.find? fun (_, f) =>
        !pending.any fun (src, _) => src.any fun a => srcPlan.locOf a == dstPlan.locOf f
      match ready with
      | some (src, f) =>
        let move := match src with
          | some a => ParallelMove.copy a f
          | none => ParallelMove.restore f
        move :: loop fuel (pending.erase (src, f))
      | none =>
        let saved := first.getD noReg
        let rest := pending.map fun (src, f) =>
          if src.any (fun a => srcPlan.locOf a == srcPlan.locOf saved) then (none, f)
          else (src, f)
        .save saved :: loop fuel rest
  loop (2 * pairs.length) pairs

-- The list loop above is the reduction model used by CfgScheduler. The
-- compiler uses the indexed refinement below, including for malformed
-- worklists (duplicate destinations or unequal argument counts).
namespace MoveQueue
open Std
attribute [local instance] lexOrd

private def key : RegLoc → Nat
  | .physGpr i => 4 * i.toNat + 1
  | .physSimd i => 4 * i.toNat + 2
  | .spill i => 4 * i.toNat + 3
  | .spill128 i => 4 * i.toNat + 4
  | .erased => 0

private theorem key_eq {a b : RegLoc} : key a = key b ↔ a = b := by
  cases a <;> cases b <;> simp [key, UInt8.toNat_inj, UInt16.toNat_inj, Nat.mul_right_inj (by decide : 4 ≠ 0)] <;> try omega

private structure Copy where
  src : VReg
  dst : VReg
  input : Nat
  output : Nat

private abbrev Job := Copy × Nat
private abbrev Priority := Nat × Nat × Nat

-- All writes to one location have the same readiness. Only the earliest
-- one participates in the priority queue. Both trees therefore have at most
-- 131585 keys, independent of the length of the argument lists.
private structure Cell where
  readers : Nat := 0
  saved : Bool := false
  writes : List Job := []

private def Cell.ready (c : Cell) := c.saved || c.readers == 0
private def Cell.priority (c : Cell) (k : Nat) : Option Priority :=
  c.writes.head?.map fun j => (if c.ready then 0 else 1, j.2, k)

private structure Index where
  cells : TreeMap Nat Cell := ∅
  order : TreeSet Priority := ∅

private def Index.atKey (s : Index) (k : Nat) := s.cells[k]?.getD {}
private def Index.update (s : Index) (k : Nat) (f : Cell → Cell) : Index :=
  let old := s.atKey k
  let new := f old
  let order := match old.priority k with
    | none => s.order
    | some p => s.order.erase p
  let order := match new.priority k with
    | none => order
    | some p => order.insert p
  ⟨s.cells.insert k new, order⟩

private def add (j : Job) (s : Index) :=
  let s := s.update j.1.input fun c => { c with readers := c.readers + 1 }
  s.update j.1.output fun c => { c with writes := j :: c.writes }

private def Index.remove (s : Index) (j : Job) :=
  let s := s.update j.1.input fun c => { c with readers := c.readers - 1 }
  s.update j.1.output fun c => { c with writes := c.writes.tail }

-- A save redirects every remaining reader of the location at once. No
-- new readers enter this worklist, so the flag never needs to be reset.
private def Index.save (s : Index) (k : Nat) :=
  s.update k fun c => { c with saved := true }

private def Index.pick (s : Index) : Option Job := do
  let (_,_,k) ← s.order.atIdx? 0
  (s.atKey k).writes.head?

private def Index.view (s : Index) (j : Job) : Option VReg × VReg :=
  (if (s.atKey j.1.input).saved then none else some j.1.src, j.1.dst)

private def run (p : AllocPlan) : Nat → Index → List ParallelMove → List ParallelMove
  | 0, _, acc => acc.reverse
  | fuel+1, s, acc =>
    match s.pick with
    | none => acc.reverse
    | some j =>
      let (src,dst) := s.view j
      if (s.atKey j.1.output).ready then
        let move := match src with
          | some a => ParallelMove.copy a dst
          | none => ParallelMove.restore dst
        run p fuel (s.remove j) (move :: acc)
      else
        let k := if src.isSome then j.1.input else key (p.locOf noReg)
        run p fuel (s.save k) (.save (src.getD noReg) :: acc)

private def copies (p q : AllocPlan) (xs ys : List VReg) (bank : Bool) :=
  (xs.zip ys).filterMap fun (a,b) =>
    let dst := q.locOf b
    let src := p.locOf a
    if dst.isSimd == bank && dst != .erased && src != dst then
      some (⟨a,b,key src,key dst⟩ : Copy)
    else none

def schedule (p q : AllocPlan) (xs ys : List VReg) (bank : Bool) :=
  let jobs := (copies p q xs ys bank).zipIdx
  if jobs.isEmpty then [] else run p (2*jobs.length) (jobs.foldr add {}) []

-- Updating a location replaces just its own queue entry.
private def Index.Valid (s : Index) :=
  ∀ b i k, (b,i,k) ∈ s.order ↔ (s.atKey k).priority k = some (b,i,k)

private theorem at_update (s : Index) (k : Nat) (f : Cell → Cell) (r : Nat) :
    (s.update k f).atKey r = if k = r then f (s.atKey k) else s.atKey r := by
  simp only [Index.atKey, Index.update, TreeMap.getElem?_insert, Nat.compare_eq_eq]
  split <;> rfl

private theorem valid_update {s : Index} (h : s.Valid) (k : Nat) (f : Cell → Cell) :
    (s.update k f).Valid := by
  intro b i r
  rw [at_update]
  have last (c : Cell) {p : Priority} (hp : c.priority k = some p) : p.2.2 = k := by
    unfold Cell.priority at hp
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    rfl
  have old := h b i r
  unfold Index.update
  dsimp only
  split <;> split <;>
    simp only [TreeSet.mem_insert, TreeSet.mem_erase, ne_eq,
      LawfulEqCmp.compare_eq_iff_eq, old] <;> grind

private structure Tracks (s : Index) (l : List Job) : Prop where
  valid : s.Valid
  readers : ∀ k, (s.atKey k).readers = (l.filter fun j => j.1.input == k).length
  writes : ∀ k, (s.atKey k).writes = l.filter fun j => j.1.output == k

private theorem init (l : List Job) :
    Tracks (l.foldr add {}) l ∧ ∀ k, ((l.foldr add {}).atKey k).saved = false := by
  induction l with
  | nil =>
    exact ⟨by constructor <;> simp [Index.Valid, Index.atKey, Cell.priority], by simp [Index.atKey]⟩
  | cons j l ih =>
    obtain ⟨h, clear⟩ := ih
    rw [List.foldr_cons, add]
    refine ⟨⟨valid_update (valid_update h.valid _ _) _ _, ?_, ?_⟩, ?_⟩ <;>
      intro k <;> simp only [at_update, List.filter_cons, beq_iff_eq] <;>
      by_cases hi : j.1.input = k <;> by_cases ho : j.1.output = k <;>
      simp [hi,ho,h.readers,h.writes,clear]

private theorem Tracks.save {s : Index} {l : List Job} (h : Tracks s l) (k : Nat) :
    Tracks (s.save k) l := by
  refine ⟨valid_update h.valid _ _, ?_, ?_⟩ <;> intro r <;>
    rw [Index.save, at_update] <;> split <;> simp_all [h.readers, h.writes]

private theorem Tracks.remove {s : Index} {a b : List Job} {j : Job}
    (h : Tracks s (a ++ j :: b)) (first : ∀ x ∈ a, x.1.output ≠ j.1.output) :
    Tracks (s.remove j) (a ++ b) := by
  refine ⟨valid_update (valid_update h.valid _ _) _ _, ?_, ?_⟩
  · intro k
    simp only [Index.remove, at_update]
    by_cases hi : j.1.input = k <;> by_cases ho : j.1.output = k <;>
      simp [hi,ho,h.readers,List.filter_cons] <;> omega
  · intro k
    have pre : (a.filter fun x => x.1.output == j.1.output) = [] := by
      simpa using first
    simp only [Index.remove, at_update]
    by_cases ho : j.1.output = k
    · subst k
      by_cases hi : j.1.input = j.1.output <;> simp [hi,h.writes,List.filter_cons,pre]
    · by_cases hi : j.1.input = k <;> simp [hi,ho,h.writes,List.filter_cons]

private theorem view_remove (s : Index) (j x : Job) :
    (s.remove j).view x = s.view x := by
  simp only [Index.view, Index.remove, at_update]
  grind

private def Ordered (l : List Job) := l.Pairwise (fun x y => x.2 < y.2)
private def Index.ready (s : Index) (j : Job) := (s.atKey j.1.output).ready

-- Std's minimum uses a well-founded recursor that sticks on choice in
-- kernel evaluation. Rank zero performs the same logarithmic tree walk.
open Std.DTreeMap.Internal in
private theorem first_priority (s : TreeSet Priority) : s.atIdx? 0 = s.min? := by
  rw [TreeSet.min?_eq_head?_toList,List.head?_eq_getElem?]
  unfold TreeSet.atIdx? TreeMap.keyAtIdx? DTreeMap.keyAtIdx? TreeSet.toList TreeMap.keys DTreeMap.keys
  rw [Impl.keyAtIdx?_eq_getElem? s.inner.inner.wf.balanced,Impl.keys_eq_keys]
  cases s.inner.inner.inner.toListModel <;> rfl

private theorem pick_empty {s : Index} (h : Tracks s []) : s.pick = none := by
  have e : s.order.min? = none := by
    rw [TreeSet.min?_eq_none_iff, TreeSet.isEmpty_iff_forall_not_mem]
    rintro ⟨b,i,k⟩
    rw [h.valid]
    simp [Cell.priority, h.writes]
  simp [Index.pick,first_priority,e]

-- The winner is the first ready job. If all destinations are blocked
-- the first job in original order supplies the cycle-breaking source.
private theorem pick_eq {s : Index} {a b : List Job} {j : Job}
    (h : Tracks s (a ++ j :: b)) (ord : Ordered (a ++ j :: b))
    (pre : ∀ x ∈ a, s.ready x = false)
    (choice : s.ready j = true ∨ (a = [] ∧ ∀ x ∈ b, s.ready x = false)) :
    s.pick = some j := by
  have absent : (a.filter fun x => x.1.output == j.1.output) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx eq
    rcases choice with ok | ⟨rfl,_⟩
    · have bad := pre x hx
      rw [Index.ready, beq_iff_eq.mp eq] at bad
      exact Bool.noConfusion (ok.symm.trans bad)
    · contradiction
  have hd : (s.atKey j.1.output).writes.head? = some j := by
    rw [h.writes,List.filter_append,absent]
    simp
  let flag (x : Job) : Nat := if s.ready x then 0 else 1
  let pr (x : Job) : Priority := (flag x,x.2,x.1.output)
  have best : s.order.min? = some (pr j) := by
    apply TreeSet.min?_eq_some_iff_mem_and_forall.mpr
    constructor
    · rw [h.valid]
      simp [Cell.priority,hd,flag,Index.ready]
      rfl
    · rintro ⟨f,i,k⟩ mem
      rw [h.valid, Cell.priority] at mem
      cases hx : (s.atKey k).writes.head? with
      | none => simp [hx] at mem
      | some x =>
        simp only [hx, Option.map_some, Option.some.injEq] at mem
        have xm := List.mem_of_mem_head? hx
        rw [h.writes, List.mem_filter, beq_iff_eq] at xm
        obtain ⟨xm,rfl⟩ := xm
        rw [← mem]
        change ((compare (flag j) (flag x)).then
          ((compare j.2 x.2).then (compare j.1.output x.1.output))).isLE
        rw [Ordering.isLE_then_iff_or, Ordering.isLE_then_iff_or,
          Nat.compare_eq_lt, Nat.compare_eq_eq, Nat.compare_eq_lt, Nat.compare_eq_eq]
        rcases List.mem_append.mp xm with xa | xb
        · rcases choice with ok | ⟨rfl,_⟩
          · exact .inl (by simp [flag,ok,pre x xa])
          · contradiction
        · rcases List.mem_cons.mp xb with rfl | xb
          · simp
          have lt := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 x xb
          rcases choice with ok | ⟨_,all⟩
          · cases hx : s.ready x <;> simp [flag,ok,hx,lt]
          · cases hj : s.ready j <;> simp [flag,hj,all x xb,lt]
  simp [Index.pick,first_priority,best,pr,hd]

private abbrev Pair := Option VReg × VReg
private def waiting (p q : AllocPlan) (xs : List Pair) : Pair → Bool
  | (_,f) => !xs.any fun (src,_) => src.any fun a => p.locOf a == q.locOf f

private def Located (p q : AllocPlan) (l : List Job) :=
  ∀ x ∈ l, x.1.input = key (p.locOf x.1.src) ∧ x.1.output = key (q.locOf x.1.dst)

private theorem find_congr {f g : Job → Bool} {l : List Job}
    (ok : ∀ j ∈ l, f j = g j) : l.find? f = l.find? g := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.find?_cons,List.find?_cons,ok j (by simp),ih (fun x h => ok x (by simp [h]))]

private theorem find_eq {s : Index} {l : List Job} {p q : AllocPlan}
    (h : Tracks s l) (loc : Located p q l) :
    (l.map s.view).find? (waiting p q (l.map s.view)) = (l.find? s.ready).map s.view := by
  rw [List.find?_map]
  congr 1
  apply find_congr
  intro j hj
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, Index.view, waiting, Bool.not_eq_true',
    List.any_eq_false, List.forall_mem_map, Index.ready, Cell.ready, h.readers,
    Bool.or_eq_true, beq_iff_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  have eq (x : Job) (hx : x ∈ l) :
      p.locOf x.1.src = q.locOf j.1.dst ↔ x.1.input = j.1.output := by
    rw [(loc x hx).1, (loc j hj).2, key_eq]
  constructor
  · intro no
    by_cases saved : (s.atKey j.1.output).saved = true
    · exact .inl saved
    refine .inr fun x hx hk => ?_
    have a := no x hx
    simp [hk,saved,(eq x hx).mpr hk] at a
  · intro ready x hx
    by_cases same : x.1.input = j.1.output
    · have saved := ready.resolve_right fun clean => clean x hx same
      simp [same,saved]
    · have ne := mt (eq x hx).mp same
      split <;> simp [ne]

private def redirect (p : AllocPlan) (v : VReg) : Pair → Pair
  | (src,f) => if src.any (fun a => p.locOf a == p.locOf v) then (none,f) else (src,f)

private theorem view_save {l : List Job} {p q : AllocPlan} (s : Index) (loc : Located p q l)
    (v : VReg) :
    (l.map s.view).map (redirect p v) = l.map (s.save (key (p.locOf v))).view := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, redirect, Index.view, Index.save, at_update, (loc x hx).1, key_eq]
  by_cases he : p.locOf v = p.locOf x.1.src <;>
    cases hs : (s.atKey (key (p.locOf x.1.src))).saved <;> simp [he, hs] <;> grind

private def action (x : Pair) : ParallelMove :=
  match x.1 with
  | some a => .copy a x.2
  | none => .restore x.2

private theorem loop_cons (p q : AllocPlan) (n : Nat) (x : Pair) (xs : List Pair) :
    let l := x :: xs
    scheduleParallelMovesSpec.loop p q (n+1) l =
      match l.find? (waiting p q l) with
      | some (z,r) => action (z,r) :: scheduleParallelMovesSpec.loop p q n (l.erase (z,r))
      | none =>
        let v := x.1.getD noReg
        .save v :: scheduleParallelMovesSpec.loop p q n (l.map (redirect p v)) := by
  obtain ⟨a,b⟩ := x
  dsimp only
  rw [scheduleParallelMovesSpec.loop]
  rfl

private theorem run_eq {p q : AllocPlan} (n : Nat) (l : List Job) (s : Index)
    (acc : List ParallelMove) (h : Tracks s l) (ord : Ordered l) (loc : Located p q l) :
    run p n s acc = acc.reverse ++ scheduleParallelMovesSpec.loop p q n (l.map s.view) := by
  induction n generalizing s l acc with
  | zero => simp [run,scheduleParallelMovesSpec.loop]
  | succ n ih =>
    cases l with
    | nil => simp [run,pick_empty h,scheduleParallelMovesSpec.loop]
    | cons x xs =>
      rw [run,List.map_cons,loop_cons]
      dsimp only
      have found := find_eq h loc
      rw [List.map_cons] at found
      rw [found]
      cases hf : (x :: xs).find? s.ready with
      | none =>
        have all := List.find?_eq_none.mp hf
        have blocked : s.ready x = false := by simpa using all x (by simp)
        have pick := pick_eq (a := []) (j := x) (b := xs) h ord (by simp)
          (.inr ⟨rfl, fun y hy => by simpa using all y (by simp [hy])⟩)
        let v := (s.view x).1.getD noReg
        have source : (if (s.view x).1.isSome then x.1.input else key (p.locOf noReg)) =
            key (p.locOf v) := by
          simp only [v, Index.view, (loc x (by simp)).1]
          split <;> rfl
        have red := view_save s loc v
        rw [List.map_cons] at red
        unfold Index.ready at blocked
        simp only [pick,blocked,Bool.false_eq_true,↓reduceIte,source,Option.map_none]
        rw [red,ih _ _ _ (h.save _) ord loc]
        simp [v]
      | some j =>
        obtain ⟨ok,a,b,splitAt,early⟩ := List.find?_eq_some_iff_append.mp hf
        have pre : ∀ y ∈ a, s.ready y = false := fun y hy => by simpa using early y hy
        have track : Tracks s (a ++ j :: b) := splitAt ▸ h
        have order : Ordered (a ++ j :: b) := splitAt ▸ ord
        have physical : Located p q (a ++ j :: b) := splitAt ▸ loc
        have pick := pick_eq track order pre (.inl ok)
        have first : ∀ y ∈ a, y.1.output ≠ j.1.output := by
          intro y hy same
          have bad := pre y hy
          rw [Index.ready,same] at bad
          exact Bool.noConfusion (ok.symm.trans bad)
        have skip : s.view j ∉ a.map s.view := by
          intro mem
          obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
          have dst : y.1.dst = j.1.dst := congrArg Prod.snd eq
          exact first y hy (by rw [(physical y (by simp [hy])).2,dst,(physical j (by simp)).2])
        have erase : (s.view x :: xs.map s.view).erase (s.view j) =
            (a ++ b).map (s.remove j).view := by
          rw [← List.map_cons,splitAt,List.map_append,List.map_cons,List.erase_append_right _ skip,
            List.erase_cons_head,List.map_append]
          simp only [show (s.remove j).view = s.view from funext (view_remove s j)]
        have sub : (a ++ b).Sublist (a ++ j :: b) :=
          (List.sublist_cons_self j b).append_left a
        unfold Index.ready at ok
        simp only [pick,ok,↓reduceIte,Option.map_some,erase]
        rw [ih _ _ _ (track.remove first) (List.Pairwise.sublist sub order)
          (fun y hy => physical y (sub.subset hy))]
        simp [action]

theorem schedule_eq : scheduleParallelMovesSpec = schedule := by
  funext p q xs ys bank
  let jobs := (copies p q xs ys bank).zipIdx
  let s := jobs.foldr add ({} : Index)
  obtain ⟨h,clear⟩ := init jobs
  have ord : Ordered jobs := by
    change jobs.Pairwise (fun x y => x.2 < y.2)
    rw [← List.pairwise_map (f := Prod.snd) (R := fun a b : Nat => a < b), List.zipIdx_map_snd]
    exact List.pairwise_lt_range' 1
  have loc : Located p q jobs := by
    intro x hx
    have hx' : x.1 ∈ copies p q xs ys bank := by
      simpa only [jobs,List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_filterMap.mp hx'
    dsimp only at eq
    split at eq
    · rw [← Option.some.inj eq]
      exact ⟨rfl,rfl⟩
    · contradiction
  have views : jobs.map s.view = (xs.zip ys).filterMap (fun (a,b) =>
      let d := q.locOf b
      if d.isSimd == bank && d != .erased && p.locOf a != d then some (some a,b) else none) := by
    have raw : s.view = (fun c : Copy => (some c.src,c.dst)) ∘ Prod.fst := by
      funext j
      simp [s, Index.view,clear]
    rw [raw,← List.map_map,List.zipIdx_map_fst,copies,List.map_filterMap]
    congr 1
    funext ⟨a,b⟩
    dsimp only
    split <;> rfl
  unfold scheduleParallelMovesSpec schedule
  rw [← views]
  dsimp only
  rw [List.length_map]
  change scheduleParallelMovesSpec.loop p q (2*jobs.length) (jobs.map s.view) =
    if jobs.isEmpty then [] else run p (2*jobs.length) s []
  split
  · rename_i e
    rw [List.isEmpty_iff.mp e]
    rfl
  · exact (run_eq _ _ _ [] h ord loc).symm

end MoveQueue

/-- Both native ABIs pass at most seven words in registers. For these
    shuffles the list search is bounded, while constructing the two trees
    dominates scheduling. Keep the indexed algorithm on wider CFG edges.
    Testing a bounded prefix avoids traversing a large worklist. -/
def scheduleParallelMoves (src dst : AllocPlan) (xs ys : List VReg) (simd : Bool) :=
  if (xs.drop 7).isEmpty then scheduleParallelMovesSpec src dst xs ys simd
  else MoveQueue.schedule src dst xs ys simd

theorem scheduleParallelMoves_eq :
    @scheduleParallelMovesSpec = @scheduleParallelMoves := by
  funext src dst xs ys simd
  simp only [scheduleParallelMoves,MoveQueue.schedule_eq,ite_self]

theorem moves_refine : (Sinter.Refine.Arrow Eq Eq) scheduleParallelMovesSpec scheduleParallelMoves :=
  Sinter.Refine.Arrow.of_eq scheduleParallelMoves_eq

/-- Decidable predicate: `AluOp`s lowered by native `aluImm` emitters (zero wildcards). -/
def aluOpSupportsImm : AluOp → Bool
  | .add64 | .sub64 | .and64 | .or64 | .xor64 | .mul64 | .shl64 | .lshr64 | .ashr64
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .mul32 | .shl32 | .lshr32 | .ashr32 => true
  | .udiv64 | .urem64 | .sdiv64 | .srem64
  | .udiv32 | .urem32 | .sdiv32 | .srem32
  | .blsr64 | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
  | .bswap64 | .bswap32 | .bswap16
  | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => false

/-- Decidable predicate: `SinterSlot`s that have total native machine-code lowering
    (rejecting unsupported `aluImm` opcodes, unknown `fpSimd` opcodes, and unlowered
    abstract-heap `shape*` ops so zero silent miscompilations can ever pass emission
    or native certificate checking). -/
def slotSupportedNative : SinterSlot → Bool
  | .const64 .. | .mov .. | .alu .. | .wide .. | .cmp .. | .select ..
  | .atomicFence .. | .observePt .. | .call ..
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => true
  | .sliceLoad _ _ _ vid .. | .sliceStore _ _ vid ..
  | .atomicLoad64 _ _ _ vid .. | .atomicStore64 _ _ vid .. | .atomicCas64 _ _ _ vid ..
  | .atomicRmw64 _ _ _ _ vid ..
  | .viewLen _ vid .. | .atomicOr64 _ vid .. => vid < 1024  -- A64 scaled LDR of the view table
  | .aluImm op .. => aluOpSupportsImm op
  | .fpSimd opCode .. => (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isSome
  | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => false

/-- How the emitter represents a definition near a conditional branch. -/
inductive BranchValue where
  | ordinary
  | zeroBranch (input : VReg) (small equal : Bool)
  | scaled (base index : VReg)
  | paired (other : VReg)
  | consumed
  | tag
  | copy
  | selectFlags (cc : CmpCond)
  | oddOrBelow (limit : UInt64)
  | immediate (n : UInt64)
  | fpLoad (dest : VReg)
  | fpLoaded
  | flags (cc : CmpCond) (imm : Option UInt64)
  | omit
  | result
  deriving Inhabited, DecidableEq

inductive WindowOp where
  | keep
  | skip
  | emit (f : Core.Isle.Fusion)
  | packed (pair : Core.Packed.Pair)
  deriving Inhabited

abbrev Windows := Array WindowOp

def windowOp (ws : Windows) (s : SinterSlot) : WindowOp :=
  match s with
  | .alu _ d .. | .aluImm _ d .. | .cmp _ _ d .. | .const64 _ d .. | .fpSimd _ d .. =>
    ws[d.toNat]?.getD .keep
  | _ => .keep

/-- A live-through volatile can stay on the caller's stack after one
call until a later call returns. Tokens identify the two boundaries.
The permanent home (and hence the observation map) is unchanged. -/
structure CallCuts where
  save : List UInt8 := []
  reload : List UInt8 := []
  deriving Inhabited

structure BranchInfo where
  cuts : Array CallCuts := #[]
  xWindows : Windows := #[]
  aWindows : Windows := #[]
  values : Array BranchValue := #[]
  delayed : Option VReg := none
  -- Removed singleton trap blocks map to the last bounds failure.
  pads : Array (Option UInt16) := #[]
  -- Logical label of the physical successor. Missing only on the
  -- standalone templates that still use source order.
  nextBlock : Array Nat := #[]
  deriving Inhabited

def BranchInfo.atReg (b : BranchInfo) (r : VReg) :=
  b.values[r.toNat]?.getD .ordinary

def BranchInfo.redirect (b : BranchInfo) (t : UInt16) : UInt16 :=
  ((b.pads[t.toNat]?).join).getD t

def BranchInfo.falls (b : BranchInfo) (bi : Nat) (t : UInt16) : Bool :=
  if let some next := b.nextBlock[bi]? then t.toNat == next else
  t.toNat == bi + 1 || (t.toNat == bi + 2 && (b.pads[bi+1]?).join.isSome)

/-- Only unconditional trap blocks with no arguments, effects or observations
    can become aliases. Keep any target reached by a table or an unconditional
    fall-through. A conditional edge may fall through the removed pad to the
    hot successor. Never discard the function entry. -/
def outlineTrap11Blocks (fn : SinterFunc) (blocks : Array (List SinterSlot)) :
    Array (Option UInt16) := Id.run do
  let mut candidates := #[]
  for i in [:blocks.size] do
    if let some [.trap 11] := blocks[i]? then
      if i != 0 && fn.blocks[i]!.paramsCnt == 0 then candidates := candidates.push i
    if let some (.brTable ..) := blocks[i]!.getLast? then return #[]
  if candidates.size < 2 then return #[]
  let pad := candidates.back!
  let mut pads := Array.replicate blocks.size none
  for i in candidates do
    if i == pad then break
    match blocks[i-1]!.getLast? with
    | some (.br t ..) => if t.toNat == i then continue
    | some (.brCond _ t _ _ f ..) =>
      if (t.toNat == i || f.toNat == i) && !(t.toNat == i+1 || f.toNat == i+1) then continue
    | _ => pure ()
    pads := pads.set! i (some pad.toUInt16)
  return pads

def entryFormals (fn : SinterFunc) : List VReg :=
  if fn.blocks.size > 0 then
    (fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []
  else []

def slotUsesTable : SinterSlot → Bool
    | .atomicLoad64 .. | .atomicStore64 .. | .atomicRmw64 .. | .atomicCas64 ..
    | .sliceLoad .. | .sliceStore .. | .viewLen .. | .atomicOr64 .. | .call .. | .tailCall .. => true
    | _ => false

def usesTable (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any slotUsesTable

def hasCalls (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any fun | .call .. => true | _ => false

/-- Project a single call's live-through set onto a volatile bank.
    Enumerating the bank fixes the order and prevents duplicate saves. -/
def liveColors (plan : AllocPlan) (rs : Array VReg) (loc : UInt8 → RegLoc)
    (bank : List UInt8) : List UInt8 :=
  bank.filter fun p => rs.any fun r => plan.locOf r == loc p

theorem liveColors_mem (plan : AllocPlan) (rs : Array VReg) (loc : UInt8 → RegLoc)
    (bank : List UInt8) (p : UInt8) :
    p ∈ liveColors plan rs loc bank ↔ p ∈ bank ∧ ∃ r ∈ rs, plan.locOf r = loc p := by
  simp [liveColors,Array.mem_iff_getElem]
  exact fun _ => ⟨fun ⟨i,hi,h⟩ => ⟨_,⟨i,hi,rfl⟩,h⟩,fun ⟨_,⟨i,hi,rfl⟩,h⟩ => ⟨i,hi,h⟩⟩

namespace CallCuts

/-- A split has a single save before the first clobber and a single
reload after the second. The intervening computation, including the
second argument setup, must not read the parked colors. -/
def restore {α : Type} (ks : List UInt8) (old new : UInt8 → α) : UInt8 → α :=
  fun k => if ks.contains k then old k else new k

theorem shared_save {α : Type} (ks : List UInt8) (first second : (UInt8 → α) → UInt8 → α)
    (unread : ∀ x y, (∀ k, k ∉ ks → x k = y k) →
      ∀ k, k ∉ ks → second x k = second y k) (s : UInt8 → α) :
    let t := restore ks s (first s)
    restore ks t (second t) = restore ks s (second (first s)) := by
  intro t
  funext k
  by_cases h : k ∈ ks
  · simp [restore,t,h]
  · have eq := unread t (first s) (by intro i hi; simp [t,restore,hi]) k h
    simpa [restore,h] using eq

-- Keep only membership while scanning between calls. Nat shifts preserve
-- every UInt8 color, including values outside the machine register bank.
-- Filtering the original bank at the boundary preserves its exact order.
private def bit (k : UInt8) : Nat := 1 <<< k.toNat

private def gprBit (p : AllocPlan) (r : VReg) : Nat :=
  match p.locOf r with
  | .physGpr k => bit k
  | _ => 0

private def across (p : AllocPlan) (vol : Nat) (rs : Array VReg) : Nat :=
  vol &&& rs.foldl (fun m r => m ||| gprBit p r) 0

private def killed (p : AllocPlan) (fn : SinterFunc) (sl : SinterSlot) : Nat :=
  let reads := (slotUses fn sl).foldl (fun m r => m ||| gprBit p r) 0
  (slotDefs sl).foldl (fun m r => m ||| gprBit p r) reads

private def keep (bank : List UInt8) (bits : Nat) :=
  bank.filter fun k => bits.testBit k.toNat

private def untouched (p : AllocPlan) (fn : SinterFunc) (sl : SinterSlot) (ks : List UInt8) :=
  let operands := slotUses fn sl ++ slotDefs sl
  ks.filter fun k => !operands.any fun r => p.locOf r == .physGpr k

theorem untouched_iff (p : AllocPlan) (fn : SinterFunc) (sl : SinterSlot)
    (ks : List UInt8) (k : UInt8) :
    k ∈ untouched p fn sl ks ↔ k ∈ ks ∧
      ∀ r ∈ slotUses fn sl ++ slotDefs sl, p.locOf r ≠ .physGpr k := by
  simp only [untouched,List.mem_filter,Bool.not_eq_true',List.any_eq_false,beq_iff_eq,ne_eq]

private def remove (p : AllocPlan) (ks : List UInt8) (rs : Array VReg) :=
  rs.filter fun r => match p.locOf r with
    | .physGpr k => !ks.contains k
    | _ => true

private theorem gprBit_at (p : AllocPlan) (r : VReg) (k : UInt8) :
    (gprBit p r).testBit k.toNat = (p.locOf r == .physGpr k) := by
  cases e : p.locOf r <;> apply Bool.eq_iff_iff.mpr <;>
    simp [gprBit,e,bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,UInt8.toNat_inj]

private theorem gprs_at (p : AllocPlan) (xs : List VReg) (k : UInt8) (n : Nat) :
    (xs.foldl (fun m r => m ||| gprBit p r) n).testBit k.toNat =
      (n.testBit k.toNat || xs.any (fun r => p.locOf r == .physGpr k)) := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,Nat.testBit_or,gprBit_at,List.any_cons,Bool.or_assoc]

private def volatile (bank : List UInt8) :=
  bank.foldl (fun m k => m ||| bit k) 0

private theorem volatile_at (bank : List UInt8) (k : UInt8) :
    (volatile bank).testBit k.toNat = bank.contains k := by
  have aux (xs : List UInt8) (n : Nat) :
      (xs.foldl (fun m r => m ||| bit r) n).testBit k.toNat =
        (n.testBit k.toNat || xs.contains k) := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,Nat.testBit_or,List.contains_cons,Bool.or_assoc]
      have e : (bit x).testBit k.toNat = (k == x) := by
        apply Bool.eq_iff_iff.mpr
        simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,UInt8.toNat_inj] <;> exact eq_comm
      rw [e]
  simp [volatile,aux]

private theorem across_eq (p : AllocPlan) (bank : List UInt8) (rs : Array VReg) :
    keep bank (across p (volatile bank) rs) = liveColors p rs .physGpr bank := by
  unfold keep liveColors
  apply List.filter_congr
  intro k hk
  simp [across,Nat.testBit_and,volatile_at,hk,← Array.foldl_toList,gprs_at]

private def pendingAfter (pending killed : Nat) :=
  pending ^^^ (pending &&& killed)

private theorem pendingAfter_eq (p : AllocPlan) (fn : SinterFunc) (sl : SinterSlot)
    (bank : List UInt8) (pending : Nat) :
    keep bank (pendingAfter pending (killed p fn sl)) = untouched p fn sl (keep bank pending) := by
  simp only [keep,untouched,List.filter_filter]
  apply List.filter_congr
  intro k _
  simp [pendingAfter,killed,Nat.testBit_xor,Nat.testBit_and,gprs_at]
  cases pending.testBit k.toNat <;> simp

private theorem common_eq (bank : List UInt8) (pending next : Nat) :
    keep bank (pending &&& next) = (keep bank pending).filter (keep bank next).contains := by
  simp only [keep,List.filter_filter]
  apply List.filter_congr
  intro k hk
  apply Bool.eq_iff_iff.mpr
  simp [Nat.testBit_and,hk,and_comm]

-- The ordinary call emitter will still save every other live color.
-- SIMD registers are in a separate bank with a separate save protocol.
theorem remaining (p : AllocPlan) (ks bank : List UInt8) (rs : Array VReg) (k : UInt8) :
    k ∈ liveColors p (remove p ks rs) .physGpr bank ↔
      k ∈ liveColors p rs .physGpr bank ∧ k ∉ ks := by
  simp only [liveColors_mem, remove, Array.mem_filter]
  constructor
  · rintro ⟨hb,r,⟨hr,keep⟩,e⟩
    exact ⟨⟨hb,r,hr,e⟩,by simpa [e] using keep⟩
  · rintro ⟨⟨hb,r,hr,e⟩,hk⟩
    exact ⟨hb,r,⟨hr,by simp [e,hk]⟩,e⟩

-- Count pairs of stack words, including ABI alignment padding.
private def pairs (n : Nat) := (n+1)/2

/-- Split only within a basic block. A branch or observation always
ends the search. Neither the intervening slots nor the second call may
read a parked color. In particular, check the entire argument slab,
including outgoing stack arguments. Never change the canonical live
rows shared with the verifier or the other ISA. -/
def plan (fn : SinterFunc) (blocks : Array (List SinterSlot)) (p : AllocPlan)
    (bank : List UInt8) (live : TreeScan.RegRows) : Array CallCuts × TreeScan.RegRows := Id.run do
  if live.isEmpty then return (#[], live)
  let mut cuts : Array CallCuts := #[]
  let mut rows := live
  let mut seen := ByteArray.mk (Array.replicate live.size 0)
  let vol := volatile bank
  for body in blocks do
    let mut prev := noReg
    let mut pending := 0
    -- The save cost depends on the original row, even after later
    -- instructions have ruled out some of its registers.
    let mut prior := 0
    for sl in body do
      if let .observePt .. := sl then
        pending := 0
        continue
      if pending != 0 then
        pending := pendingAfter pending (killed p fn sl)
      let .call _ _ tok .. := sl | continue
      let some rs := live[tok.toNat]? | return (#[],live)
      -- A repeated token makes the transfer ambiguous.
      if seen[tok.toNat]! != 0 then return (#[],live)
      seen := seen.set! tok.toNat 1
      let next := across p vol rs
      let shared := pending &&& next
      if shared != 0 then
        let common := keep bank shared
        let n := common.length
        let count := (keep bank prior).length
        let after := (keep bank next).length
        if pairs n + pairs (count-n) + pairs (after-n) < pairs count + pairs after then
          if cuts.isEmpty then cuts := Array.replicate live.size {}
          cuts := cuts.set! prev.toNat {save := common}
          cuts := cuts.set! tok.toNat {reload := common}
          rows := (rows.modify prev.toNat (remove p common)).modify tok.toNat (remove p common)
          pending := 0
          continue
      prev := tok
      pending := next
      prior := next
  return (cuts,rows)
end CallCuts

def BranchInfo.splitCalls (info : BranchInfo) (heap : Bool) (fn : SinterFunc)
    (blocks : Array (List SinterSlot)) (p : AllocPlan) (bank : List UInt8)
    (live : TreeScan.RegRows) : BranchInfo × TreeScan.RegRows :=
  if heap then
    let (cuts,rows) := CallCuts.plan fn blocks p bank live
    ({info with cuts},rows)
  else (info,live)

def savedGprs (plan : AllocPlan) (bank : List UInt8) : List UInt8 :=
  bank.filter fun i => i < plan.numPhysUsed && plan.locs.contains (.physGpr i)

/-- A guard on the incoming word followed by an immediate return. No
    alternate edges may enter the unframed blocks or repeat the frame setup.
    The slow successor must start with a value definition, before any
    observation or use of a spill. -/
private def earlyReturn? (fn : SinterFunc) (blocks : Array (List SinterSlot))
    (vs : BranchInfo) : Option (VReg × VReg) := do
  let [p] := entryFormals fn | none
  let entry ← blocks[0]?
  let [.aluImm .and64 d a 1, .brCond c 1 _ 0 2 _ 0 _] :=
    entry.dropWhile (fun | .observePt .. => true | _ => false) | none
  guard (p == a && d == c && vs.atReg c == .flags .ne none)
  let [.const64 .i64 v _, .ret .i64 r _] ← blocks[1]? | none
  guard (v == r)
  let some first := (← blocks[2]?).head? | none
  let [start] := slotDefs first | none
  guard ((blocks.toList.drop 1).all fun b =>
    match b.getLast? with
    | some (.br t ..) => t > 2
    | some (.brTable _ off n d _) => (fn.tableEdges off n d).all (· > 2)
    | some (.brCond _ t _ _ f ..) => t > 2 && f > 2
    | _ => true)
  return (v, start)

/-- A scale and its only consuming ADD form one address expression.
    Both temporaries die inside the window. The base and index are still
    in their input locations because neither intermediate writes a register. -/
private def scaledWord? (shift add mem : SinterSlot) (once : VReg → Bool) :
    Option (VReg × VReg × VReg × VReg) := do
  let .aluImm .shl64 sh index 3 := shift | none
  let .alu .add64 addr x y := add | none
  let base ← if x == sh then some y else if y == sh then some x else none
  let (store,ptr,disp) ← match mem with
    | .sliceLoad .w64 _ _ 0 p _ d => some (false,p,d)
    | .sliceStore .w64 _ 0 p _ _ d => some (true,p,d)
    | _ => none
  guard (once sh && once addr && addr == ptr && disp < 32768)
  -- Rebind the virtual inputs to the canonical operand positions.
  let some (.xmem _ (.sib _ _ 3 _)) := (Core.Isle.selectForm .x64).apply?
    (.indexed store (.imm .shl64 1 3) (.bin .add64 0 4) disp) | none
  return (sh,addr,base,index)

/-- Use the token result to identify a store. It is unique in the SSA
    even though it has no physical location. -/
private def pairWord? (p : AllocPlan) (a b : SinterSlot) : Option (VReg × VReg × VReg) := do
  let (first,second,other,i,x,y,d,e) ← match a,b with
    | .sliceLoad .w64 _ x 0 i t d, .sliceLoad .w64 _ y 0 j u e => do
      guard (i == j && t == u && i != x && p.locOf x != p.locOf y)
      pure (x,y,y,i,x,y,d,e)
    | .sliceStore .w64 t 0 i x _ d, .sliceStore .w64 u 0 j y v e => do
      guard (i == j && t == v)
      pure (t,u,y,i,x,y,d,e)
    | _,_ => none
  guard ((Core.Isle.pairMode 13 d.toNat).isSome && e == d + 8)
  let .physGpr _ := p.locOf i | none
  let .physGpr _ := p.locOf x | none
  let .physGpr _ := p.locOf y | none
  return (first,second,other)

/-- Every cycle through i has an edge from a block ≥ i to one ≤ i.
Compute the minimum target of each suffix once. This conservative test
also covers irreducible loops and table branches, independent of layout. -/
private def mayRepeat (fn : SinterFunc) (blocks : Array (List SinterSlot)) : Array Bool := Id.run do
  let mut mask := Array.replicate blocks.size false
  let mut target := blocks.size
  for j in [:blocks.size] do
    let i := blocks.size - 1 - j
    for t in TreeScan.successors fn blocks.size blocks[i]! do
      target := min target t
    mask := mask.set! i (target ≤ i)
  return mask

-- Reject impossible first pairs before allocating the candidate lists
-- or invoking the full two- and three-slot selectors.
private def fusionPrefix : SinterSlot → SinterSlot → Bool
  | .aluImm .shl64 .., .alu .add64 .. | .aluImm .shl64 .., .alu .sub64 ..
  | .alu .mul64 .., .alu .add64 .. | .alu .mul64 .., .alu .sub64 ..
  | .aluImm .lshr64 .., .aluImm .and64 .. | .alu .add64 .., .aluImm .add64 ..
  | .const64 .., .cmp .. | .aluImm .and64 .., .const64 .i64 _ 0
  | .alu .and64 .., .const64 .i64 _ 0 => true
  | _,_ => false

private def nextWindow (arch : Core.Isle.Arch) (a b : SinterSlot) (tail : List SinterSlot) :=
  if !fusionPrefix a b then none else
  let longer := match tail with
    | third :: _ => (Core.Isle.Fusion.rule arch).apply? [a,b,third]
    | [] => none
  longer.orElse fun _ => (Core.Isle.Fusion.rule arch).apply? [a,b]

-- Every accepted fusion reconstructs a prefix passing the gate. This
-- includes the noncommutative and swapped operand orderings.
private theorem prefix_slots (f : Core.Isle.Fusion) :
    (match f.slots with | a :: b :: _ => fusionPrefix a b | _ => false) = true := by
  cases f with
  | shift op _ _ _ _ _ disp => cases op <;> cases disp <;> rfl
  | mac op _ _ _ _ _ => cases op <;> rfl
  | test _ mask _ _ _ _ => cases mask <;> rfl
  | _ => rfl

private theorem nextWindow_eq (arch : Core.Isle.Arch) (a b : SinterSlot) (tail : List SinterSlot) :
    nextWindow arch a b tail =
      (match tail with
        | third :: _ => (Core.Isle.Fusion.rule arch).apply? [a,b,third]
        | [] => none).orElse fun _ => (Core.Isle.Fusion.rule arch).apply? [a,b] := by
  unfold nextWindow
  split
  next miss =>
    have reject (xs : List SinterSlot) :
        (Core.Isle.Fusion.rule arch).apply? (a :: b :: xs) = none := by
      cases e : (Core.Isle.Fusion.rule arch).apply? (a :: b :: xs) with
      | none => rfl
      | some f =>
        have yes := prefix_slots f
        rw [← Core.Isle.Fusion.replay e] at yes
        change fusionPrefix a b = true at yes
        simp [yes] at miss
    cases tail <;> simp [reject]
  rfl

@[inline] private def packWindow (a b : SinterSlot) (arm : Bool) :=
  if a matches .fpSimd .. then Core.Packed.select? a b arm else none

-- Under the current cost model the integer gather and extract already
-- cost more than two scalar ops. Make a change in that model force a
-- review of the gate.
private theorem packWindow_eq (a b : SinterSlot) (arm : Bool) :
    packWindow a b arm = Core.Packed.select? a b arm := by
  unfold packWindow
  split
  · rfl
  next no =>
    cases h : Core.Packed.select? a b arm with
    | none => rfl
    | some p =>
      have cheap := Core.Packed.select_cheaper h
      rw [← (Core.Packed.select_ok h).2.1] at no
      have int : p.op.floating = false := by
        cases op : p.op <;> first | rfl | (rw [op] at no; exact (no _ _ _ _ _ _ rfl).elim)
      cases arm <;> simp [Core.Packed.Pair.cost,int] at cheap <;> split at cheap <;> omega

/-- Reserve disjoint windows, longest first. Restrict substitution to
    unique definitions and require a single use of every interior value.
    Earlier memory, tag, return and conditional plans take precedence. -/
private def windows (fn : SinterFunc) (arch : Core.Isle.Arch) (blocks : Array (List SinterSlot))
    (vs : Array BranchValue) (defs : Array Nat) (once : VReg → Bool) : Windows := Id.run do
  let mut ws := Array.replicate vs.size WindowOp.keep
  let repeated := Thunk.mk fun _ => mayRepeat fn blocks
  for block in blocks, i in [:blocks.size] do
    -- Prepending candidates retains the right-to-left tie break. Reserve
    -- their destinations only after the ordinary windows have won.
    let mut packs : List Core.Packed.Pair := []
    let mut rest := block
    for first in block do
      rest := rest.tail
      let second :: tail := rest | continue
      if let some p := packWindow first second (decide (arch = .arm64)) then
        packs := p :: packs
      let some f := nextWindow arch first second tail | continue
      let d :: temps := (f.slots.flatMap slotDefs).reverse | continue
      let free := fun (r : VReg) => defs[r.toNat]? == some 1 &&
        match ws[r.toNat]? with | some .keep => true | _ => false
      if !free d || !temps.all (fun r => once r && free r) then continue
      let ordinary := fun (r : VReg) => vs[r.toNat]? == some .ordinary
      match f with
      | .test _ _ t z _ cc =>
        if !ordinary t || vs[z.toNat]? != some .omit ||
            !(vs[d.toNat]? == some (.immediate 0) || vs[d.toNat]? == some (.flags cc (some 0)))
          then continue
      | .compare _ _ _ t _ _ cc =>
        if !ordinary t || !(ordinary d || vs[d.toNat]? == some (.flags cc none)) then continue
      | _ => if !ordinary d || !temps.all ordinary then continue
      for r in temps do ws := ws.set! r.toNat .skip
      ws := ws.set! d.toNat (.emit f)
    -- The interpreter and native replay share Packed.select?. Reserve
    -- both destinations only after the ordinary instruction windows.
    -- Gather all sources at the first PC, before either home is reused.
    for p in packs do
      if repeated.get[i]! then continue
      let free := fun (r : VReg) => defs[r.toNat]? == some 1 &&
        vs[r.toNat]? == some .ordinary &&
        match ws[r.toNat]? with | some .keep => true | _ => false
      if !free p.lo.dst || !free p.hi.dst then continue
      let ty := if p.op.floating then ValTy.f64 else .i64
      let typed := fun (l : Core.Packed.Lane) =>
        regTy? fn l.dst == some ty && regTy? fn l.x == some ty && regTy? fn l.y == some ty
      if !typed p.lo || !typed p.hi then continue
      ws := (ws.set! p.lo.dst.toNat (.packed p)).set! p.hi.dst.toNat .skip
  return ws

/-- A fused definition must immediately precede its sole consumer in the
    same block. Count *all* uses, including edge arguments and dominated
    blocks. An adjacent one-use constant can become a compare immediate. -/
def branchInfoWith (fn : SinterFunc) (canDelay : Bool) (blocks : Array (List SinterSlot))
    (privatePlan : Option (Bool × AllocPlan) := none) : BranchInfo := Id.run do
  if fn.blocks.size == 1 && privatePlan.isNone then return {}
  let mut uses := Array.replicate fn.numRegs.toNat (0 : Nat)
  let mut defs := Array.replicate fn.numRegs.toNat (0 : Nat)
  for b in fn.blocks do
    for r in (fn.getArgs b.paramsOff b.paramsCnt).getD [] do
      defs := defs.modify r.toNat (· + 1)
  for block in blocks.toList do
    for sl in block do
      for r in slotDefs sl do defs := defs.modify r.toNat (· + 1)
      for r in slotUses fn sl do
        uses := uses.modify r.toNat (· + 1)
  let once := fun (r : VReg) => uses[r.toNat]? == some 1
  let mut vs := Array.replicate fn.numRegs.toNat BranchValue.ordinary
  for block in blocks.toList do
    let mut last : Option SinterSlot := none
    for sl in block do
      match last, sl with
      | some (.aluImm .shl64 d _ 1), .aluImm .or64 r y 1 =>
        if d == y && once d then
          vs := vs.set! d.toNat .tag
          vs := vs.set! r.toNat .copy
      | some (.sliceLoad .w64 _ d 0 _ _ off), .fpSimd op out src b c _ =>
        if op == Isa.FloatSimd.FpSimdOp.f64FromBitsI64.code && off < 32768 &&
            d == src && once d && b == noReg && c == noReg then
          vs := vs.set! d.toNat (.fpLoad out)
          vs := vs.set! out.toNat .fpLoaded
      | some (.const64 _ r n), .cmp _ _ d _ b =>
        if b == r && once r && Core.Isle.cmpImm .arm64 false n then
          vs := vs.set! d.toNat (.immediate n)
          vs := vs.set! r.toNat .omit
      | some (.aluImm .and64 d _ 1), .select .i64 r c _ _
      | some (.alu .and64 d _ _), .select .i64 r c _ _ =>
        if d == c && once d then
          vs := vs.set! d.toNat (.flags .ne none)
          vs := vs.set! r.toNat (.selectFlags .ne)
      | some (.cmp cc _ d _ _), .select .i64 r c _ _ =>
        if d == c && once d then
          let imm := match vs[d.toNat]! with
            | .immediate n => some n
            | _ => none
          vs := vs.set! d.toNat (.flags cc imm)
          vs := vs.set! r.toNat (.selectFlags cc)
      | _, _ => pure ()
      last := some sl
  for block in blocks.toList do
    let .brCond c t _ tn f _ fnn _ :: sl :: rest := block.reverse | continue
    if !once c then continue
    match sl with
    | .cmp cc small d lhs _ =>
      if d == c then
        let imm := match vs[d.toNat]! with
          | .immediate n => some n
          | _ => none
        let test := match rest with
          | .const64 .i64 _ 0 :: mask :: _ =>
            !small && once lhs && (Core.Isle.Fusion.mask? mask).any (·.1 == lhs)
          | _ => false
        if privatePlan.any Prod.fst && !test && imm == some 0 && (cc == .eq || cc == .ne) then
          vs := vs.set! c.toNat (.zeroBranch lhs small (cc == .eq))
        else vs := vs.set! c.toNat (.flags cc imm)
    | .alu .or64 d a b =>
      -- Encode the common immediate-or-small guard in carry. The first
      -- instruction still reads x at its original PC, even if it dies here.
      let .cmp .ult false small x k :: .const64 .i64 limit n ::
          .aluImm .and64 odd y 1 :: _ := rest | continue
      if d == c && x == y && a == odd && b == small && k == limit && n < 4096 &&
          once odd && once k && once small then
        vs := vs.set! odd.toNat (.oddOrBelow n)
        vs := vs.set! k.toNat .omit
        vs := vs.set! small.toNat .omit
        vs := vs.set! c.toNat (.flags .ult none)
    | .alu .and64 d .. | .aluImm .and64 d _ 1 =>
      if d == c then vs := vs.set! c.toNat (.flags .ne none)
    | .aluImm .lshr64 d word 1 =>
      -- A second tag may intervene. Carry the raw comparison through
      -- the same locations so coalescing can erase all three copies.
      let more := match rest with
        | .aluImm .or64 _ x 1 :: .aluImm .shl64 y _ 1 :: tail =>
          if x == y then tail else rest
        | _ => rest
      let .aluImm .or64 w sh 1 :: .aluImm .shl64 u raw 1 :: .cmp cc _ v _ _ :: _ := more
        | continue
      if c == d && word == w && sh == u && raw == v && once w && once u && once v then
        if more.length == rest.length then
          let imm := match vs[v.toNat]! with
            | .immediate n => some n
            | _ => none
          vs := vs.set! v.toNat (.flags cc imm)
          vs := vs.set! u.toNat .omit
          vs := vs.set! w.toNat .omit
          vs := vs.set! c.toNat (.flags cc none)
        else
          for r in [u,w,c] do vs := vs.set! r.toNat .copy
    | _ => pure ()
  let mut pads := #[]
  if let some (arm,plan) := privatePlan then
    pads := outlineTrap11Blocks fn blocks
    for block in blocks do
      let mut prev := none
      let mut before := none
      for sl in block do
        if let some last := prev then
          if arm then
            if let some (a,b,data) := pairWord? plan last sl then
              if vs[a.toNat]? == some .ordinary && vs[b.toNat]? == some .ordinary then
                vs := vs.set! a.toNat (.paired data)
                vs := vs.set! b.toNat .consumed
          else if let some first := before then
            if let some (sh,addr,x,y) := scaledWord? first last sl once then
              let ordinary := match sl with
                | .sliceLoad _ _ d .. => vs[d.toNat]? == some .ordinary
                | _ => true
              if ordinary && vs[sh.toNat]? == some .ordinary && vs[addr.toNat]? == some .ordinary then
                vs := vs.set! sh.toNat .consumed
                vs := vs.set! addr.toNat (.scaled x y)
        before := prev
        prev := some sl
  let info : BranchInfo := {
    values := vs, pads
    xWindows := if privatePlan.any Prod.fst then #[] else windows fn .x64 blocks vs defs once
    aWindows := if privatePlan.any (!·.1) then #[] else windows fn .arm64 blocks vs defs once }
  if canDelay then
    if let some (r, start) := earlyReturn? fn blocks info then
      return { info with values := vs.set! r.toNat .result, delayed := some start }
  return info

def branchInfo (fn : SinterFunc) (canDelay : Bool) : BranchInfo :=
  if fn.blocks.size == 1 then {} else
  branchInfoWith fn canDelay (fn.blockSlices.getD #[])

def computeObserveLiveSets (fn : SinterFunc) : List TreeScan.Obs :=
  (TreeScan.points fn (TreeScan.analyze fn)).obs
def computeCallLiveSets (fn : SinterFunc) : List (VReg × List VReg) :=
  (TreeScan.points fn (TreeScan.analyze fn)).calls.map fun (tok,rs) => (tok,rs.toList)

/-- Diagnostic hulls only. Never used to decide interference. -/
def computeLiveIntervals (fn : SinterFunc) :
    Array (Option (Nat × Nat)) × List TreeScan.Obs := Id.run do
  let flow := TreeScan.analyze fn
  let extend (a : Array (Option (Nat × Nat))) (pc : Nat) (r : VReg) :=
    if h : r.toNat < a.size then
      let (lo,hi) := a[r.toNat].getD (pc,pc)
      a.set r.toNat (some (min lo pc,max hi pc))
    else a
  let mut a := Array.replicate fn.numRegs.toNat none
  for b in List.range fn.blocks.size do
    let mut pc := fn.blocks[b]!.startOp.toNat
    a := (flow.liveIn b).foldSetBits (fun a r => extend a pc r) a
    for r in flow.params[b]! do a := extend a pc r
    for sl in flow.bodies[b]! do
      for r in slotUses fn sl ++ slotDefs sl do a := extend a pc r
      pc := pc + 1
    a := (flow.liveOut b).foldSetBits (fun a r => extend a (pc - 1) r) a
  return (a,(TreeScan.points fn flow).obs)

def defaultCalleeSavedGprs (numPhysGprs : Nat) : List UInt8 :=
  if numPhysGprs == 16 then [12, 13, 14, 15]
  else if numPhysGprs == 10 || numPhysGprs == 9 then [0, 1, 2, 3]
  else []

namespace TreeScan

structure Bank where
  phys : UInt32 := 0
  stack : Nat := 0

private def bit (p : UInt8) : UInt32 := 1 <<< p.toUInt32

private def ctz (x : UInt32) : UInt8 :=
  ((x &&& (0 - x)).toNat.log2).toUInt8

private def full (n : Nat) : UInt32 :=
  if n >= 32 then 0xffffffff else (1 <<< n.toUInt32) - 1

private def Bank.mark (a : Bank) (l : RegLoc) (on : Bool) : Bank :=
  match l with
  | .physGpr p | .physSimd p =>
    { a with phys := if on then a.phys ||| bit p else a.phys &&& ~~~(bit p) }
  | .spill p | .spill128 p =>
    let m := 1 <<< p.toNat
    { a with stack := if on then a.stack ||| m else a.stack - (a.stack &&& m) }
  | .erased => a

private structure Colors where
  locs : Array RegLoc
  int : Bank := {}
  vec : Bank := {}
  gprs : Nat := 0
  simds : Nat := 0
  spills : Nat := 0
  wide : Nat := 0

private def Colors.mark (s : Colors) (l : RegLoc) (on : Bool) : Colors :=
  if l.isSimd then { s with vec := s.vec.mark l on }
  else { s with int := s.int.mark l on }

private structure Config where
  flow : FlowFlat
  types : Array ValTy
  cross : Array Bool
  gp : UInt32
  fp : UInt32
  saved : UInt32
  cold : Array Bool := #[]

private def hint (vec : Bool) (pool : UInt32) (l : RegLoc) : UInt32 :=
  if vec != l.isSimd then 0 else match l with
    | .physGpr p | .physSimd p => pool &&& bit p
    | _ => 0

private def paint (cfg : Config) (s : Colors) (r : VReg) (reuse : RegLoc) : Colors :=
  let i := r.toNat
  let ty := cfg.types[i]?.getD .tok
  if ty == .tok || ty == .shapeGuard || i >= s.locs.size then s else
  let vec := ty == .v128 || ty == .f32 || ty == .f64
  let bank := if vec then s.vec else s.int
  let avail := if !vec && cfg.cold[i]?.getD false then 0 else
    (if vec then cfg.fp else cfg.gp) &&& ~~~bank.phys
  let loc := if avail == 0 then
      -- Lowest clear bit, also for frames larger than 32 slots.
      let slot := ((bank.stack + 1) ^^^ bank.stack).log2.toUInt16
      if vec then RegLoc.spill128 slot else .spill slot
    else
      let pref := if vec then avail else
        avail &&& (if cfg.cross[i]! then cfg.saved else ~~~cfg.saved)
      let pool := if pref == 0 then avail else pref
      let bias := cfg.flow.partners[i]!.foldl (init := 0) fun a y =>
        a ||| hint vec pool s.locs[y.toNat]!
      let dying := hint vec pool reuse
      let p := ctz (if bias != 0 then bias else if dying != 0 then dying else pool)
      if vec then RegLoc.physSimd p else .physGpr p
  let s := { s with locs := s.locs.set! i loc }
  let s := match loc with
    | .physGpr p => { s with gprs := max s.gprs (p.toNat+1) }
    | .physSimd p => { s with simds := max s.simds (p.toNat+1) }
    | .spill p => { s with spills := max s.spills (p.toNat+1) }
    | .spill128 p => { s with wide := max s.wide (p.toNat+1) }
    | .erased => s
  s.mark loc true

-- The last local read of a register owns its kill, unless the value
-- leaves the block. Operand offsets are unique across all blocks, even
-- when dominator order differs from layout order. Zero means unseen.
private def markReads {width : Nat} (a : Operands) (out : Sinter.Refine.BitSet width) (pc : Nat)
    (last : Array Nat) : Array Nat := Id.run do
  let mut last := last
  for i in [a.reads pc:a.writes pc] do
    let r := a.regs[i]!
    if h : r.toNat < last.size then
      if !out.mem r then last := last.set r.toNat (i+1)
  return last

private def lastReads (flow : FlowFlat) (b : Nat) (last : Array Nat) : Array Nat := Id.run do
  let a := flow.operands
  let out := flow.liveOut b
  let mut last := last
  for pc in [a.blocks[b]!:a.blocks[b+1]!] do last := markReads a out pc last
  return last

private def freePartner (cfg : Config) (s : Colors) (r : VReg) : Bool := Id.run do
  for x in cfg.flow.partners[r.toNat]?.getD #[] do
    let l := s.locs[x.toNat]!
    if hint l.isSimd (~~~(if l.isSimd then s.vec.phys else s.int.phys)) l != 0 then return true
  return false

-- Entry writes are simultaneous. The emitters skip unused formals.
-- Take free partner colors first and break ties in reverse ABI order.
private def paintParams (cfg : Config) (b : Nat) (last : Array Nat)
    (s : Colors) (later : Array VReg) : Colors × Array VReg := Id.run do
  let params := cfg.flow.params[b]!
  let mut s := s
  let mut later := later
  for r in params do
    if !cfg.flow.used[r.toNat]?.getD false then continue
    if freePartner cfg s r then s := paint cfg s r .erased else later := later.push r
  for _ in [:later.size] do
    s := paint cfg s later.back! .erased
    later := later.pop
  let a := cfg.flow.operands
  let lo := a.reads a.blocks[b]!
  let hi := a.reads a.blocks[b+1]!
  let out := cfg.flow.liveOut b
  for r in params do
    if h : r.toNat < last.size then
      let endPos := last[r.toNat]
      if !(lo < endPos && endPos ≤ hi) && !out.mem r then
        s := s.mark s.locs[r.toNat]! false
  return (s,later)

private def paintSlot (cfg : Config) (last : Array Nat) (s : Colors)
    (pc : Nat) (sl : SinterSlot) : Colors := Id.run do
  let a := cfg.flow.operands
  let mut s := s
  let mut dying := RegLoc.erased
  let mut latest := 0
  -- Prefer the highest dying name. SSE scalar operations must instead
  -- reuse their left operand when possible, preserving NaN payload order.
  let left := match sl with | .fpSimd _ _ x .. => x | _ => noReg
  for i in [a.reads pc:a.writes pc] do
    let r := a.regs[i]!
    if h : r.toNat < last.size then
      if last[r.toNat] == i+1 then
        let l := s.locs[r.toNat]!
        s := s.mark l false
        let rank := if r == left then last.size else r.toNat
        if rank >= latest then
          latest := rank
          dying := l
  for i in [a.writes pc:a.reads (pc+1)] do
    let d := a.regs[i]!
    if cfg.flow.used[d.toNat]?.getD false then s := paint cfg s d dying
  return s

private def paintBody (cfg : Config) (b : Nat) (last : Array Nat) (s : Colors) : Colors := Id.run do
  let mut s := s
  let mut pc := cfg.flow.operands.blocks[b]!
  for sl in cfg.flow.bodies[b]! do
    s := paintSlot cfg last s pc sl
    pc := pc + 1
  return s

private structure Coloring where
  colors : Colors
  last : Array Nat
  later : Array VReg

private def paintBlock (cfg : Config) (work : Coloring) (id : UInt32) : Coloring :=
  let b := id.toNat
  let s := { work.colors with int := {}, vec := {} }
  let s := (cfg.flow.liveIn b).foldSetBits (fun a r => a.mark a.locs[r.toNat]! true) s
  let last := lastReads cfg.flow b work.last
  let (start,scratch) := paintParams cfg b last s work.later
  ⟨paintBody cfg b last start,last,scratch⟩

private def color (fn : SinterFunc) (tree : Tree) (cfg : Config) : Colors :=
  let nr := fn.numRegs.toNat
  let init : Coloring := ⟨{ locs := Array.replicate nr .erased },
    Array.replicate nr 0,Array.emptyWithCapacity (min nr 16)⟩
  (tree.order.foldl (paintBlock cfg) init).colors

-- Diagnostic and copy weights use the same depth convention as doctor.
def blockWeights (depth : Array Nat) : Array Nat := depth.map (fun d => 8 ^ d)

-- A permutation of whole colors preserves interference and coalescing. Rank
-- colors by the weighted number of calls they cross, not their first use in
-- dominator order. Equal costs leave the original ABI preferences intact.
private def preferSaved (c : Colors) (saved : List UInt8) (freq : Array Nat) : Colors := Id.run do
  let mut costs := Array.replicate c.gprs 0
  for l in c.locs, i in [:c.locs.size] do
    if let .physGpr p := l then costs := costs.modify p.toNat (· + freq[i]!)
  let pool := (List.range c.gprs).map Nat.toUInt8
  let safe := List.MergeSort.Internal.mergeSortTR₂ (pool.filter saved.contains) fun x y => costs[x.toNat]! <= costs[y.toNat]!
  let temp := List.MergeSort.Internal.mergeSortTR₂ (pool.filter fun p => !saved.contains p) fun x y => costs[x.toNat]! >= costs[y.toNat]!
  let mut perm := pool.toArray
  let mut changed := false
  for (x,y) in safe.zip temp do
    if costs[x.toNat]! >= costs[y.toNat]! then break
    changed := true
    perm := (perm.set! x.toNat y).set! y.toNat x
  if !changed then return c
  return { c with locs := c.locs.map fun
    | .physGpr p => .physGpr perm[p.toNat]!
    | l => l }

-- Under sustained pressure, keeping a long-lived value resident can
-- displace many short-lived operands. Try spilling the least frequently
-- accessed value per occupied instruction at each pressure peak. Recolor
-- from scratch so changing an earlier decision cannot invalidate a sibling.
private structure Pressure where
  refs : Array Nat
  spans : Array Nat
  peaks : Array (Array VReg) := #[]

private def liveBefore (fn : SinterFunc) (a : Operands) (pc : Nat)
    (live : Array VReg) : Array VReg := Id.run do
  let mut live := live
  for i in [a.writes pc:a.reads (pc+1)] do live := live.erase a.regs[i]!
  for i in [a.reads pc:a.writes pc] do
    let r := a.regs[i]!
    if Sinter.Opt.Min.gpr fn r && !live.contains r then live := live.push r
  return live

private def countPeak (p : Pressure) (live : Array VReg) (weight : Nat) : Pressure := Id.run do
  -- Weight the capacity freed as well as the uses lost. An outer
  -- value occupying a register throughout a hot loop can displace
  -- many more reads than one spanning an equally long exit path.
  let mut spans := p.spans
  for r in live do spans := spans.set! r.toNat (spans[r.toNat]! + weight)
  return { p with spans, peaks := p.peaks.push live }

private def countBlock (fn : SinterFunc) (flow : FlowFlat) (ng weight b : Nat)
    (p : Pressure) : Pressure := Id.run do
  let a := flow.operands
  let start := a.blocks[b]!
  let stop := a.blocks[b+1]!
  let mut refs := p.refs
  -- A spilled block argument also needs a write on entry. Charge it
  -- at the header frequency, including updates on loop back edges.
  for x in flow.params[b]! do
    if h : x.toNat < refs.size then refs := refs.set x.toNat (refs[x.toNat] + weight)
  for i in [a.reads start:a.reads stop] do
    let r := a.regs[i]!.toNat
    if h : r < refs.size then refs := refs.set r (refs[r] + weight)
  let mut p := { p with refs }
  let mut live := (flow.liveOut b).foldSetBits
    (fun a r => if Sinter.Opt.Min.gpr fn r then a.push r else a) #[]
  for j in [:stop-start] do
    live := liveBefore fn a (stop-1-j) live
    if live.size > ng then p := countPeak p live weight
  return p

private def spillPeak (refs spans : Array Nat) (ng : Nat) (cold : Array Bool)
    (peak : Array VReg) : Array Bool := Id.run do
  let mut cold := cold
  let mut active := peak.filter fun r => !cold[r.toNat]!
  for _ in [:active.size - ng] do
    -- Newest first on ties, without reversing a snapshot per slot.
    let victim := active.foldr (init := active.back?.getD noReg) fun y x =>
      if refs[x.toNat]! * spans[y.toNat]! <= refs[y.toNat]! * spans[x.toNat]! then x else y
    cold := cold.set! victim.toNat true
    active := active.erase victim
  return cold

private def pressure (fn : SinterFunc) (flow : FlowFlat) (ng : Nat)
    (weights : Array Nat) : Pressure := Id.run do
  let nr := fn.numRegs.toNat
  let mut p : Pressure := { refs := Array.replicate nr 0, spans := Array.replicate nr 0 }
  for b in [:flow.bodies.size] do p := countBlock fn flow ng weights[b]! b p
  return p

private def Pressure.homes (p : Pressure) (ng : Nat) (refs : Array Nat) : Array Bool :=
  p.peaks.foldr (fun peak cold => spillPeak refs p.spans ng cold peak) (Array.replicate refs.size false)

-- A volatile color incurs both a save and a reload at each live-through
-- call. Estimate the *additional* traffic of evicting that value. The
-- following recoloring may move other values between banks, so accept
-- the trial only after computing the cost of its actual assignments.
private def volatileCost (saved : List UInt8) (freq : Array Nat) (i : Nat) : RegLoc → Nat
  | .physGpr p => if saved.contains p then 0 else 2 * freq[i]!
  | _ => 0

private def evictionCosts (refs freq : Array Nat) (saved : List UInt8) (c : Colors) :
    Array Nat := Id.run do
  let mut costs := refs
  for l in c.locs, i in [:c.locs.size] do
    let credit := volatileCost saved freq i l
    if credit != 0 then costs := costs.set! i (refs[i]! - credit)
  return costs

-- A stack home carries a static charge below the cost of one inner
-- loop reference. Include it both when packing and when comparing trials.
private def homeCost : Nat := 8

-- Reuse the weighted read/write histogram across coloring trials.
private def traffic (refs freq : Array Nat) (saved : List UInt8) (c : Colors) :
    Nat × Nat := Id.run do
  let mut cost := 0
  let mut count := 0
  for l in c.locs, i in [:c.locs.size] do
    match l with
    | .spill _ | .spill128 _ =>
      cost := cost + refs[i]! + homeCost
      count := count + 1
    | _ => cost := cost + volatileCost saved freq i l
  return (cost,count)

/-! Tree traversal, coalescing and loop costs determine preferences. Allocate
from those preferences using simultaneous live ranges as constraints. A phase
is shared by all its registers, so the index needs one link per live value
instead of a quadratic list of interference edges. -/
namespace Homes
open Sinter.Cert Sinter.Ir.Liveness

abbrev Phases := List (List VReg)
abbrev Index := Array Phases

def collect (fn : SinterFunc) (acc : List VReg × Phases) (sl : SinterSlot) :=
  let defs := slotDefs sl
  let before := joinRegs (acc.1.filter fun r => !defs.contains r) (slotUses fn sl)
  (before, before :: joinRegs acc.1 defs :: acc.2)

def phases (fn : SinterFunc) (ins : List RegSet) (b : Liveness.Flow) : Phases :=
  let (entry, ps) := b.slots.reverse.foldl (collect fn) (liveOut ins b, [])
  joinRegs entry b.params :: ps

def link (a : Index) (rs : List VReg) : Index :=
  rs.foldl (fun t r => t.modify r.toNat (rs :: ·)) a

def index (n : Nat) (ps : Phases) : Index :=
  ps.foldl link (Array.replicate n [])

-- A phase whose preferences occupy distinct bits cannot constrain
-- priority. Larger banks may collide modulo 64. Such rows still use
-- the exact index, so the bit assignment need not be injective.
@[inline] def colorBit (l : RegLoc) : UInt64 :=
  let n : UInt64 := match l with
    | .physGpr i => i.toUInt64
    | .physSimd i => 16 + i.toUInt64
    | .spill i => 32 + i.toUInt64
    | .spill128 i => 56 + i.toUInt64
    | .erased => 63
  1 <<< n

def distinctBits (prefs : Array RegLoc) : List VReg → UInt64 → Bool
  | [], _ => true
  | r :: rs, seen =>
    let next := seen ||| colorBit (prefs[r.toNat]?.getD .erased)
    next != seen && distinctBits prefs rs next

/-- A collision in the 64-bit summary used to make every register
scan the entire row. Split wide rows by low bits of the preference.
Equal preferences always follow the same branch. The final comparison
in priority still uses the complete location, including the bank. -/
@[inline] def laneBit (n : Nat) (l : RegLoc) : Bool :=
  let i := match l with
    | .physGpr i | .physSimd i => i.toUInt16
    | .spill i | .spill128 i => i
    | .erased => 0
  (i &&& (1 <<< n.toUInt16)) != 0

def splitPeers (prefs : Array RegLoc) : Nat → List VReg → Phases
  | 0, rs => [rs]
  | k+1, rs =>
    if rs.length ≤ 8 then [rs] else
    let halves := rs.partition fun r => laneBit k (prefs[r.toNat]?.getD .erased)
    splitPeers prefs k halves.1 ++ splitPeers prefs k halves.2

def conflicts (prefs : Array RegLoc) (ps : Phases) : Phases :=
  ps.flatMap fun rs => if distinctBits prefs rs 0 then [] else splitPeers prefs 5 rs

def vector (t : ValTy) := t == .f32 || t == .f64 || t == .v128

/-- The upper part of each stack bank is reserved for unshared homes.
If the combined ranges would overflow, use only unshared stack slots. -/
def base (n k : UInt16) : Nat :=
  if k.toNat + n.toNat < 65536 then k.toNat else 0

def cap (n : Nat) (k : UInt8) : UInt8 := if k.toNat ≤ n then k else 0

-- The operand list may be much longer than the register file. Fold
-- into the same width-indexed mask used by the structural checker.
-- This also keeps concrete allocation witnesses reducible in the kernel.
private def usedMask (n : UInt16) (xs : List VReg) :=
  xs.foldr (fun r row => WfFast.insert row r) (WfFast.empty ((n.toNat + 63) / 64))

private theorem has_usedMask (n : UInt16) (xs : List VReg) :
    WfFast.has (usedMask n xs) = xs.contains := by
  rw [← WfFast.has_bits ((n.toNat + 63) / 64)]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [usedMask,List.foldr_cons,← usedMask,ih,WfFast.bits]

structure Pool where
  n : UInt16
  gp : UInt8
  fp : UInt8
  stack : UInt16
  wide : UInt16
  prefs : Array RegLoc
  uses : List VReg
  used : Thunk (WfFast.RegMask ((n.toNat + 63) / 64))
  used_eq : WfFast.has used.get = uses.contains
  groups : Index

def pref (p : Pool) (r : VReg) := p.prefs[r.toNat]?.getD .erased

def inPool (p : Pool) : RegLoc → Bool
  | .physGpr i => i < p.gp
  | .physSimd i => i < p.fp
  | .spill i => i.toNat < base p.n p.stack
  | .spill128 i => i.toNat < base p.n p.wide
  | .erased => false

def priority (p : Pool) (r : VReg) : Bool :=
  (p.groups[r.toNat]?.getD []).all fun rs =>
    rs.all fun s => r ≤ s || pref p r != pref p s

def home (p : Pool) (r : VReg) (ty : ValTy) : RegLoc :=
  let l := pref p r
  if ty == .tok || ty == .shapeGuard || (l == .erased && !WfFast.has p.used.get r) then .erased
  else if inPool p l && l.isSimd == vector ty && priority p r then l
  else if vector ty then .spill128 (base p.n p.wide + r.toNat).toUInt16
  else .spill (base p.n p.stack + r.toNat).toUInt16

def loc (fn : SinterFunc) (p : Pool) (r : VReg) :=
  home p r (fn.regTypes[r.toNat]?.getD .tok)

def slotEnd (wide : Bool) : RegLoc → Nat
  | .spill i => if wide then 0 else i.toNat+1
  | .spill128 i => if wide then i.toNat+1 else 0
  | _ => 0

def extent (wide : Bool) (ls : List RegLoc) : UInt16 :=
  (ls.foldl (fun k l => max k (slotEnd wide l)) 0).toUInt16

def plan (fn : SinterFunc) (obs : List Obs) (p : Pool) : AllocPlan :=
  let xs := (List.range fn.numRegs.toNat).map fun i => loc fn p i.toUInt16
  let a := xs.toArray
  let rows := obs.map fun (id,b,pc,rs) =>
    (id,b,pc,rs.map fun r => (r,a[r.toNat]?.getD .erased))
  ⟨p.gp,p.fp,extent false xs,extent true xs,a,rows⟩

def poolFrom (fn : SinterFunc) (solution : Liveness.Solution) (slots : Option (List SinterSlot))
    (ng nv : Nat) (g v : UInt8) (k w : UInt16)
    (prefs : Array RegLoc) : Pool :=
  let ps := solution.blocks.flatMap (phases fn (solution.ins.getD []))
  -- Only an erased preference needs this observation. Index all uses at
  -- the first such request instead of rescanning each operand per register.
  let uses := (slots.getD []).flatMap (slotUses fn)
  ⟨fn.numRegs, cap ng g, cap nv v, k, w, prefs, uses,
    Thunk.mk (fun _ => usedMask fn.numRegs uses), has_usedMask fn.numRegs uses,
    index fn.numRegs.toNat (conflicts prefs ps)⟩

def pool (fn : SinterFunc) :=
  poolFrom fn (solveSlices fn (fn.blockSlices.getD #[])) fn.decodeAllSlots

end Homes

-- The first pass can see only partners already visited in dominator
-- order. Revisit the other direction too, including latch to header and
-- late predecessor to join. Charge lost copies, not just the one won.
private def copyCost (flow : FlowFlat) (weights freq : Array Nat) (saved : List UInt8)
    (ls : Array RegLoc) (i : Nat) (l : RegLoc) : Nat := Id.run do
  let mut cost := volatileCost saved freq i l
  let weight := weights[flow.defs[i]!.toNat]?.getD 1
  for r in flow.partners[i]! do
    if ls[r.toNat]! != l then
      cost := cost + min weight (weights[flow.defs[r.toNat]!.toNat]?.getD 1)
  return cost

private def coalesce (flow : FlowFlat) (depth : Thunk Sinter.Opt.Min.Loops)
    (freq : Array Nat) (saved : List UInt8) (c : Colors) : Colors := Id.run do
  let mut pending := #[]
  let mut wanted := Array.replicate c.locs.size false
  for ps in flow.partners, i in [:flow.partners.size] do
    if ps.isEmpty then continue
    let a := c.locs[i]!
    if hint a.isSimd 0xffffffff a == 0 then continue
    if ps.any (fun y =>
        let b := c.locs[y.toNat]!
        a != b && hint a.isSimd 0xffffffff b != 0) then
      pending := pending.push i
      wanted := wanted.set! i true
  if pending.isEmpty then return c
  let edges := Sinter.Opt.Min.copyInterference flow wanted
  let weights := blockWeights depth.get.depth
  let mut ls := c.locs
  for i in pending do
    let old := ls[i]!
    let mut best := old
    let mut cost := copyCost flow weights freq saved ls i old
    for r in flow.partners[i]! do
      let new := ls[r.toNat]!
      if new == old || hint old.isSimd 0xffffffff new == 0 then continue
      if edges[i]!.any (fun y => ls[y.toNat]! == new) then continue
      let alt := copyCost flow weights freq saved ls i new
      if alt < cost then
        cost := alt
        best := new
    if best != old then ls := ls.set! i best
  return {c with locs := ls}

-- A call block on just one side of a fork may return to the same
-- loop as the bypass. Count its saves at the enclosing frequency.
-- Keep full weight for the header and for a mandatory call on a latch.
private def callWeight (f : FlowFlat) (ls : Sinter.Opt.Min.Loops)
    (weights : Array Nat) (b : Nat) : Nat :=
  let w := weights[b]!
  if w == 1 || ls.heads[b]! then w else
  match f.pred[b]!,f.succ[b]! with
  | [p],[join] =>
    if f.succ[p]!.contains join then w / 10 else w
  | _,_ => w

private def preferences (fn : SinterFunc) (flow : FlowFlat) (pts : Points) (ng nv : Nat)
    (saved : List UInt8) : Colors := Id.run do
  let sched := pts.schedule.get
  let mut cross := Array.replicate fn.numRegs.toNat false
  for (_,rs) in pts.calls do
    for r in rs do
      if r.toNat < cross.size then cross := cross.set! r.toNat true
  let mask := saved.foldl (fun a p => if p < 32 then a ||| bit p else a) 0
  let cfg : Config := ⟨flow,fn.regTypes,cross,full ng,full nv,mask,#[]⟩
  let mut c := color fn sched.tree cfg
  let mut freq := Array.replicate fn.numRegs.toNat 0
  if ng > 0 && (c.spills != 0 || !pts.calls.isEmpty) then
    let ls := sched.loops.get
    let weights := ls.depth.map (fun d => 10 ^ d)
    if !pts.calls.isEmpty then
      let mut sites := Array.replicate fn.numRegs.toNat 0
      for body in flow.bodies, b in [:flow.bodies.size] do
        for sl in body do
          if let .call _ _ tok .. := sl then
            sites := sites.setIfInBounds tok.toNat (callWeight flow ls weights b)
      for (tok,rs) in pts.calls do
        for r in rs do freq := freq.modify r.toNat (· + sites[tok.toNat]?.getD 0)
      if pts.calls.length > 1 then c := preferSaved c saved freq
    if c.spills != 0 then
      let p := pressure fn flow ng weights
      let density := p.homes ng p.refs
      let packed := Sinter.Opt.Min.pressureHomes p.peaks ng p.refs homeCost
      let mut trials := if packed == density then [density] else [density,packed]
      if !pts.calls.isEmpty then
        let net := evictionCosts p.refs freq saved c
        if net != p.refs then
          let adjusted := p.homes ng net
          if !trials.contains adjusted then trials := trials ++ [adjusted]
      let mut best := traffic p.refs freq saved c
      for homes in trials do
        let trial := preferSaved (color fn sched.tree {cfg with cold := homes}) saved freq
        let cost := traffic p.refs freq saved trial
        if cost.1 < best.1 || (cost.1 == best.1 && cost.2 < best.2) then
          c := trial
          best := cost
  return coalesce flow sched.loops freq saved c

def allocateFrom (fn : SinterFunc) (solution : Liveness.Solution) (slots : Option (List SinterSlot))
    (flow : FlowFlat) (pts : Points) (ng nv : Nat)
    (saved : List UInt8) : AllocPlan :=
  let c := preferences fn flow pts ng nv saved
  Homes.plan fn pts.obs (Homes.poolFrom fn solution slots ng nv c.gprs.toUInt8 c.simds.toUInt8
    c.spills.toUInt16 c.wide.toUInt16 c.locs)

def allocateWith (fn : SinterFunc) :=
  allocateFrom fn (Liveness.solveSlices fn (fn.blockSlices.getD #[])) fn.decodeAllSlots

def allocate (fn : SinterFunc) (ng nv : Nat) (saved : List UInt8) : AllocPlan :=
  let flow := analyze fn
  allocateWith fn flow (points fn flow) ng nv saved

end TreeScan

/-- Shared by both targets. Block arrays borrow slots from the same decode
used to compute the dominance tree, fusion candidates and live sets. -/
structure DecodedFunc where
  blocks : Array (Array SinterSlot)
  flow : TreeScan.FlowFlat
  points : TreeScan.Points
  callLiveByTok : TreeScan.RegRows
  usesTable : Bool
  hasCalls : Bool

def callLiveTable (fn : SinterFunc) := indexCallLive fn.numRegs.toNat (TreeScan.points fn (TreeScan.analyze fn)).calls

/-- Untrusted data is decoded once. Both validation and replay read the
    original unsliced stream as well as individual block windows. -/
structure ReplayData where
  slots : Option (List SinterSlot)
  slices : Option (Array (List SinterSlot))
  analysis : Thunk (TreeScan.FlowFlat × TreeScan.Points) × Thunk Liveness.Solution
  table : Bool
  calls : Bool

def ReplayData.flow (d : ReplayData) := d.analysis.1.get.1
def ReplayData.points (d : ReplayData) := d.analysis.1.get.2
def ReplayData.solution (d : ReplayData) := d.analysis.2.get

def replayData (fn : SinterFunc) : ReplayData :=
  let slots := fn.decodeAllSlots
  let slices := fn.slicesFrom slots
  -- Defer the live-set walk until after the structural checks have passed.
  let analysis := Thunk.mk fun _ =>
    let flow := TreeScan.analyzeWithSlices fn (slices.getD (Array.replicate fn.blocks.size []))
    (flow, TreeScan.points fn flow)
  -- Keep the solver independent of TreeScan. Only force either result
  -- after structural validation reaches it, then share it with allocation.
  let solve := Thunk.mk fun _ => Liveness.solveSlices fn (slices.getD #[])
  ⟨slots, slices, (analysis, solve), (slots.getD []).any slotUsesTable,
    (slots.getD []).any fun | .call .. => true | _ => false⟩

def ReplayData.allocate (d : ReplayData) (fn : SinterFunc) :=
  TreeScan.allocateFrom fn d.solution d.slots d.flow d.points

theorem replay_allocate_eq (fn : SinterFunc) :
    (replayData fn).allocate fn = TreeScan.allocate fn := rfl

def ReplayData.native (d : ReplayData) : Option DecodedFunc := do
  let slots ← d.slots
  guard (slots.all slotSupportedNative)
  let blocks ← d.slices
  return ⟨(blocks.toList.map List.toArray).toArray, d.flow, d.points,
    indexCallLive d.flow.used.size d.points.calls, d.table, d.calls⟩

def decodeNative (fn : SinterFunc) : Option DecodedFunc := (replayData fn).native

/-- The proof ties every cached row to its input function, independently
    of the native witness. It is erased from the executable. -/
structure ModuleReplay (m : SinterModule) where
  rows : Array (SinterFunc × ReplayData)
  valid : rows = m.funcs.map (fun f => (f, replayData f))
  certified : Nat
  prefixWf : (m.funcs.toList.take certified).all (checkFuncWf m.funcs) = true

def prepareReplay (m : SinterModule) : ModuleReplay m :=
  ⟨m.funcs.map (fun f => (f, replayData f)), rfl, 0, by simp⟩

namespace ModuleReplay
variable {m : SinterModule}

/-- Keep the emitter's row lazy until the structural guards and the
    independent liveness solver have succeeded. The row must belong to
    this exact input function, a fact discharged by ModuleReplay.valid. -/
def verifyRow (mods : Array SinterFunc) (f : SinterFunc) (d : ReplayData) : Bool :=
  WfFast.checkSlicesUsing (fun i => mods[i]?) f (f.opsSlab.size == 16 * f.numOps.toNat)
    d.slices fun _ => Liveness.checkSolution f d.solution d.slots d.calls (fun _ => d.points.calls)

theorem verifyRow_eq (mods : Array SinterFunc) (f : SinterFunc) :
    verifyRow mods f (replayData f) = WfFast.replay mods f (replayData f).slices := by
  simp only [verifyRow,WfFast.replay,WfFast.checkSlicesAt,WfFast.checkSlicesUsing,replayData,
    ReplayData.points,ReplayData.solution]
  cases h : f.slicesFrom f.decodeAllSlots with
  | none => rfl
  | some ss =>
    simp only [Option.getD_some]
    rw [← Liveness.validateReplay_eq f ss]
    rfl

-- Share the module table across all checks of the uncached suffix.
def wf (c : ModuleReplay m) : Bool :=
  m.entryFunc.toNat < m.funcs.size &&
    (c.rows.toList.drop c.certified).all fun (f,d) =>
      verifyRow m.funcs f d

theorem wf_eq (c : ModuleReplay m) : c.wf = checkModuleWf m := by
  have e := c.prefixWf
  simp only [wf,checkModuleWf]
  conv => rhs; arg 2; arg 1; rw [← List.take_append_drop c.certified m.funcs.toList]
  rw [List.all_append,e,Bool.true_and]
  simp only [c.valid,Array.toList_map,← List.map_drop,List.all_map,Function.comp_def,
    verifyRow_eq, ← WfFast.checkFuncSlices_eq_replay]
  rfl

def native (c : ModuleReplay m) : Option (Array DecodedFunc) :=
  c.rows.mapM fun row => row.2.native

theorem native_eq (c : ModuleReplay m) : c.native = m.funcs.mapM decodeNative := by
  simp only [native, c.valid, Array.mapM_map, Function.comp_def]
  rfl

def fetch (c : ModuleReplay m) (i : Nat) (f : SinterFunc) : ReplayData :=
  match c.rows[i]? with
  | some row => row.2
  | none => replayData f

theorem fetch_eq (c : ModuleReplay m) {i : Nat} {f : SinterFunc}
    (h : m.funcs[i]? = some f) : c.fetch i f = replayData f := by
  simp only [fetch, c.valid, Array.getElem?_map, h, Option.map_some]

end ModuleReplay

structure PreparedFunc extends DecodedFunc where
  plan : AllocPlan
  info : BranchInfo
  setup : Encoding
  teardown : Encoding

/-- Live points are already in program order. Consume one row per point. -/
def recordObservation (buf : CodeBuf) (id : UInt32) (bi pc : Nat)
    (live : List (VReg × RegLoc)) (physical : RegLoc → PhysLoc) : CodeBuf :=
  let row : ObserveEntry := ⟨id, bi.toUInt16, pc.toUInt32, buf.size.toUInt32,
    (live.map fun (r,loc) => (r,physical loc)).toArray⟩
  { buf with obs := buf.obs.push row }

/-- Compatibility entry point for native emitters and existing certificates. -/
def linearScanAlloc (fn : SinterFunc) (numPhysGprs : Nat) (numPhysSimds : Nat := 12)
    (calleeSavedGprs : List UInt8 := defaultCalleeSavedGprs numPhysGprs) : AllocPlan :=
  TreeScan.allocate fn numPhysGprs numPhysSimds calleeSavedGprs

/-! ## Canonical State Recovery from Physical Registers & Stack Spills at `ObservePt` -/

/-- Read a `RegLoc` from a physical host state `(readPhysGpr, readSpillSlot)`. -/
def readRegLoc (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : RegLoc → UInt64
  | .physGpr p  => readGpr p
  | .physSimd p => readGpr (128 + p)
  | .spill s    => readSpill s
  | .spill128 s => readSpill (32768 + s)
  | .erased     => 0

/-- Reconstruct canonical `SinterSSA` live register valuation at an `ObservePt` from its side-table
    (both as a direct lookup `recoverObserveReg?` and a dense `Array UInt64` `recoverObserveState`). -/
def recoverObserveReg? (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) (r : VReg) : Option UInt64 :=
  match liveMap.find? (fun p => p.1 == r) with
  | some (_, loc) => some (readRegLoc readGpr readSpill loc)
  | none          => none

def recoverObserveState (numRegs : Nat) (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : Array UInt64 :=
  (List.range numRegs).foldl (init := Array.empty) fun acc ri =>
    acc.push ((recoverObserveReg? liveMap readGpr readSpill ri.toUInt16).getD 0)

/-- **Observation Side-Table Recovery Theorem**:
    Whenever `(r, loc) ∈ liveMap` (with distinct register keys in `liveMap`) and the physical host
    state `(readGpr, readSpill)` holds `canonVal r` at `loc`, `recoverObserveReg?` recovers the
    exact canonical value `some (canonVal r)` for every live SSA variable `r`! -/
theorem recoverObserveReg?_eq (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64)
    (canonVal : VReg → UInt64)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGpr readSpill loc = canonVal r) :
    ∀ r loc, (r, loc) ∈ liveMap →
      recoverObserveReg? liveMap readGpr readSpill r = some (canonVal r) := by
  induction liveMap with
  | nil =>
    intro _ _ hmem
    nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨rk, lk⟩
    rcases List.nodup_cons.mp hnodup with ⟨hnotIn, hndTl⟩
    intro r loc hmem
    unfold recoverObserveReg?
    simp only [List.find?_cons]
    by_cases heq : rk == r
    · simp only [heq]
      have hr : rk = r := beq_iff_eq.mp heq
      subst hr
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact congrArg some (hmatch rk lk (.head _))
      · exfalso
        have hmemFst : rk ∈ tl.map Prod.fst := by
          simpa using List.mem_map_of_mem (f := Prod.fst) htl
        exact hnotIn hmemFst
    · simp only [heq]
      rcases List.mem_cons.mp hmem with hhd | htl
      · injection hhd with hr _
        subst hr
        simp at heq
      · exact ih hndTl (fun r' l' hm' => hmatch r' l' (.tail _ hm')) r loc htl

/-! ## Coalescing & Call-Crossing Allocation Witnesses -/

/-- Sample function with a short leaf value (`r0`, dies at `.call`) and a call-crossing
    value (`r1`, live across `.call`), plus a dying `.mov` (`r3 → r4`) that coalesces. -/
def sampleCallAndMovFunc : SinterFunc :=
  SinterFunc.ofSlots "call_and_mov" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.aluImm .add64 3 0 7,
      .mov .i64 4 3,
      .call .i64 5 6 0 2 1 2,
      .alu .add64 7 5 1,
      .ret .i64 7 6]
    #[0, 1, 4]

/-- Two-parameter countdown loop where exit block precedes loop body so both loop-carried
    parameters `(i, acc)` coalesce across the back-edge with zero parallel moves. -/
def sampleCoalesceLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "coalesce_loop" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64, .tok, .i64, .tok, .tok, .i64, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 2, endOp := 5, paramsOff := 3, paramsCnt := 2, tokParam := 5 },
      { startOp := 5, endOp := 6, paramsOff := 5, paramsCnt := 0, tokParam := 7 },
      { startOp := 6, endOp := 9, paramsOff := 5, paramsCnt := 0, tokParam := 8 }]
    #[.const64 .i64 2 0,
      .br 1 1 2 1,
      .observePt 1 5,
      .cmp .eq false 6 3 2,
      .brCond 6 2 5 0 3 5 0 5,
      .ret .i64 4 7,
      .alu .add64 9 4 3,
      .aluImm .sub64 10 3 1,
      .br 1 5 2 8]
    #[0, 0, 2, 3, 4, 10, 9]

set_option maxRecDepth 32768 in
/-- Coalescing witness:
    1. In `sampleLoopFunc`, entry param `3 → 5` and back-edge index `13 → 4` coalesce.
    2. In `sampleCoalesceLoopFunc`, BOTH loop back-edge arguments `(10 → 3, 9 → 4)` coalesce
       to `scheduleParallelMoves = []` (`0`-byte back-edge parallel moves on both x64 & ARM64!).
    3. In `sampleCallAndMovFunc`, dying `.mov` (`3 → 4`) coalesces to the same GPR (`0` bytes!). -/
theorem regalloc_coalesces_mov_and_loop_backedge :
    let pLoopX := linearScanAlloc sampleLoopFunc 10
    let pLoopA := linearScanAlloc sampleLoopFunc 16 16
    let pCoalX := linearScanAlloc sampleCoalesceLoopFunc 10
    let pCoalA := linearScanAlloc sampleCoalesceLoopFunc 16 16
    let pCallX := linearScanAlloc sampleCallAndMovFunc 10
    pLoopX.locOf 13 == pLoopX.locOf 4 &&
    pLoopX.locOf 3 == pLoopX.locOf 5 &&
    pLoopA.locOf 13 == pLoopA.locOf 4 &&
    pLoopA.locOf 3 == pLoopA.locOf 5 &&
    scheduleParallelMoves pCoalX pCoalX [10, 9] [3, 4] false == [] &&
    scheduleParallelMoves pCoalA pCoalA [10, 9] [3, 4] false == [] &&
    pCallX.locOf 4 == pCallX.locOf 3 := by decide +kernel

set_option maxRecDepth 32768 in
/-- Call-crossing witness: on both x86-64 (`0..3` callee-saved, `4..9` caller-saved) and ARM64
    (`12..15` callee-saved, `0..11` caller-saved), call-crossing `r1` gets a callee-saved GPR
    while non-call-crossing `r0` gets a caller-saved GPR! -/
theorem regalloc_prefers_callee_saved_across_call :
    let pX := linearScanAlloc sampleCallAndMovFunc 10
    let pA := linearScanAlloc sampleCallAndMovFunc 16 16
    (match pX.locOf 1, pX.locOf 0 with
     | .physGpr c, .physGpr l => c < 4 && 4 ≤ l
     | _, _ => false) &&
    (match pA.locOf 1, pA.locOf 0 with
     | .physGpr c, .physGpr l => 12 ≤ c && l < 12
     | _, _ => false) := by decide +kernel

-- A value used by the second call is not eligible, even if that value
-- survives both calls. An observation needs all canonical homes back.
set_option maxRecDepth 32768 in
theorem callCuts_barriers :
    let p : AllocPlan := {
      numPhysUsed := 6, numSpills := 0, liveAtObs := [],
      locs := #[.physGpr 4,.physGpr 5,.erased,.erased,.erased,.erased,.erased]}
    let a := SinterSlot.call .i64 3 4 0 0 0 2
    let b := SinterSlot.call .i64 5 6 0 0 0 4
    let live := indexCallLive 7 [(4,#[0,1]),(6,#[0,1])]
    let run := fun xs => CallCuts.plan sampleCallAndMovFunc #[xs] p [4,5] live
    let (cuts,inner) := run [a,b]
    cuts[4]!.save == [4,5] && cuts[6]!.reload == [4,5] &&
      inner[4]!.isEmpty && inner[6]!.isEmpty &&
      (run [a,.observePt 0 4,b]).1.isEmpty &&
      (run [a,.call .i64 5 6 0 0 2 4]).1.isEmpty := by decide +kernel

-- A dying source was originally given a volatile register, while
-- the result of the move needs a saved register. The backward pass
-- can change the source too. A later read of the source forbids this.
private def copyAcrossCall (arg : VReg) :=
  SinterFunc.ofSlots "copy_across_call" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok,.i64] #[⟨0,4,0,1,1⟩]
    #[.mov .i64 2 0, .call .i64 3 4 0 1 1 1, .alu .add64 5 2 3,
      .ret .i64 5 4] #[0,arg]

set_option maxRecDepth 32768 in
theorem coalesce_before_call :
    let dying := linearScanAlloc (copyAcrossCall 2) 10
    let live := linearScanAlloc (copyAcrossCall 0) 10
    dying.locOf 0 == dying.locOf 2 && dying.locOf 2 == .physGpr 0 &&
      live.locOf 0 != live.locOf 2 := by decide +kernel

end Sinter.Backend
