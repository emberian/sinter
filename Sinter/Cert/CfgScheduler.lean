/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc

/-!
# The parallel-copy algorithm

The allocator proves that its indexed implementation returns exactly
the list schedule used here (MoveQueue.schedule_eq). This proof needs
only RegAlloc, independently of either instruction set.

Reason at the allocator's physical-location level. A state contains the
values of all locations and one separate temporary. A blocked worklist
with distinct destinations must have a reader of every destination. A
temporary reader would make this impossible by counting. This establishes
that a save never overwrites a needed temporary and is followed by progress.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Sinter.Cert.Cfg.Scheduler
open Sinter.Ir Sinter.Backend

abbrev Pair := Option VReg × VReg
abbrev Work := List Pair

structure Storage (α : Type) where
  file : RegLoc → α
  tmp : α

variable {α : Type} (p q : AllocPlan)

def read (s : Storage α) : Option VReg → α
  | some a => s.file (p.locOf a)
  | none => s.tmp

def step (s : Storage α) : ParallelMove → Storage α
  | .save a => {s with tmp := s.file (p.locOf a)}
  | .copy a b => {s with file := fun r => if q.locOf b = r then s.file (p.locOf a) else s.file r}
  | .restore b => {s with file := fun r => if q.locOf b = r then s.tmp else s.file r}

def dst (x : Pair) := q.locOf x.2
def depends (x : Pair) (r : RegLoc) := x.1.any fun a => p.locOf a == r
def ready (l : Work) : Pair → Bool
  | (_,f) => !l.any fun (src,_) => src.any fun a => p.locOf a == q.locOf f

theorem ready_eq (l : Work) (x : Pair) :
    ready p q l x = !(l.any fun y => depends p y (dst q x)) := by
  cases x
  unfold ready
  congr 2

def redirect (a : VReg) : Pair → Pair
  | (src,f) => if src.any (fun v => p.locOf v == p.locOf a) then (none,f) else (src,f)
def action (x : Pair) : ParallelMove :=
  match x.1 with
  | some a => .copy a x.2
  | none => .restore x.2

def Complete (s t : Storage α) (l : Work) :=
  (∀ x ∈ l, t.file (dst q x) = read p s x.1) ∧
  (∀ r, r ∉ l.map (dst q) → t.file r = s.file r)

private theorem shorter (l : Work) (h : ∃ x ∈ l, x.1 = none) :
    (l.filterMap Prod.fst).length < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    cases hx : x.1 with
    | none =>
      simp only [List.filterMap_cons,hx,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filterMap_le Prod.fst xs)
    | some a =>
      obtain ⟨y,hy,he⟩ := h
      have hm : y ∈ xs := (List.mem_cons.mp hy).resolve_left (by rintro rfl; rw [he] at hx; contradiction)
      simpa [List.filterMap_cons,hx] using ih ⟨_,hm,he⟩

private theorem blocked {l : Work} (un : (l.map (dst q)).Nodup)
    (h : l.find? (ready p q l) = none) : ∀ x ∈ l, x.1 ≠ none := by
  have sub : l.map (dst q) ⊆ (l.filterMap Prod.fst).map p.locOf := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have a := List.find?_eq_none.mp h x hx
    simp only [ready_eq,Bool.not_eq_true',Bool.not_eq_false] at a
    obtain ⟨y,hy,dep⟩ := List.any_eq_true.mp a
    cases he : y.1 with
    | none => simp [depends,he] at dep
    | some v =>
      refine List.mem_map.mpr ⟨v,List.mem_filterMap.mpr ⟨y,hy,he⟩,?_⟩
      simpa [depends,he] using dep
  intro x hx hn
  have le := un.length_le_of_subset sub
  simp only [List.length_map] at le
  exact Nat.not_lt_of_ge le (shorter l ⟨x,hx,hn⟩)

private theorem clean {l : Work} {x : Pair} (u : (l.map (dst q)).Nodup) (hx : x ∈ l) :
    dst q x ∉ (l.erase x).map (dst q) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨na,ul⟩ := List.nodup_cons.mp u
    by_cases ha : a = x
    · subst a; rw [List.erase_cons_head]; exact na
    have mem := (List.mem_cons.mp hx).resolve_left (Ne.symm ha)
    rw [List.erase_cons_tail (by simp [ha]),List.map_cons,List.mem_cons]
    exact fun h => h.elim (fun eq => na (eq ▸ List.mem_map_of_mem mem)) (ih ul mem)

private theorem perform (s : Storage α) (x : Pair) (r : RegLoc) :
    (step p q s (action x)).file r = if dst q x = r then read p s x.1 else s.file r := by
  obtain ⟨a,b⟩ := x
  cases a <;> rfl

private theorem safe {l : Work} {x : Pair} (s : Storage α)
    (hx : ready p q l x = true) (y : Pair) (hy : y ∈ l) :
    read p (step p q s (action x)) y.1 = read p s y.1 := by
  cases he : y.1 with
  | none =>
    obtain ⟨a,b⟩ := x
    cases a <;> rfl
  | some v =>
    have ne : dst q x ≠ p.locOf v := by
      intro eq
      have dep : l.any (fun y => depends p y (dst q x)) = true :=
        List.any_eq_true.mpr ⟨y,hy,by simp [depends,he,eq]⟩
      simp [ready_eq,dep] at hx
    rw [read,perform,ite_eq_right ne,read]

private theorem redirect_dst (a : VReg) (l : Work) :
    (l.map (redirect p a)).map (dst q) = l.map (dst q) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  cases x
  simp only [Function.comp,redirect]
  split <;> rfl

private theorem redirect_src (a : VReg) (s : Storage α) (x : Pair) (h : x.1 ≠ none) :
    read p (step p q s (.save a)) (redirect p a x).1 = read p s x.1 := by
  obtain ⟨b,c⟩ := x
  cases b with
  | none => contradiction
  | some b =>
    by_cases eq : p.locOf b = p.locOf a
    · simp [redirect,depends,eq,step,read]
    · simp [redirect,depends,eq,step,read]

private theorem execute (s : Storage α) (l : Work) (fuel : Nat)
    (un : (l.map (dst q)).Nodup)
    (enough : 2*l.length ≤ fuel ∨ (2*l.length ≤ fuel+1 ∧ ∃ x ∈ l, x.1 = none)) :
    Complete p q s ((scheduleParallelMovesSpec.loop p q fuel l).foldl (step p q) s) l := by
  induction fuel generalizing l s with
  | zero =>
    have len : l.length = 0 := by omega
    have nil := List.length_eq_zero_iff.mp len
    subst l
    simp [scheduleParallelMovesSpec.loop,Complete]
  | succ n ih =>
    cases l with
    | nil => simp [scheduleParallelMovesSpec.loop,Complete]
    | cons x xs =>
      obtain ⟨a,b⟩ := x
      let l : Work := (a,b)::xs
      rw [scheduleParallelMovesSpec.loop]
      change Complete p q s ((match l.find? (ready p q l) with
        | some (z,r) => action (z,r) :: scheduleParallelMovesSpec.loop p q n (l.erase (z,r))
        | none =>
          let v := a.getD noReg
          .save v :: scheduleParallelMovesSpec.loop p q n (l.map (redirect p v))).foldl (step p q) s) l
      cases hx : l.find? (ready p q l) with
      | some x =>
        obtain ⟨u,w⟩ := x
        let x : Pair := (u,w)
        have mem : x ∈ l := List.mem_of_find?_eq_some hx
        have good := List.find?_some hx
        have sub : ((l.erase x).map (dst q)).Sublist (l.map (dst q)) :=
          List.erase_sublist.map _
        have rest := ih (step p q s (action x)) (l.erase x) (un.sublist sub) (Or.inl (by
          rw [List.length_erase_of_mem mem]
          dsimp only [l,List.length_cons] at *
          omega))
        rw [List.foldl_cons]
        constructor
        · intro y hy
          by_cases h : y = x
          · subst y
            rw [rest.2 _ (clean q un mem),perform,ite_eq_left rfl]
          · rw [rest.1 y ((List.mem_erase_of_ne h).mpr hy),safe p q s good y hy]
        · intro r hr
          have ne : dst q x ≠ r := by
            intro eq
            exact hr (eq ▸ List.mem_map_of_mem mem)
          rw [rest.2 _ (fun hm => hr (sub.subset hm)),perform,ite_eq_right ne]
      | none =>
        have all := blocked p q un hx
        have len : 2*l.length ≤ n+1 := enough.elim id fun h => by
          obtain ⟨x,hx,he⟩ := h.2
          exact False.elim (all x hx he)
        let v := a.getD noReg
        have saved : ∃ x ∈ l.map (redirect p v), x.1 = none := by
          refine ⟨redirect p v (a,b),List.mem_map_of_mem (List.mem_cons_self ..),?_⟩
          have ne : a ≠ none := all (a,b) (List.mem_cons_self ..)
          dsimp only [v]
          cases a with
          | none => contradiction
          | some a => simp [redirect]
        have rest := ih (step p q s (.save v)) (l.map (redirect p v))
          (by rw [redirect_dst]; exact un) (.inr ⟨by rw [List.length_map]; exact len,saved⟩)
        rw [List.foldl_cons]
        constructor
        · intro y hy
          have atY := rest.1 _ (List.mem_map_of_mem hy)
          rw [redirect_src p q v s y (all y hy)] at atY
          have dy : dst q (redirect p v y) = dst q y := by cases y; simp only [redirect]; split <;> rfl
          rw [dy] at atY
          exact atY
        · intro r hr
          exact rest.2 r (by rw [redirect_dst]; exact hr)

private def prepare (bank : Bool) : VReg × VReg → Option Pair
  | (x,y) =>
    let d := q.locOf y
    if d.isSimd == bank && d != .erased && p.locOf x != d then some (some x,y) else none

private def targetLoc (u : VReg × VReg) := q.locOf u.2

private theorem smaller (bank : Bool) (pairs : List (VReg × VReg)) :
    ((pairs.filterMap (prepare p q bank)).map (dst q)).Sublist (pairs.map (targetLoc q)) := by
  induction pairs with
  | nil => exact .slnil
  | cons u us ih =>
    obtain ⟨x,y⟩ := u
    rw [List.filterMap_cons,List.map_cons]
    dsimp only [prepare]
    by_cases h : ((q.locOf y).isSimd == bank && q.locOf y != .erased && p.locOf x != q.locOf y) = true
    · simp only [h,↓reduceIte,List.map_cons]
      exact .cons_cons _ ih
    · simp only [h,↓reduceIte]
      exact .cons _ ih

private theorem unique {β γ : Type} (f : β → γ) {xs : List β}
    (h : (xs.map f).Nodup) {x y : β} (hx : x ∈ xs) (hy : y ∈ xs) (eq : f x = f y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨na,ul⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact False.elim (na (eq.symm ▸ List.mem_map_of_mem hy))
    · rename_i tail
      exact False.elim (na (eq ▸ List.mem_map_of_mem tail))
    · exact ih ul hx hy

/-- Parallel substitution for one bank, including aliases of source
    locations, fanout, spills, cycles and copies elided as identities.
    The two plans may differ. The temporary starts unconstrained. -/
theorem scheduleParallelMoves_correct (xs ys : List VReg) (bank : Bool)
    (arity : xs.length = ys.length) (distinct : (ys.map q.locOf).Nodup)
    (s : Storage α) :
    let t := (scheduleParallelMoves p q xs ys bank).foldl (step p q) s
    (∀ u ∈ xs.zip ys, (q.locOf u.2).isSimd = bank → q.locOf u.2 ≠ .erased →
      t.file (q.locOf u.2) = s.file (p.locOf u.1)) ∧
    (∀ r, r ∉ ys.map q.locOf → t.file r = s.file r) := by
  rw [scheduleParallelMoves, ← MoveQueue.schedule_eq]
  let pairs := xs.zip ys
  let l := pairs.filterMap (prepare p q bank)
  have layout : pairs.map (targetLoc q) = ys.map q.locOf := by
    change pairs.map (q.locOf ∘ Prod.snd) = _
    rw [← List.map_map,List.map_snd_zip (Nat.le_of_eq arity.symm)]
  have nd : (pairs.map (targetLoc q)).Nodup := layout.symm ▸ distinct
  have sub : (l.map (dst q)).Sublist (pairs.map (targetLoc q)) := smaller p q bank pairs
  have run := execute p q s l (2*l.length) (nd.sublist sub) (.inl (Nat.le_refl _))
  constructor
  · rintro ⟨x,y⟩ hxy hb he
    change (q.locOf y).isSimd = bank at hb
    change q.locOf y ≠ .erased at he
    by_cases same : p.locOf x = q.locOf y
    · have absent : q.locOf y ∉ l.map (dst q) := by
        intro mem
        obtain ⟨z,hz,eq⟩ := List.mem_map.mp mem
        obtain ⟨⟨a,b⟩,hab,prep⟩ := List.mem_filterMap.mp hz
        dsimp only [prepare] at prep
        split at prep <;> try contradiction
        cases prep
        have id := unique (targetLoc q) nd hab hxy eq
        cases id
        simp [same] at *
      dsimp only
      rw [same]
      exact run.2 _ absent
    · have hm : (some x,y) ∈ l :=
        List.mem_filterMap.mpr ⟨(x,y),hxy,by simp [prepare,hb,he,same]⟩
      exact run.1 _ hm
  · intro r hr
    exact run.2 _ (fun h => hr (layout ▸ sub.subset h))

/-- A scheduler action only reads actuals and only writes formals. The
    cycle temporary is the sole exception and needs no virtual register. -/
def FromEdge (xs ys : List VReg) : ParallelMove → Prop
  | .copy x y => x ∈ xs ∧ y ∈ ys
  | .save x => x ∈ xs
  | .restore y => y ∈ ys

private theorem operands (xs ys : List VReg) (l : Work) (n : Nat)
    (un : (l.map (dst q)).Nodup)
    (ok : ∀ z ∈ l, (∀ x, z.1 = some x → x ∈ xs) ∧ z.2 ∈ ys) :
    ∀ m ∈ scheduleParallelMovesSpec.loop p q n l, FromEdge xs ys m := by
  induction n generalizing l with
  | zero => simp [scheduleParallelMovesSpec.loop]
  | succ n ih =>
    cases l with
    | nil => simp [scheduleParallelMovesSpec.loop]
    | cons z zs =>
      obtain ⟨a,b⟩ := z
      let l : Work := (a,b)::zs
      rw [scheduleParallelMovesSpec.loop]
      change ∀ m ∈ (match l.find? (ready p q l) with
        | some (z,r) => action (z,r) :: scheduleParallelMovesSpec.loop p q n (l.erase (z,r))
        | none =>
          let v := a.getD noReg
          .save v :: scheduleParallelMovesSpec.loop p q n (l.map (redirect p v))), _
      cases hx : l.find? (ready p q l) with
      | some z =>
        obtain ⟨u,w⟩ := z
        have mem : (u,w) ∈ l := List.mem_of_find?_eq_some hx
        have sub : ((l.erase (u,w)).map (dst q)).Sublist (l.map (dst q)) :=
          List.erase_sublist.map _
        intro m hm
        rcases List.mem_cons.mp hm with rfl|rest
        · cases u with
          | none => exact (ok _ mem).2
          | some x => exact ⟨(ok _ mem).1 x rfl, (ok _ mem).2⟩
        · exact ih _ (un.sublist sub) (fun _ h => ok _ (List.mem_of_mem_erase h)) _ rest
      | none =>
        intro m hm
        rcases List.mem_cons.mp hm with rfl|rest
        · have ne : a ≠ none := blocked p q un hx (a,b) (List.mem_cons_self ..)
          cases a with
          | none => contradiction
          | some x => exact (ok _ (List.mem_cons_self ..)).1 x rfl
        · refine ih _ (by rw [redirect_dst]; exact un) ?_ _ rest
          intro z hz
          obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp hz
          obtain ⟨read,write⟩ := ok _ hm
          simp only [redirect]
          split
          · exact ⟨by simp,write⟩
          · exact ⟨read,write⟩

theorem schedule_operands (xs ys : List VReg) (bank : Bool)
    (arity : xs.length = ys.length) (distinct : (ys.map q.locOf).Nodup) :
    ∀ m ∈ scheduleParallelMoves p q xs ys bank, FromEdge xs ys m := by
  rw [scheduleParallelMoves, ← MoveQueue.schedule_eq]
  let pairs := xs.zip ys
  let l := pairs.filterMap (prepare p q bank)
  have layout : pairs.map (targetLoc q) = ys.map q.locOf := by
    change pairs.map (q.locOf ∘ Prod.snd) = _
    rw [← List.map_map,List.map_snd_zip (Nat.le_of_eq arity.symm)]
  have nd : (pairs.map (targetLoc q)).Nodup := layout.symm ▸ distinct
  refine operands p q xs ys l (2*l.length) (nd.sublist (smaller p q bank pairs)) ?_
  intro z hz
  obtain ⟨⟨x,y⟩,mem,eq⟩ := List.mem_filterMap.mp hz
  dsimp only [prepare] at eq
  split at eq <;> try contradiction
  cases eq
  obtain ⟨l,r⟩ := List.of_mem_zip mem
  exact ⟨by simpa using l,r⟩

end Sinter.Cert.Cfg.Scheduler
