/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.LiveSets
import Sinter.Assurance.PerceusUniversalSim

/-! The compiler plans owners in source order. The linear interpreter
pushes each new credit on the front of its stack. At a binding boundary
we reconcile those lists by multiplicity, including repeated arguments. -/
set_option autoImplicit false
namespace Sinter.Perceus.Production.Plan
open RcSound

variable {D : Decls} {js : Joins} {ts : List (Nat × Nat)} {bs os zs : Vars} {p r : AnfExp}

def AtFor (loans : Vars) (D : Decls) (js : Joins) (ts : List (Nat × Nat)) (bs os : Vars) (p r : AnfExp) :=
  ∀ k, height r ≤ k → checkAt D k js {owned := os, borrowed := bs, loans, reuse := ts} p r = true

def At (D : Decls) (js : Joins) (ts : List (Nat × Nat)) (bs os : Vars) (p r : AnfExp) :=
  ∀ loans, AtFor loans D js ts bs os p r

def Accept (D : Decls) (js : Joins) (ts : List (Nat × Nat)) (bs os : Vars) (p r : AnfExp) :=
  ∀ zs : Vars, zs.Perm os → At D js ts bs zs p r

theorem drops (xs : Vars) (ok : Accept D js ts bs os p r) :
    Accept D js ts bs (xs ++ os) p (prependDrops xs r) := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    intro zs perm loans k hk
    have mem := perm.mem_iff.mpr (List.mem_cons_self ..)
    have rest := (List.perm_cons_erase mem).symm.trans perm
    cases k with
    | zero => simp [prependDrops,height] at hk
    | succ k =>
      change height (.drop x (prependDrops xs r)) ≤ k+1 at hk
      rw [height,Nat.succ_le_succ_iff] at hk
      change checkAt D (k+1) js _ _ (.drop x (prependDrops xs r)) = true
      rw [checkAt,checkStep,Bool.and_eq_true]
      exact ⟨decide_eq_true mem,ih _ rest.cons_inv [] _ hk⟩

private theorem repeatDup {ls : Vars} (x n : Nat) (hx : x ∈ os ∨ x ∈ bs ∨ x ∈ ls)
    (ok : AtFor ls D js ts bs (List.replicate n x ++ os) p r) : AtFor ls D js ts bs os p (prependDups x n r) := by
  induction n generalizing os with
  | zero => exact ok
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [prependDups,height] at hk
    | succ k =>
      rw [prependDups,height,Nat.succ_le_succ_iff] at hk
      rw [prependDups,checkAt,checkStep,Bool.and_eq_true]
      refine ⟨decide_eq_true hx, ih (.inl (List.mem_cons_self ..)) ?_ _ hk⟩
      rwa [← List.singleton_append (x := x),← List.append_assoc,← List.replicate_succ']

theorem singleCount {xs : Vars} (nd : xs.Nodup) (x : Nat) :
    xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    by_cases eq : y = x
    · subst y; simp [List.count_eq_zero.mpr ne]
    · simp [List.count_cons,ih nd,eq,Ne.symm eq]

theorem loanCredits {ls : Vars} (xs : Vars) (amt : AnfVar → Nat) (nd : xs.Nodup)
    (read : ∀ x ∈ xs, x ∈ os ∨ x ∈ bs ∨ x ∈ ls)
    (done : ∀ ys : Vars, (∀ x, ys.count x = os.count x + if x ∈ xs then amt x else 0) →
      AtFor ls D js ts bs ys p r) :
    AtFor ls D js ts bs os p (xs.foldl (fun e x => prependDups x (amt x) e) r) := by
  induction xs generalizing r with
  | nil => exact done os (by simp)
  | cons x xs ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons]
    refine ih nd (fun y hy => read y (List.mem_cons_of_mem _ hy)) ?_
    intro ys cnt
    have src : x ∈ ys ∨ x ∈ bs ∨ x ∈ ls := by
      apply (read x (List.mem_cons_self ..)).imp_left
      intro h
      rw [← List.count_pos_iff,cnt]
      exact Nat.lt_of_lt_of_le (List.count_pos_iff.mpr h) (Nat.le_add_right ..)
    apply repeatDup x (amt x) src
    apply done
    intro y
    rw [List.count_append,cnt]
    by_cases e : x = y
    · subst y; simp [ne,Nat.add_comm]
    · simp [List.count_eq_zero.mpr (show y ∉ List.replicate (amt x) x by simp [Ne.symm e]),Ne.symm e]

theorem credits (xs : Vars) (amt : AnfVar → Nat) (nd : xs.Nodup)
    (read : ∀ x ∈ xs, x ∈ os ∨ x ∈ bs)
    (done : ∀ ys : Vars, (∀ x, ys.count x = os.count x + if x ∈ xs then amt x else 0) →
      At D js ts bs ys p r) :
    At D js ts bs os p (xs.foldl (fun e x => prependDups x (amt x) e) r) := by
  intro ls
  exact loanCredits xs amt nd (fun x h => (read x h).imp_right Or.inl) (fun ys c => done ys c ls)

/-- A name in the continuation needs one credit beyond its RHS uses.
Any available owner pays for one of those uses. -/
def copies (os args kept after : Vars) (x : AnfVar) :=
  countVarOcc x args + (if kept.contains x then 1 else 0) +
    (if after.contains x then 1 else 0) - (if os.contains x then 1 else 0)

def duplicate (os args kept after : Vars) (core : AnfExp) :=
  (dedupVars args).foldl (fun e x => prependDups x (copies os args kept after x) e) core

def available (os args kept after : Vars) : Vars :=
  os.filter fun x => args.contains x || kept.contains x || after.contains x

theorem loanDups {ls : Vars} {args kept after : Vars} (nd : os.Nodup) (nk : kept.Nodup) (na : after.Nodup)
    (read : ∀ x ∈ args, x ∈ os ∨ x ∈ bs ∨ x ∈ ls)
    (sub : ∀ x, (x ∈ kept ∨ x ∈ after) → x ∈ os)
    (sep : ∀ x ∈ kept, x ∉ after)
    (ok : Accept D js ts bs (args ++ (after ++ kept)) p r) :
    ∀ zs : Vars, zs.Perm (available os args kept after) → AtFor ls D js ts bs zs p (duplicate os args kept after r) := by
  intro zs perm
  obtain ⟨uniq,mem⟩ := dedupVars_spec args
  apply loanCredits _ _ uniq
  · intro x hx
    rw [mem] at hx
    rw [perm.mem_iff]
    exact (read x hx).imp_left fun g => List.mem_filter.mpr ⟨g,by simp [hx]⟩
  intro ys cnt
  apply ok _ _ ls
  apply List.perm_iff_count.mpr
  intro x
  rw [cnt,List.perm_iff_count.mp perm,List.count_append,List.count_append,
    singleCount nk,singleCount na,available,singleCount (nd.filter _)]
  simp only [mem,copies,countVarOcc_eq,List.mem_filter,Bool.or_eq_true,List.contains_iff_mem]
  by_cases m : x ∈ args
  · have := List.count_pos_iff.mpr m
    simp only [m,↓reduceIte,true_or,and_true]
    (repeat' split) <;> omega
  · rw [List.count_eq_zero.mpr m]
    have sup := sub x
    have dis := sep x
    simp only [m,↓reduceIte,false_or]
    grind

theorem dups {args kept after : Vars} (nd : os.Nodup) (nk : kept.Nodup) (na : after.Nodup)
    (read : ∀ x ∈ args, x ∈ os ∨ x ∈ bs)
    (sub : ∀ x, (x ∈ kept ∨ x ∈ after) → x ∈ os)
    (sep : ∀ x ∈ kept, x ∉ after)
    (ok : Accept D js ts bs (args ++ (after ++ kept)) p r) :
    Accept D js ts bs (available os args kept after) p (duplicate os args kept after r) := by
  intro zs perm ls
  exact loanDups nd nk na (fun x h => (read x h).imp_right Or.inl) sub sep ok zs perm

def vars (args : List AnfAtom) : Vars := args.filterMap atomVarOpt

theorem transfer (args : List AnfAtom) (perm : zs.Perm (vars args ++ os)) (bs : Vars) (ts : List (Nat × Nat) := []) (ls : Vars := []) :
    ∃ ys : Vars, ys.Perm os ∧
      Ctx.takeAll {owned := zs, borrowed := bs, reuse := ts, loans := ls} args =
        some {owned := ys, borrowed := bs, reuse := ts, loans := ls} := by
  induction args generalizing zs with
  | nil => exact ⟨zs,perm,rfl⟩
  | cons a args ih =>
    cases a with
    | scalar => exact ih perm
    | var x =>
      change zs.Perm (x :: (vars args ++ os)) at perm
      have mem := perm.mem_iff.mpr (List.mem_cons_self ..)
      obtain ⟨ys,hy,t⟩ := ih ((List.perm_cons_erase mem).symm.trans perm).cons_inv
      exact ⟨ys,hy,by simp [Ctx.takeAll,Ctx.take,mem,Ctx.sub,t]⟩

end Sinter.Perceus.Production.Plan

namespace Sinter.Perceus.Production.Plan
open RcSound
variable {D : Decls} {js : Joins} {ts : List (Nat × Nat)} {bs os : Vars} {p r : AnfExp}

def before (os args : Vars) (keep touch : AnfVar → Bool) :=
  (os.filter (not ∘ keep)).filter fun v => !args.contains v && !touch v

def after (os args : Vars) (keep touch : AnfVar → Bool) :=
  (os.filter (not ∘ keep)).filter fun v => !args.contains v && touch v

/-- Drop unused inputs, preserve the operands, and issue exactly the
credits required to retain a live input across an ownership transfer. -/
theorem arrangeLoan {ls : Vars} (args : Vars) (keep touch : AnfVar → Bool)
    (nd : os.Nodup) (read : ∀ x ∈ args, x ∈ os ∨ x ∈ bs ∨ x ∈ ls)
    (early : before os args keep touch = [] ∨ ls = [])
    (ok : Accept D js ts bs (args ++ (after os args keep touch ++ os.filter keep)) p r) :
    ∀ zs : Vars, zs.Perm os → AtFor ls D js ts bs zs p (prependDrops (before os args keep touch)
      (duplicate os args (os.filter keep) (after os args keep touch) r)) := by
  have sub (x : Nat) : x ∈ os.filter keep ∨ x ∈ after os args keep touch → x ∈ os := by
    simp [after]; grind
  have sep (x : Nat) : x ∈ os.filter keep → x ∉ after os args keep touch := by
    simp [after]; grind
  have splitOwners : os.Perm (before os args keep touch ++
      available os args (os.filter keep) (after os args keep touch)) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [List.count_append,singleCount nd,before,available,
      singleCount ((nd.filter _).filter _),singleCount (nd.filter _)]
    simp only [after,List.mem_filter,Function.comp_apply,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',List.contains_iff_mem]
    by_cases hx : x ∈ os <;> by_cases hu : x ∈ args <;>
      cases hk : keep x <;> cases ht : touch x <;> simp [hx,hu,hk,ht]
  intro zs perm
  rcases early with none | rfl
  · rw [none,List.nil_append] at splitOwners
    rw [none]
    exact loanDups nd (nd.filter _) ((nd.filter _).filter _) read sub sep ok zs (perm.trans splitOwners)
  · have get (x) (h : x ∈ args) : x ∈ os ∨ x ∈ bs := by simpa using read x h
    exact drops _ (dups nd (nd.filter _) ((nd.filter _).filter _) get sub sep ok)
      zs (perm.trans splitOwners) []

theorem arrange (args : Vars) (keep touch : AnfVar → Bool)
    (nd : os.Nodup) (read : ∀ x ∈ args, x ∈ os ∨ x ∈ bs)
    (ok : Accept D js ts bs (args ++ (after os args keep touch ++ os.filter keep)) p r) :
    Accept D js ts bs os p (prependDrops (before os args keep touch)
      (duplicate os args (os.filter keep) (after os args keep touch) r)) := by
  intro zs perm ls
  by_cases e : before os args keep touch = []
  · exact arrangeLoan args keep touch nd (fun x h => (read x h).imp_right Or.inl) (.inl e) ok zs perm
  have admin := arrangeLoan args keep touch nd (fun x h => (read x h).imp_right Or.inl)
    (.inr rfl) ok zs perm
  cases h : before os args keep touch with
  | nil => contradiction
  | cons v vs =>
    rw [h] at admin
    rintro (_|k) hk
    · contradiction
    · exact admin _ hk

end Sinter.Perceus.Production.Plan
