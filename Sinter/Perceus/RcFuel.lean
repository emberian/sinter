/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound

/-! Increasing fuel can only refine a timeout. In particular, a smaller
budget cannot expose a heap fault hidden by eventual success. This holds
even for unchecked RC code, including nested releases and PAP calls. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Perceus.RcSound
namespace Fuel

def Extends {α : Type} (a b : Except RcFault α) : Prop :=
  a = .error .outOfFuel ∨ a = b

variable {α β : Type}

private theorem same (a : Except RcFault α) : Extends a a := .inr rfl

private theorem seq {a b : Except RcFault α} {f g : α → Except RcFault β}
    (x : Extends a b) (k : ∀ v, Extends (f v) (g v)) : Extends (a >>= f) (b >>= g) := by
  rcases x with rfl | rfl
  · exact .inl rfl
  cases a with
  | error => exact .inr rfl
  | ok v => exact k v

private theorem cascade (n k : Nat) (h : RcHeap) (v : RcVal) :
    Extends (h.dropVal n v) (h.dropVal (n+k) v) := by
  induction n generalizing h v with
  | zero =>
    cases v
    · simp only [RcHeap.dropVal]; exact same _
    · exact .inl rfl
  | succ n ih =>
    cases v with
    | scalar => simp only [RcHeap.dropVal]; exact same _
    | ptr a =>
      rw [Nat.succ_add, RcHeap.dropVal, RcHeap.dropVal]
      split <;> try exact same _
      split <;> try exact same _
      split <;> try exact same _
      rename_i rc pl _ _ _
      generalize pl.childVals = vs
      generalize ({h.setCell a .free with freeCount := h.freeCount + 1} : RcHeap) = g
      induction vs generalizing g with
      | nil => exact same _
      | cons v vs tail =>
        rw [List.foldlM_cons,List.foldlM_cons]
        exact seq (ih g v) tail

private theorem drops (n k : Nat) (h : RcHeap) (vs : List RcVal) :
    Extends (h.dropVals n vs) (h.dropVals (n+k) vs) := by
  unfold RcHeap.dropVals
  induction vs generalizing h with
  | nil => exact same _
  | cons v vs ih =>
    rw [List.foldlM_cons,List.foldlM_cons]
    exact seq (cascade n k h v) ih

private theorem refSteps (n k addr rc : Nat) (old new : RcVal) (ss : List RefOp.Step) (h : RcHeap) :
    Extends (RcHeap.refSteps n addr rc old new ss h) (RcHeap.refSteps (n+k) addr rc old new ss h) := by
  induction ss generalizing h with
  | nil => exact same _
  | cons s ss ih =>
    cases s <;> rw [RcHeap.refSteps,RcHeap.refSteps]
    all_goals first | exact ih _ | exact seq (same _) ih | exact seq (cascade n k h old) ih

private theorem evalRef (n k : Nat) (h : RcHeap) (op : RefOp) (vs : List RcVal) :
    Extends (h.evalRef n op vs) (h.evalRef (n+k) op vs) := by
  unfold RcHeap.evalRef
  repeat' first
    | exact same _
    | exact cascade ..
    | exact drops ..
    | exact refSteps ..
    | apply seq
    | intro x
    | split

set_option maxHeartbeats 2000000 in
/-- The three recursive evaluators share one induction on the smaller budget. -/
theorem evaluators (ds : Decls) (n k : Nat) :
    (∀ h e js p, Extends (evalRcExp n ds h e js p) (evalRcExp (n+k) ds h e js p)) ∧
    (∀ h e r, Extends (evalRcRhs n ds h e r) (evalRcRhs (n+k) ds h e r)) ∧
    (∀ h v vs, Extends (evalRcApply n ds h v vs) (evalRcApply (n+k) ds h v vs)) := by
  induction n with
  | zero => exact ⟨fun _ _ _ _ => .inl rfl,fun _ _ _ => .inl rfl,fun _ _ _ => .inl rfl⟩
  | succ n ih =>
    obtain ⟨exp,rhs,app⟩ := ih
    rw [Nat.succ_add]
    refine ⟨?_,?_,?_⟩
    · intro h e js p
      rw [evalRcExp.eq_def (n+1), evalRcExp.eq_def (n+k+1)]
      dsimp only
      all_goals repeat' first
        | exact same _
        | exact exp ..
        | exact rhs ..
        | exact cascade ..
        | apply seq
        | intro x
        | split
    · intro h e r
      rw [evalRcRhs.eq_def (n+1), evalRcRhs.eq_def (n+k+1)]
      dsimp only
      all_goals repeat' first
        | exact same _
        | exact exp ..
        | exact app ..
        | exact evalRef ..
        | exact drops ..
        | exact cascade ..
        | apply seq
        | intro x
        | split
    · intro h v vs
      rw [evalRcApply.eq_def (n+1), evalRcApply.eq_def (n+k+1)]
      dsimp only
      repeat' first
        | exact same _
        | exact exp ..
        | exact app ..
        | exact drops ..
        | apply seq
        | intro x
        | split

end Fuel

theorem evalRcModule_extends (m : AnfModule) (args : List PureVal) {n k : Nat} (le : n ≤ k) :
    Fuel.Extends (evalRcModule n m args) (evalRcModule k m args) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold evalRcModule
  split <;> try exact .inr rfl
  split <;> try exact .inr rfl
  exact (Fuel.evaluators _ n i).1 _ _ _ _

theorem evalRcModule_prefix {m : AnfModule} {args : List PureVal} {v : RcVal} {h : RcHeap}
    {n : Nat} (ok : evalRcModule n m args = .ok (v,h)) (k : Nat) :
    evalRcModule k m args = .error .outOfFuel ∨ evalRcModule k m args = .ok (v,h) := by
  rcases Nat.le_total k n with le | le
  · rw [← ok]
    exact evalRcModule_extends _ _ le
  have more := evalRcModule_extends m args le
  rw [ok] at more
  exact .inr (more.resolve_left (by simp)).symm

theorem evalRcModule_safe {m : AnfModule} {args : List PureVal} {v : RcVal} {h : RcHeap}
    {n : Nat} (ok : evalRcModule n m args = .ok (v,h)) (k a : Nat) :
    evalRcModule k m args ≠ .error (.useAfterFree a) ∧
    evalRcModule k m args ≠ .error (.zeroRefCount a) := by
  rcases evalRcModule_prefix ok k with e | e <;> simp [e]

end Sinter.Perceus.RcSound
