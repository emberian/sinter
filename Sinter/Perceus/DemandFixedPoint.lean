/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.DemandUnpack

/-! Leastness and arity of the executed solver. No proof term or order
    comparison from this file is required during code generation. -/
set_option autoImplicit false
namespace Sinter.Perceus.Demand

open ParamDemand
def Below (a b : ParamDemand) := credit b ≤ credit a

def Pointwise {α : Type} (r : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | x::xs, y::ys => r x y ∧ Pointwise r xs ys
  | _, _ => False

abbrev Grows := Pointwise (Pointwise Below)

private theorem plus_mono {a b c d : ParamDemand} (l : Below a c) (r : Below b d) :
    Below (a.plus b) (c.plus d) := by
  revert l r
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Below,credit,plus]

private theorem join_mono {a b c d : ParamDemand} (l : Below a c) (r : Below b d) :
    Below (a.join b) (c.join d) := by
  revert l r
  cases a <;> cases b <;> cases c <;> cases d <;> simp [Below,credit,join]

private theorem repeat_mono {a b : ParamDemand} (h : Below a b) : Below (many a) (many b) := by
  revert h
  cases a <;> cases b <;> simp [Below,credit,many]

private theorem row_mono {s t : Table} (h : Grows s t) (f : Nat) :
    Pointwise Below (row s f) (row t f) := by
  induction f generalizing s t with
  | zero =>
    cases s <;> cases t <;> simp_all [row,Grows,Pointwise]
  | succ f ih =>
    cases s <;> cases t <;> try contradiction
    · trivial
    · exact ih (show _ ∧ _ from h).2

private theorem args_mono (xs : List AnfAtom) (x : Nat) {a b : Row} (h : Pointwise Below a b) :
    Below (args a xs x) (args b xs x) := by
  induction xs generalizing a b with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have p : Below (head a) (head b) := by
      cases a <;> cases b <;> simp_all [Pointwise,head,Below]
    have q : Pointwise Below a.tail b.tail := by
      cases a <;> cases b <;> simp_all [Pointwise]
    rw [args,args]
    apply plus_mono _ (ih q)
    unfold atom
    split
    · exact p
    · exact Nat.le_refl _

private theorem rhs_mono {s t : Table} (h : Grows s t) (r : AnfRhs) (x : Nat) :
    Below (rhs s r x) (rhs t r x) := by
  cases r <;> try exact Nat.le_refl _
  exact args_mono _ _ (row_mono h _)

private theorem hide_mono {u v : Uses} {x : Nat} (xs : List Nat) (h : Below (u x) (v x)) :
    Below (hide xs u x) (hide xs v x) := by
  unfold hide
  split
  · exact Nat.le_refl _
  · exact h

mutual
theorem uses_mono {s t : Table} (h : Grows s t) (x : Nat) (e : AnfExp) :
    Below (uses s e x) (uses t e x) := by
  cases e with
  | ret | jmp => exact Nat.le_refl _
  | tailCall f as => exact args_mono as x (row_mono h f)
  | dup _ b | drop _ b | dropReuse _ b => exact plus_mono (Nat.le_refl _) (uses_mono h x b)
  | letVal v r b => exact plus_mono (rhs_mono h r x) (hide_mono [v] (uses_mono h x b))
  | reset _ _ _ vs b => exact plus_mono (Nat.le_refl _) (hide_mono vs (uses_mono h x b))
  | jp _ ps l r => exact plus_mono (repeat_mono (hide_mono ps (uses_mono h x l))) (uses_mono h x r)
  | ifScalar _ l r => exact plus_mono (Nat.le_refl _) (join_mono (uses_mono h x l) (uses_mono h x r))
  | cases _ as d =>
    cases d with
    | none => exact plus_mono (Nat.le_refl _) (join_mono (arms_mono h x as) (Nat.le_refl _))
    | some b => exact plus_mono (Nat.le_refl _) (join_mono (arms_mono h x as) (uses_mono h x b))

theorem arms_mono {s t : Table} (h : Grows s t) (x : Nat) (as : List AnfAlt) :
    Below (arms s as x) (arms t as x) := by
  cases as with
  | nil => exact Nat.le_refl _
  | cons a as =>
    cases a with
    | mk _ _ ps body => exact join_mono (hide_mono ps (uses_mono h x body)) (arms_mono h x as)
end

#trjitt_verify_axioms plus_mono
#trjitt_verify_axioms join_mono
#trjitt_verify_axioms repeat_mono
#trjitt_verify_axioms row_mono
#trjitt_verify_axioms args_mono
#trjitt_verify_axioms rhs_mono
#trjitt_verify_axioms hide_mono
#trjitt_verify_axioms uses_mono
#trjitt_verify_axioms arms_mono

private theorem mapped {α β : Type} {r : β → β → Prop} (xs : List α)
    {f g : α → β} (h : ∀ x, r (f x) (g x)) :
    Pointwise r (xs.map f) (xs.map g) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x,ih⟩

theorem equations_mono (ds : List AnfFunDecl) {s t : Table} (h : Grows s t) :
    Grows (equations ds s) (equations ds t) :=
  mapped ds fun d => mapped d.params fun p => uses_mono h p.1 d.body

private theorem raise_mono {α : Type} {r : α → α → Prop} (f : α → α → α)
    (h : ∀ {a b c d}, r a c → r b d → r (f a b) (f c d))
    {as bs cs ds : List α} (l : Pointwise r as cs) (k : Pointwise r bs ds) :
    Pointwise r (raiseWith f as bs) (raiseWith f cs ds) := by
  induction as generalizing bs cs ds with
  | nil => cases cs <;> first | trivial | contradiction
  | cons a as ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases bs <;> cases ds <;> try contradiction
      · exact l
      · rw [Pointwise] at l k
        exact ⟨h l.1 k.1, ih l.2 k.2⟩

theorem round_mono (ds : List AnfFunDecl) {s t : Table} (h : Grows s t) :
    Grows (round ds s) (round ds t) :=
  raise_mono (raiseWith join) (raise_mono join join_mono) h (equations_mono ds h)

private theorem bottom (ds : List AnfFunDecl) (t : Table)
    (shape : t.map List.length = ds.map (fun d => d.params.length)) :
    Grows (ds.map fun d => d.params.map fun _ => ParamDemand.absent) t := by
  induction ds generalizing t with
  | nil => cases t <;> first | trivial | contradiction
  | cons d ds ih =>
    cases t with
    | nil => contradiction
    | cons r t =>
      simp only [List.map_cons,List.cons.injEq] at shape
      refine ⟨?_,ih t shape.2⟩
      have row (ps : List (Nat × BorrowMode)) (xs : Row) (l : xs.length = ps.length) :
          Pointwise Below (ps.map fun _ => ParamDemand.absent) xs := by
        induction ps generalizing xs with
        | nil => cases xs <;> first | trivial | contradiction
        | cons p ps recHyp =>
          cases xs with
          | nil => contradiction
          | cons x xs =>
            exact ⟨by cases x <;> simp [Below,credit],recHyp xs (Nat.succ.inj l)⟩
      exact row d.params r shape.1

/-- Least among all stable summaries on the formal parameter slots. -/
theorem analyze_least (ds : List AnfFunDecl) (t : Table)
    (shape : t.map List.length = ds.map (fun d => d.params.length))
    (stable : t = round ds t) : Grows (analyze ds) t := by
  have loop (n : Nat) (s : Table) (le : Grows s t) : Grows (solve ds n s) t := by
    induction n generalizing s with
    | zero => exact le
    | succ n ih =>
      simp only [solve]
      split
      · exact le
      · exact ih _ (by simpa only [← stable] using round_mono ds le)
  exact loop _ _ (bottom ds t shape)

#trjitt_verify_axioms mapped
#trjitt_verify_axioms equations_mono
#trjitt_verify_axioms raise_mono
#trjitt_verify_axioms round_mono
#trjitt_verify_axioms bottom
#trjitt_verify_axioms analyze_least

private theorem row_width (xs ys : Row) :
    (raiseWith ParamDemand.join xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [raiseWith,ih]

private theorem round_widths (xs ys : Table) :
    (raiseWith (raiseWith ParamDemand.join) xs ys).map List.length = xs.map List.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [raiseWith,ih,row_width]

/-- Both zips used during ownership seeding are exact, even with an
    empty signature or a recursive group. -/
theorem analyze_arities (ds : List AnfFunDecl) :
    (analyze ds).map List.length = ds.map (fun d => d.params.length) := by
  have same (n : Nat) (t : Table) :
      (solve ds n t).map List.length = t.map List.length := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      simp only [solve]
      split
      · rfl
      · rw [ih]; exact round_widths _ _
  simp [analyze,same,List.map_map,Function.comp_def]

#trjitt_verify_axioms row_width
#trjitt_verify_axioms round_widths
#trjitt_verify_axioms analyze_arities

private theorem raise_right {α : Type} {r : α → α → Prop} (f : α → α → α)
    (h : ∀ {a b}, r a b → f a b = b) {xs ys : List α}
    (g : Pointwise r xs ys) : raiseWith f xs ys = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [Pointwise] at g
      rw [raiseWith,h g.1,ih g.2]

private theorem joined {ds : List AnfFunDecl} {t : Table} (h : Grows t (equations ds t)) :
    round ds t = equations ds t := by
  have same {x y : ParamDemand} (le : Below x y) : join x y = y := by
    cases x <;> cases y <;> simp_all [Below,credit,join]
  exact raise_right (raiseWith join) (raise_right join same) h

/-- Stability of the equations themselves, without the inflationary join. -/
theorem analyze_equations (ds : List AnfFunDecl) :
    analyze ds = equations ds (analyze ds) := by
  have go (n : Nat) (s : Table) (h : Grows s (equations ds s)) :
      Grows (solve ds n s) (equations ds (solve ds n s)) := by
    induction n generalizing s with
    | zero => exact h
    | succ n ih =>
      simp only [solve]
      split
      · exact h
      · apply ih
        rw [joined h]
        exact equations_mono ds h
  exact (analyze_fixed ds).trans (joined (go _ _ (bottom ds _ (by
    simp [equations,List.map_map,Function.comp_def]))))

#trjitt_verify_axioms raise_right
#trjitt_verify_axioms joined
#trjitt_verify_axioms analyze_equations

end Sinter.Perceus.Demand
