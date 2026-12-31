-- SPDX-License-Identifier: AGPL-3.0-only
/-!
Observe a conditional state by observing the selected arm. This exposes
the next round's dependencies to loop synthesis before ownership or
representation is chosen. When several answers have the same guard,
reassemble their product behind a single test.

The equations are for total, pure functions. They preserve branch order.
Applying an arbitrary context to an if-expression could expand every
application, including the very product that should share the decision.
These equations instead match only a named observation or a shared guard.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Branch
variable {α β : Type} (p : Prop) [Decidable p]

theorem first (a b : α × β) :
    (if p then a else b).1 = if p then a.1 else b.1 :=
  apply_ite Prod.fst p a b

theorem second (a b : α × β) :
    (if p then a else b).2 = if p then a.2 else b.2 :=
  apply_ite Prod.snd p a b

theorem length (a b : List α) :
    (if p then a else b).length = if p then a.length else b.length :=
  apply_ite List.length p a b

theorem empty (a b : List α) :
    (if p then a else b).isEmpty = if p then a.isEmpty else b.isEmpty :=
  apply_ite List.isEmpty p a b

theorem head (a b : List α) :
    (if p then a else b).head? = if p then a.head? else b.head? :=
  apply_ite List.head? p a b

theorem left (a b : List α) (step : β → α → β) (seed : β) :
    (if p then a else b).foldl step seed =
      if p then a.foldl step seed else b.foldl step seed :=
  apply_ite (List.foldl step seed) p a b

theorem right (a b : List α) (step : α → β → β) (seed : β) :
    (if p then a else b).foldr step seed =
      if p then a.foldr step seed else b.foldr step seed :=
  apply_ite (List.foldr step seed) p a b

/-- Bottom-up simplification can group an arbitrarily long, right-nested
    product of coordinates projected from the same decision. -/
theorem pair (a b : α) (c d : β) :
    (if p then a else b, if p then c else d) =
      if p then (a,c) else (b,d) := by
  split <;> rfl

/-- If both arms answer identically, the condition itself need not
    contribute dependencies to the projected state. -/
theorem same (a : α) : (if p then a else a) = a := by
  split <;> rfl

end Sinter.Core.Observation.Branch
