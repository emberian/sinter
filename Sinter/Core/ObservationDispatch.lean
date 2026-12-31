-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation

/-!
Moving a dispatch across an input projection

`Plan.select` can choose a branch while the full input is available. To make
the same choice later, a carrier must determine the tag and the selected
payload. The unselected branch has no claim on that carrier. This contract
preserves the exact tagged interface. An observer of the final answer alone
may permit further erasure.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Plan
open Sinter.Core.Omni

variable {E : EffectSig} {I X A K : Type} {source : I → OmniTree E X} {ask : X → A}

/-- The route runs on the retained input alone. -/
structure Dispatch (keep : I → K) (useLeft : I → Bool) (left right : Plan source ask) where
  route : K → Sum left.Input right.Input
  correct : ∀ i, route (keep i) = (select useLeft left right).project i

namespace Dispatch

variable {keep : I → K} {useLeft : I → Bool} {left right : Plan source ask}

/-- Branch-local encoders need only be defined on the arm that runs. -/
def ofBranches (test : K → Bool)
    (onLeft : (k : K) → test k = true → left.Input)
    (onRight : (k : K) → test k = false → right.Input)
    (tag : ∀ i, test (keep i) = useLeft i)
    (l : ∀ i h, onLeft (keep i) h = left.project i)
    (r : ∀ i h, onRight (keep i) h = right.project i) :
    Dispatch keep useLeft left right where
  route k := if h : test k then Sum.inl (onLeft k h) else Sum.inr (onRight k (by simpa using h))
  correct i := by
    split
    · rename_i h
      simp [select, ← tag i, h, l]
    · rename_i h
      simp [select, ← tag i, h, r]

/-- Factorization test on pairs of inputs. Equal retained evidence fixes
    the branch. The payload agreement is conditional on that branch. -/
def Stable (keep : I → K) (useLeft : I → Bool) (left right : Plan source ask) :=
  ∀ i j, keep i = keep j →
    useLeft i = useLeft j ∧
    (useLeft i = true → left.project i = left.project j) ∧
    (useLeft i = false → right.project i = right.project j)

theorem stable_iff :
    Stable keep useLeft left right ↔
      ∀ i j, keep i = keep j →
        (select useLeft left right).project i = (select useLeft left right).project j := by
  unfold Stable
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  cases hi : useLeft i <;> cases hj : useLeft j <;> simp [select,hi,hj]

theorem stable (d : Dispatch keep useLeft left right) : Stable keep useLeft left right := by
  apply stable_iff.mpr
  intro i j h
  rw [← d.correct, ← d.correct, h]

/-- A representative for each reachable carrier value suffices. It need
    not recover the original input. This direction constructs a route
    without a choice axiom or a global decoder for either arm. -/
def ofStable (pick : K → I) (rep : ∀ i, keep (pick (keep i)) = keep i)
    (ok : Stable keep useLeft left right) : Dispatch keep useLeft left right where
  route k := (select useLeft left right).project (pick k)
  correct i := stable_iff.mp ok _ _ (rep i)

theorem criterion (pick : K → I) (rep : ∀ i, keep (pick (keep i)) = keep i) :
    Nonempty (Dispatch keep useLeft left right) ↔ Stable keep useLeft left right :=
  ⟨fun ⟨d⟩ => d.stable, fun h => ⟨ofStable pick rep h⟩⟩

/-- Perform the dispatch after discarding everything outside `keep`. -/
def delayed (d : Dispatch keep useLeft left right) : Plan source ask where
  Input := K
  project := keep
  run k := (select useLeft left right).run (d.route k)
  correct i := by rw [d.correct]; exact (select useLeft left right).correct i

theorem run_eq (d : Dispatch keep useLeft left right) (i : I) :
    d.delayed.run (d.delayed.project i) =
      (select useLeft left right).run ((select useLeft left right).project i) :=
  congrArg (select useLeft left right).run (d.correct i)

section
variable [DecidableEq K]

/-- A diagnostic for small input sets. Search for two indistinguishable
    inputs that require different routes. A collision refutes the plan
    even on a partial sample. Absence certifies it only with coverage. -/
def collision? (xs : List I) (keep : I → K) (useLeft : I → Bool)
    (left right : Plan source ask) [DecidableEq left.Input] [DecidableEq right.Input] :
    Option (I × I) :=
  let route : I → Sum left.Input right.Input := (select useLeft left right).project
  xs.findSome? fun i => xs.findSome? fun j =>
    if keep i = keep j ∧ route i ≠ route j then some (i,j) else none

variable [DecidableEq left.Input] [DecidableEq right.Input]

theorem collision_sound {xs : List I} {i j : I}
    (hit : collision? xs keep useLeft left right = some (i,j)) :
    keep i = keep j ∧
    (select useLeft left right).project i ≠ (select useLeft left right).project j := by
  unfold collision? at hit
  obtain ⟨x,_,hx⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨y,_,hy⟩ := List.exists_of_findSome?_eq_some hx
  split at hy
  · rename_i h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hy)
    exact h
  · contradiction

theorem no_collision {xs : List I} (all : ∀ i, i ∈ xs) :
    collision? xs keep useLeft left right = none ↔ Stable keep useLeft left right := by
  rw [stable_iff]
  constructor
  · intro empty i j h
    unfold collision? at empty
    have e := List.findSome?_eq_none_iff.mp
      (List.findSome?_eq_none_iff.mp empty i (all i)) j (all j)
    split at e
    · contradiction
    · rename_i ne
      letI : DecidableEq (select useLeft left right).Input :=
        (inferInstance : DecidableEq (Sum left.Input right.Input))
      exact Decidable.of_not_not fun diff => ne ⟨h,diff⟩
  · intro ok
    cases hit : collision? xs keep useLeft left right with
    | none => rfl
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨same,diff⟩ := collision_sound hit
      exact False.elim (diff (ok i j same))

end

end Dispatch
end Sinter.Core.Observation.Plan
