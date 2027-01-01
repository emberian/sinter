-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Eliminate a list of array elements used for adjacent-run compression

The client retains the first element of a run of equal values in order.
A later occurrence after a different value still starts a new run.
The target scans the original storage and requests result capacity
equal to the number of input elements. Only three equations about the source are needed.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Runs

universe u
variable {α : Type u} [DecidableEq α]

def advance (p : α × Array α) (x : α) : α × Array α :=
  if p.1 = x then (x,p.2) else (x,p.2.push x)

/-- Keep the step visible as a lambda for native loop specialization.
    The proof below checks agreement with `advance` by conversion. -/
def compress (xs : Array α) : Array α :=
  if h : 0 < xs.size then
    let first := xs[0]
    (xs.foldl (fun (p : α × Array α) x =>
        if p.1 = x then (x,p.2) else (x,p.2.push x))
      (first,(Array.emptyWithCapacity xs.size).push first) 1).2
  else #[]

/-- Follow the actual suffix loop. This avoids an intermediate extract
    and its classical indexing proofs in both run transformations. -/
theorem foldTail {γ β : Type u} (x : γ) (l : List γ) (f : β → γ → β) (init : β) :
    (Array.mk (x::l)).foldl f init 1 = l.foldl f init := by
  unfold Array.foldl Array.foldlM
  simp only [Nat.le_refl, ↓reduceDIte]
  rw [Array.foldlM_toList.aux (by exact Nat.le_refl _), List.foldl_eq_foldlM]
  rfl

/-- Only the nontrivial branch demands a fold. Its tail is arbitrary.
    The producer may have separate empty and singleton fast paths. -/
theorem ofListFold (src : Array α → Array α)
    (empty : src #[] = #[])
    (one : ∀ x, src #[x] = #[x])
    (many : ∀ x y ys, src ⟨x::y::ys⟩ =
      ((y::ys).foldl advance (x,#[x])).2) :
    src = compress := by
  funext xs
  rcases xs with ⟨_|⟨x,xs⟩⟩
  · exact empty
  rw [compress,dite_eq_left (by simp)]
  dsimp only
  rw [foldTail]
  cases xs with
  | nil => exact one x
  | cons y ys => exact many x y ys

end Sinter.Core.Observation.Runs
