-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace Sinter.Core.Observation.MappedRange
variable {α σ : Type}

/-- Each generated value is supplied to the step exactly once. -/
def walk (step : σ → Nat → σ) : Nat → Nat → σ → σ
  | _, 0, state => state
  | i, n+1, state => walk step (i+1) n (step state i)

theorem run (g : Nat → α) (f : σ → α → σ) (init : σ) (n : Nat) :
    ((List.range n).map g).foldl f init = walk (fun s j => let value := g j; f s value) 0 n init := by
  rw [List.range_eq_range']
  suffices ∀ i k state, ((List.range' i k).map g).foldl f state = walk (fun s j => let value := g j; f s value) i k state from
    this 0 n init
  intro i k
  induction k generalizing i with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro s
    rw [List.range'_succ,List.map_cons,List.foldl_cons,walk,ih]

end Sinter.Core.Observation.MappedRange
