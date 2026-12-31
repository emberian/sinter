-- SPDX-License-Identifier: AGPL-3.0-only
/-! Project the accumulator of an array fold without materializing a list
or extracting a slice. The caller's start and stop expressions survive.
The proof follows the guarded loop, including clipped and empty ranges. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Recurrence
variable {S T I A : Type}

private theorem arrayLoop (step : S → I → S) (save : S → T) (next : T → I → T)
    (turn : ∀ s i, save (step s i) = next (save s) i)
    (xs : Array I) (stop : Nat) (h : stop ≤ xs.size) (fuel index : Nat) (s : S) :
    save (Array.foldlM.loop (m := Id) step xs stop h fuel index s) =
      Array.foldlM.loop (m := Id) next xs stop h fuel index (save s) := by
  induction fuel generalizing index s with
  | zero =>
    simp only [Array.foldlM.loop]
    split <;> rfl
  | succ fuel ih =>
    rw [Array.foldlM.loop, Array.foldlM.loop]
    split
    · rename_i lt
      have bound := Nat.lt_of_lt_of_le lt h
      have pass := ih (index+1) (step s xs[index])
      rw [turn] at pass
      exact pass
    · rfl

theorem arrayLeft (step : S → I → S) (save : S → T) (next : T → I → T)
    (turn : ∀ s i, save (step s i) = next (save s) i)
    (ask : S → A) (read : T → A) (finish : ∀ s, ask s = read (save s))
    (seed : S) (start : T) (init : save seed = start) (input : Array I)
    (lo hi : Nat) :
    ask (input.foldl step seed lo hi) = read (input.foldl next start lo hi) := by
  rw [finish, ← init]
  apply congrArg read
  unfold Array.foldl Array.foldlM
  dsimp only
  split <;> exact arrayLoop step save next turn input _ _ _ _ _

/-- A consumer of the full growing array can advance once per push. -/
theorem pushLeft (f : S → I → S) (seed : S) (xs : Array I) (i : I) :
    (xs.push i).foldl f seed = f (xs.foldl f seed) i := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append]
  rfl

theorem emptyLeft (f : S → I → S) (seed : S) :
    (#[] : Array I).foldl f seed = seed := rfl

end Sinter.Core.Observation.Recurrence
