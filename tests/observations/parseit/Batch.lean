-- SPDX-License-Identifier: AGPL-3.0-only
import Dynamic

/-! Build a reusable pool of 4,000 texts once. Each iteration processes
the same texts in the same order. The construction control replaces
parsing with the UTF-8 byte length to expose traversal overhead. -/
set_option autoImplicit false
namespace ParseWork

def pool : Nat → List String → List String
  | 0, ss => ss
  | i+1, ss => pool i (generate i :: ss)

def consume (f : String → Nat) (xs : List String) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc =>
    let next := xs.foldl (fun a s => (31*a + f s + 13) % 1000003) acc
    consume f xs i next

def rawB (n : Nat) := consume original (pool 4000 []) n 17
def oneB (n : Nat) := consume combined (pool 4000 []) n 17
def twoB (n : Nat) := consume observed (pool 4000 []) n 17
def threeB (n : Nat) := consume direct (pool 4000 []) n 17
def constructionB (n : Nat) := consume String.utf8ByteSize (pool 4000 []) n 17

theorem wholeB : rawB = oneB ∧ rawB = twoB ∧ rawB = threeB := by
  unfold rawB oneB twoB threeB
  exact ⟨by rw [combinedAll], by rw [observedAll], by rw [directAll]⟩
#print axioms wholeB

end ParseWork
