-- SPDX-License-Identifier: AGPL-3.0-only
import Slice
import Workload

/-! Exercise ParseIt on dynamically assembled UTF-8 inputs. Each loop
returns a checksum of all the observed characters or failure markers.
The four implementations agree for every string, independently of this
input generator. The construction control uses a different checksum. -/
set_option autoImplicit false
namespace ParseWork
open ParseIt Std ParseLaws Sinter.Core.Observation.Parser

def combined (s : String) : Nat :=
  match ParseIt.Parser.parseString (ε := Error.Trivial)
    (tokenFilter first *> tokenFilter (fun c => leftP c || rightP c)) s with
  | .ok c => c.toNat
  | .error _ => 1

def observed (s : String) : Nat :=
  emit move first leftP rightP Char.toNat 1 (CharIterator.ofSlice s.toSlice)

theorem combinedAll : original = combined := by
  funext s
  unfold original combined
  rw [fuse_full]
  rfl
theorem observedAll : original = observed := by
  funext s
  exact three_filter first leftP rightP Char.toNat 1 s

def direct (s : String) : Nat :=
  directSlice first leftP rightP Char.toNat 1 s.toSlice

theorem directAll : original = direct := by
  funext s
  rw [observedAll]
  exact directSlice_correct first leftP rightP Char.toNat 1 s.toSlice

def one (n : Nat) := run combined n 17
def two (n : Nat) := run observed n 17
def three (n : Nat) := run direct n 17
def construction (n : Nat) := run String.utf8ByteSize n 17

theorem whole : raw = one ∧ raw = two ∧ raw = three := by
  unfold raw one two three
  exact ⟨by rw [combinedAll], by rw [observedAll], by rw [directAll]⟩
#print axioms whole

end ParseWork
