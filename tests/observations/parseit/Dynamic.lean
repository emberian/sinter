-- SPDX-License-Identifier: AGPL-3.0-only
import Fusion

/-! Exercise ParseIt on dynamically assembled UTF-8 inputs. Each loop
returns a checksum of all the observed characters or failure markers.
The four implementations agree for every string, independently of this
input generator. The construction control uses a different checksum. -/
set_option autoImplicit false
namespace ParseWork
open ParseIt Std ParseLaws Sinter.Core.Observation.Parser

/-- The second read supplies only a character. No caller needs a third
    position or a temporary pair containing that position. -/
def directSlice {R : Type} (pre left right : Char → Bool) (yes : Char → R) (no : R)
    (s : String.Slice) : R :=
  if h : s.startPos = s.endPos then no
  else if pre (s.startPos.get h) then
    let i := s.startPos.next h
    if g : i = s.endPos then no
    else
      let c := i.get g
      if left c || right c then yes c else no
  else no

theorem directSlice_correct {R : Type} (pre left right : Char → Bool) (yes : Char → R)
    (no : R) (s : String.Slice) :
    emit move pre left right yes no (CharIterator.ofSlice s) =
      directSlice pre left right yes no s := by
  unfold emit CharIterator.ofSlice directSlice
  by_cases h : s.startPos = s.endPos
  · simp only [move, dite_eq_left h]
  · simp only [move, dite_eq_right h]
    by_cases g : s.startPos.next h = s.endPos
    · simp only [dite_eq_left g]
    · simp only [dite_eq_right g]

def first (c : Char) := c == 'a' || c == '界'
def leftP (c : Char) : Bool := decide (c.toNat < 128)
def rightP (c : Char) := 900 ≤ c.toNat && c.toNat < 1400 || c.toNat ≥ 0x1f600

def original (s : String) : Nat :=
  match ParseIt.Parser.parseString (ε := Error.Trivial)
    ((tokenFilter first *> tokenFilter leftP) <|> (tokenFilter first *> tokenFilter rightP)) s with
  | .ok c => c.toNat
  | .error _ => 1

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
theorem observedAll : original = observed := by
  funext s
  exact three_filter first leftP rightP Char.toNat 1 s

def direct (s : String) : Nat :=
  directSlice first leftP rightP Char.toNat 1 s.toSlice

theorem directAll : original = direct := by
  funext s
  rw [observedAll]
  exact directSlice_correct first leftP rightP Char.toNat 1 s.toSlice

/-- The ten cases include empty and single-character texts, a wrong
    prefix, ASCII successes, second-branch successes with two- and
    four-byte characters, and failure after a matching prefix. The
    first token can be multibyte and the unconsumed suffix varies. -/
def generate (i : Nat) : String :=
  let k := i % 10
  let j := (i / 10) * 137 + i
  let a := if k == 2 then 'z' else if j % 5 < 2 then '界' else 'a'
  let b := if k < 5 then Char.ofNat (33 + j % 94)
            else if k < 7 then Char.ofNat (900 + j % 500)
            else if k < 9 then Char.ofNat (0x1f600 + j % 80)
            else Char.ofNat (1400 + j % 300)
  if k == 0 then "" else if k == 1 then "".push a
  else (("".push a).push b).push (Char.ofNat (32 + j % 91))

def run (f : String → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc => run f i ((31*acc + f (generate i) + 13) % 1000003)

def raw (n : Nat) := run original n 17
def one (n : Nat) := run combined n 17
def two (n : Nat) := run observed n 17
def three (n : Nat) := run direct n 17
def construction (n : Nat) := run String.utf8ByteSize n 17

theorem whole : raw = one ∧ raw = two ∧ raw = three := by
  unfold raw one two three
  exact ⟨by rw [combinedAll], by rw [observedAll], by rw [directAll]⟩
#print axioms whole

end ParseWork
