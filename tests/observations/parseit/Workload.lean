-- SPDX-License-Identifier: AGPL-3.0-only
import Subject

/-! The original dynamic workload has no optimizer imports, alternative
    implementations or optimization directives. -/
set_option autoImplicit false
namespace ParseWork
open ParseIt Std

def first (c : Char) := c == 'a' || c == '界'
def leftP (c : Char) : Bool := decide (c.toNat < 128)
def rightP (c : Char) := 900 ≤ c.toNat && c.toNat < 1400 || c.toNat ≥ 0x1f600

def original (s : String) : Nat :=
  match ParseIt.Parser.parseString (ε := Error.Trivial)
    ((tokenFilter first *> tokenFilter leftP) <|> (tokenFilter first *> tokenFilter rightP)) s with
  | .ok c => c.toNat
  | .error _ => 1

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

def pool : Nat → List String → List String
  | 0, ss => ss
  | i+1, ss => pool i (generate i :: ss)

def consume (f : String → Nat) (xs : List String) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc =>
    let next := xs.foldl (fun a s => (31*a + f s + 13) % 1000003) acc
    consume f xs i next

def rawB (n : Nat) := consume original (pool 4000 []) n 17

end ParseWork
