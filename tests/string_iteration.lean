/- SPDX-License-Identifier: AGPL-3.0-only -/
def charSum (s : String) : Nat := Id.run do
  let mut sum := 0
  let mut count := 0
  let mut ascii := 0
  for c in s do
    if c == '!' then break
    sum := sum + c.toNat
    count := count + 1
    if c.toNat < 128 then ascii := ascii + 1
  return sum + 7 * count + 11 * ascii

def charOption (s : String) : Option Nat := do
  let mut sum := 0
  let mut count := 0
  for c in s do
    if c == '#' then failure
    if c == '!' then break
    sum := sum + c.toNat
    count := count + 1
  return sum + 7 * count

def charChecked (s : String) : Nat :=
  (charOption s).getD 77

def charPush (s : String) := s.push '🚀'

def charPair (s : String) : Nat := Id.run do
  let z : MProd Nat (MProd Nat Nat) := ⟨0,⟨0,0⟩⟩
  let result ← ForIn.forIn s z fun c st => do
    if c == '!' then return .done st
    return .yield ⟨st.fst + c.toNat,
      ⟨st.snd.fst + 1, st.snd.snd + (if c.toNat < 128 then 1 else 0)⟩⟩
  return result.fst + 7 * result.snd.fst + 11 * result.snd.snd

def choices := #["", "a", "λ", "東京", "🐟"]
def charLookup (s : String) : Nat :=
  choices[s.utf8ByteSize % choices.size]!.utf8ByteSize

def charGuard (s : String) : Option Nat := do
  let mut n := 0
  for c in s do
    guard (c != '#')
    n := n + c.toNat + 7
  return n

def checkedGuard (s : String) : Nat := (charGuard s).getD 77

def charLength (s : String) : Nat := s.length
