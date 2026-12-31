/- SPDX-License-Identifier: AGPL-3.0-only -/

/-- Choose at runtime so the generic Array.push and a typed callback share
    the same indirect call. Both must store UInt16 as a tagged element. -/
def closureWord (n : Nat) : Nat :=
  let fs : Array (Array UInt16 → UInt16 → Array UInt16) :=
    #[Array.push, fun xs x => xs.push (x + 1)]
  (fs[n % 2]! #[] n.toUInt16)[0]!.toNat

#guard closureWord 42 == 42
#guard closureWord 41 == 42
#guard closureWord 65535 == 0
#guard closureWord 65538 == 2

/-- Keep List.map polymorphic using a reducible result type. The generic
    worker stores the result of a typed callback in the list. -/
def closureResult (n : Nat) : Nat :=
  let fs : Array (Nat → UInt8) := #[Nat.toUInt8, fun x => (x + 1).toUInt8]
  (([n].map (β := Id UInt8) fs[n % 2]!).headD 0).toNat

#guard closureResult 42 == 42
#guard closureResult 41 == 42
#guard closureResult 255 == 0
#guard closureResult 258 == 2

/-- A pair makes the extra Subtype.val projection observable. -/
def attachedField (n : Nat) : Nat :=
  match (some (n, n + 1)).attach with
  | some v => v.val.2
  | none => 0

example : attachedField 41 = 42 := rfl
