-- SPDX-License-Identifier: AGPL-3.0-only
-- Exercise both immediates and limb arrays through the same case split.
def inspectSign : Int → String
  | .ofNat n => "plus " ++ toString n
  | .negSucc n => "minus " ++ toString (n + 1)

def main (args : List String) : IO UInt32 := do
  for arg in args do
    let some i := arg.toInt? | return 1
    IO.println (inspectSign i)
    IO.println i.natAbs
    IO.println (Int8.ofNat i.natAbs).toInt
    IO.println (Int16.ofNat i.natAbs).toInt
    IO.println (inspectSign (Int.divExact i 1 ⟨i,(Int.one_mul i).symm⟩))
    IO.println (Nat.divExact i.natAbs 1 (Nat.one_dvd _))
    IO.println (Nat.pow 2 (Nat.pred (i.natAbs % 130)))
  return 0
