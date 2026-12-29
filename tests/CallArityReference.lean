-- SPDX-License-Identifier: AGPL-3.0-only

def stateStep (s x : Nat) := Nat.add s x

def foldlState (n seed : Nat) : Nat :=
  (List.range n).foldl (fun (prior : Nat → Nat) i => stateStep (prior i)) (stateStep seed) 7

/-- A separately compiled oracle using Lean's ordinary List.foldl. -/
def main (args : List String) : IO Unit := do
  for n in args do
    IO.println (foldlState n.toNat! 11)
