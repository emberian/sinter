-- SPDX-License-Identifier: AGPL-3.0-only

structure State where
  pos : Int
  velocity : Int
  drift : Int

def advance (s : State) (delta : Int) : State :=
  ⟨s.pos + s.velocity, 2 * s.velocity + delta, s.drift - delta⟩

-- The state is read by both members of the SCC. The seed can be boxed.
mutual
  def high : State → Nat → Int
    | s, 0 => s.pos + s.drift
    | s, n+1 => max (low (advance s 1) n) (low (advance s (-1)) n)
  def low : State → Nat → Int
    | s, 0 => s.pos - s.velocity
    | s, n+1 => min (high (advance s 2) n) (high (advance s (-2)) n)
end

def main (args : List String) : IO Unit := do
  let x := ((args.head?.getD "").toInt?).getD (-3)
  let s := State.mk x (x+1) (-x)
  IO.println (high s 7)
  IO.println (low s 7)
