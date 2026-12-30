-- SPDX-License-Identifier: AGPL-3.0-only

-- Both tags and boxed magnitudes are numeric values, not constructor objects.
def zigzag : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

def main (args : List String) : IO Unit := do
  let x := ((args.head?.getD "").toInt?).getD 0
  IO.println (zigzag x)
  IO.println (zigzag (-x))
  IO.println (x * (x - 1))
