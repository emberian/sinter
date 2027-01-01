-- SPDX-License-Identifier: AGPL-3.0-only
/-! Independent list clients used unchanged by stock Lean and Sinter.
None of the entries mentions any optimization rules or producers' laws. -/
set_option autoImplicit false
def numbers (n : Nat) := ((List.range n).map fun i => i+9).filter fun i => i%3 == 0
def sizeOfNumbers (xs : List Nat) := xs.length
def tally (n : Nat) := sizeOfNumbers (numbers n)
def first (n : Nat) := ((List.range n).filter fun i => i%193 == 177).head?.getD 5
def nested (n : Nat) := ((List.range n).flatMap fun i => List.replicate (i%5) (i+1)).length
def codes (n : Nat) := ((List.range n).map fun i => i*i+i).reverse.length

def main (xs : List String) : IO Unit := do
  let n := ((xs.drop 1).headD "0").toNat!
  let v := match xs.headD "codes" with
    | "tally" => tally n
    | "first" => first n
    | "nested" => nested n
    | _ => codes n
  IO.println v
