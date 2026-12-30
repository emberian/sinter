-- SPDX-License-Identifier: AGPL-3.0-only
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

-- Exhaustively compare a four-NAND XOR circuit against its specification.
def nand (a b : Bool) := !(a && b)
def xorCircuit (a b : Bool) :=
  let g := nand a b
  nand (nand a g) (nand b g)
def countBits (x : Nat) := (List.range 8).foldl (fun a i => xorCircuit a (x.testBit i)) false
def parityCheck := (List.range 256).all fun x =>
  countBits x == (List.range 8).foldl (fun a i => xor a (x.testBit i)) false
example : parityCheck = true := by decide +kernel

-- A satisfying assignment to this CNF would have to set b both ways.
def cnf (a b : Bool) := (a || b) && (!a || b) && (a || !b) && (!a || !b)
example : [true,false].all (fun a => [true,false].all fun b => !cnf a b) = true := by decide
