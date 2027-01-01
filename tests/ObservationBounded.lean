-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationBounded

set_option autoImplicit false
namespace BitLengthTest
open Lean Meta Elab Command Sinter.Elab

def chunk (n : Nat) := Nat.pow 2 ((n.log2.div 2).add 1)
def bucket (n : Nat) := 2 ^ n.log2
def third (n : Nat) := 2 ^ (n.log2 / 3 + 2)
def mix (n k : Nat) := k + chunk n

run_cmd do
  for name in [``mix,``bucket,``third] do
    ObservationSynthesis.discover [ObservationBounded.strategy] (mkIdent name)

example : chunk = chunk_bounded := chunk_bounded_correct
example : bucket = bucket_bounded := bucket_bounded_correct
example : third = third_bounded := third_bounded_correct

-- Includes zero, either side of each generated cut, the fast-path
-- ceiling, the unbounded tail and a result larger than one word.
#guard (List.range 80).all fun i =>
    [2^i-1,2^i,2^i+1].all fun n =>
      chunk n == chunk_bounded n && bucket n == bucket_bounded n &&
      third n == third_bounded n

def badBase (n : Nat) := 3 ^ (n.log2 / 3)
def varied (n d : Nat) := 2 ^ (n.log2 / d)
def zeroDiv (n : Nat) := 2 ^ (n.log2 / 0)
def call (f : Nat → Nat) (n : Nat) := 2 ^ ((f n).log2 / 2)
def high (n : Nat) := 2 ^ (n.log2 + 99)
def callback (xs : List Nat) := xs.foldl (fun a n => a + 2 ^ n.log2) 0

run_cmd do
  for n in [``badBase,``varied,``zeroDiv,``call,``high,``callback] do
    ObservationSynthesis.discover [ObservationBounded.strategy] (mkIdent n)
    if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? n).isSome then
      throwError "unexpected transformation {n}"

-- No dependence on a local ordering instance for threshold decisions.
section
local instance : LT Nat := ⟨fun _ _ => False⟩
def localOrder (n : Nat) := Nat.pow 2 (n.log2.div 4)
run_cmd ObservationSynthesis.discover [ObservationBounded.strategy] (mkIdent ``localOrder)
example : localOrder = localOrder_bounded := localOrder_bounded_correct
end

end BitLengthTest
