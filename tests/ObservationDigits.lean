-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDigits

set_option autoImplicit false
namespace DigitsTest
open Lean Meta Elab Command Sinter.Elab

def bits (n : Nat) : Nat → Bool
  | 0 => decide (n % 2 = 1)
  | k+1 => bits (n/2) k

def readBits : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | k+1,f => (if f 0 then 1 else 0) + 2 * readBits k (fun i => f (i+1))

def six (n : Nat) := readBits 6 (bits n)
def tooWide (n : Nat) := readBits 33 (bits n)
def reversed (n : Nat) := readBits 6 (fun i => bits n (5-i))
def changed (n : Nat) := readBits 6 (fun i => bits n i && i != 4)
def dynamic (n : Nat) := readBits n (bits n)

def digits (n : Nat) : Nat → Nat
  | 0 => n % 10
  | i+1 => digits (n/10) i

def decode : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => f 0 + 10 * decode k (fun i => f (i+1))

def decimal (x : Nat) := decode 3 (digits x)
def badBase (x : Nat) := decode 3 (fun i => if bits x i then 1 else 0)
def flags (x : Nat) := ((List.range 7).filter x.testBit).foldl (· + ·) 0
def biased (x : Nat) := ((List.range 7).filter x.testBit).foldl (· + ·) 1

run_cmd do
  for n in [``six, ``decimal] do
    ObservationSynthesis.discover [ObservationDigits.strategy] (mkIdent n)

example (x : Nat) : six x = x % 64 := congrFun six_digits_correct x
example (x : Nat) : decimal x = x % 1000 := congrFun decimal_digits_correct x
#guard decimal_digits (10^80+753) == 753

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``flags | throwError "expected flags"
  let (v,h) ← ObservationDigits.plan d
  let type ← mkEq (mkConst d.name) v
  addDecl (.thmDecl {name := `DigitsTest.sum, type, value := h,levelParams := []})
  for name in [``changed,``tooWide,``reversed,``dynamic,``badBase,``biased] do
    let .defnInfo src ← getConstInfo name | throwError "missing fixture"
    if (← observing? (ObservationDigits.plan src)).isSome then
      throwError "incorrect digit interpretation of {name}"

end DigitsTest
