-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
namespace ConstructorTest
open Lean Meta Elab Command Sinter.Elab

inductive Term where
  | lit (a : Nat)
  | plus (a b : Term)

def eval : Term → Nat
  | .lit x => x
  | .plus l r => eval l + eval r

def sum (x : Nat) :=
  let t := Term.plus (.lit x) (.lit 13)
  eval t
optimize_observations sum as quick
example : sum = quick := quick_link
example (x : Nat) : quick x = x+13 := rfl

structure Row where
  data : Array Nat
  count : Nat

-- Projecting a shared record can keep the old record live across an
-- otherwise destructive update. This pass leaves projections alone.
def project (r : Row) := (Row.mk r.data r.count).count

def unknown (x : Term) := eval x
def callback (f : Nat → Nat) (x : Nat) := eval (.lit (f x))
opaque query : Term → Nat
def blackBox (x : Nat) := query (.lit x)

run_cmd liftTermElabM do
  let .defnInfo result ← getConstInfo ``quick | throwError "missing worker"
  if (result.value.find? fun e =>
      e.isConstOf ``Term.lit || e.isConstOf ``Term.plus || e.isConstOf ``eval).isSome then
    throwError "interpreter or syntax retained"
  for name in [``unknown,``callback,``blackBox,``project] do
    let .defnInfo d ← getConstInfo name | throwError "missing client"
    if (← observing? (ObservationConstructors.plan d)).isSome then
      throwError "specialized opaque or higher-order client {name}"
end ConstructorTest
