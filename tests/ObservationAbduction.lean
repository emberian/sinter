-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAbduction
import tests.observations.Reuse
import tests.observations.Consumer

set_option autoImplicit false
namespace Trial
open Sinter.Core.Observation.Difference

def dense (n x : Nat) := Reuse.lookup (n+1) (fun i => i*x+5) (x%(n+1))
def openLookup (n x : Nat) := Reuse.lookup n (fun i => i*x+5) x
def reached (k i j n : Nat) := resume (push (push (seed k) i) j) n
def untouched (n : Nat) := n+1

#sinter_search dense
#sinter_search openLookup
#sinter_search reached
#sinter_search free
#sinter_search untouched
#sinter_search dense with_budget 0

synthesize_abductively dense as quick
example (n x : Nat) : quick n x = some (x%(n+1)*x+5) := rfl
def localLookup (n x : Nat) (_ : Reuse.Valid n x) := Reuse.lookup n (fun i => i*x+5) x
synthesize_abductively localLookup as byFact
example (n x : Nat) (h : Reuse.Valid n x) : byFact n x h = some (x*x+5) := rfl

-- Recheck in the original context, without the previous local hypothesis.
open Lean Elab Command Sinter.Elab.ObservationAbduction in
run_cmd liftTermElabM do
  for (name,budget,expected) in [
      (``dense,0,"exhausted"),(``openLookup,128,"conditional"),
      (``reached,128,"solved"),(``free,128,"conditional"),(``untouched,128,"no_match")] do
    let r ← Sinter.Elab.ObservationAbduction.inspect name budget
    unless (r.getObjValAs? String "status").toOption == some expected do
      throwError "{r.compress}"
  let r ← Sinter.Elab.ObservationAbduction.inspect ``openLookup
  unless (r.getObjValAs? Nat "attempts").toOption == some 1 do
    throwError "partial applications consumed a full offer trial"

end Trial

namespace Trial
def branch (n i : Nat) :=
  if i < n then Reuse.lookup n (fun x => x+1) i else Reuse.lookup n (fun x => x+2) i
#sinter_search branch
synthesize_abductively branch as oneArm
example (n i : Nat) :
    oneArm n i = if i < n then some (i+1) else Reuse.lookup n (fun x => x+2) i := rfl
#guard oneArm 3 1 == some 2 && oneArm 3 5 == none
def opposite (n i : Nat) :=
  if n ≤ i then none else Reuse.lookup n (fun x => x) i

section
-- The negative arm can use a provider with the complementary premise.
@[local sinter_supply] theorem validOf (n i : Nat) (h : ¬n ≤ i) :
    Reuse.Valid n i := Nat.lt_of_not_ge h
synthesize_abductively opposite as otherArm
example (n i : Nat) : otherArm n i = if n ≤ i then none else some i := rfl
end
end Trial

namespace Trial
-- The offer cannot fire even at argument values not yet known.
def impossible (n : Nat) := Reuse.lookup 0 (fun _ => n) 0
/-- error: no applicable offer (1 refuted) -/
#guard_msgs in
abduce_observation impossible as vacuous

section
-- Reject the vacuous route while retaining a usable alternative.
def first (n : Nat) := n + 3
@[local sinter_offer] theorem aNever (n : Nat) (h : False) :
    first n = 0 := h.elim
@[local sinter_offer] theorem bPossible (n : Nat) (_ : 0 < n) :
    first n = n + 3 := rfl
def caller (n : Nat) := first n
abduce_observation caller as possible
example (n : Nat) (h : 0 < n) : caller n = possible n := possible_sufficient n h

@[local sinter_offer] theorem cAlways (n : Nat) : first n = n + 3 := rfl
synthesize_abductively caller as direct
example : caller = direct := direct_correct

open Lean Elab Command in
run_cmd liftTermElabM do
  let read := Sinter.Elab.ObservationAbduction.inspect
  for (decl,status) in [(``impossible,"refuted"),(``caller,"solved")] do
    let r ← read decl
    unless (r.getObjValAs? String "status").toOption == some status &&
        (r.getObjValAs? Nat "refuted").toOption == some 1 do
      throwError "{r.compress}"
  let r ← Sinter.Elab.ObservationAbduction.inspect ``impossible 2
  unless (r.getObjValAs? String "status").toOption == some "exhausted" do
    throwError "a budget miss cannot refute a route"
end

section
-- A matching but unsupported dependent right-hand side keeps the
-- verdict inconclusive even if a different route is impossible.
def held (x : Nat) := x + 2
def guardedValue (x : Nat) (_ : x > 0) := x + 2
@[local sinter_offer] theorem neverHeld (x : Nat) (h : False) :
    held x = 0 := h.elim
@[local sinter_offer] theorem needsEvidence (x : Nat) (h : x > 0) :
    held x = guardedValue x h := rfl
def undecided (x : Nat) := held x

open Lean Elab Command in
run_cmd liftTermElabM do
  let r ← Sinter.Elab.ObservationAbduction.inspect ``undecided
  unless (r.getObjValAs? String "status").toOption == some "no_match" &&
      (r.getObjValAs? Nat "matched").toOption == some 2 &&
      (r.getObjValAs? Nat "refuted").toOption == some 1 do
    throwError "{r.compress}"
end

section
-- The impossibility of one supplier does not refute an open goal.
@[local sinter_supply] theorem badSupply (n x : Nat) (h : False) :
    Reuse.Valid n x := h.elim
abduce_observation openLookup as fromGoal
example (n x : Nat) (h : Reuse.Valid n x) :
    openLookup n x = fromGoal n x := fromGoal_sufficient n x h
end

-- A proof of equality alone would allow repeating f n four times.
def scalar (x : Nat) := x * x + x + x
@[sinter_offer] theorem unfoldScalar (x : Nat) : scalar x = x * x + x + x := rfl
def once (f : Nat → Nat) (n : Nat) := scalar (f n)
synthesize_abductively once as kept
example : once = kept := kept_correct

def ifTaken (f : Nat → Nat) (n : Nat) := if n = 0 then 0 else scalar (f n)
synthesize_abductively ifTaken as guarded
example : ifTaken = guarded := guarded_correct

open Lean in
run_cmd do
  let some (.defnInfo plain) := (← getEnv).find? ``kept | throwError "missing worker"
  let some (.defnInfo arm) := (← getEnv).find? ``guarded | throwError "missing worker"
  unless plain.value.bindingBody!.bindingBody!.isLet do throwError "lost argument share"
  let body := arm.value.bindingBody!.bindingBody!
  unless body.isAppOfArity ``ite 5 && body.appArg!.isLet do
    throwError "argument escaped its branch"
end Trial
