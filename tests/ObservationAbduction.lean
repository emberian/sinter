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
