-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFactor

set_option autoImplicit false
namespace FactorTest
def entry (x n : Nat) :=
  let chosen := if x % 2 == 0 then some (n+1) else none
  chosen.getD 7

factor_observation entry as direct
example : entry = direct := direct_link
#guard direct 0 199 == 200 && direct 1 19 == 7

-- The rule need not know the producer's body or constrain it at any
-- unobservable input. A different producer is a genuine client too.
example (x n : Nat) (p : Nat → Nat) (a : p 0 = n+1) (b : p 1 = 7) :
    p (x%2) = direct x n := direct_transport x n p a b
example (x n : Nat) :
    (if x % 2 == 0 then n + 1 else if x % 2 == 1 then 7 else x*n) = direct x n :=
  direct_transport x n (fun i => if i == 0 then n+1 else if i == 1 then 7 else x*n) rfl rfl

private theorem inherited : True :=
  Classical.choice (show Nonempty True from ⟨True.intro⟩)
def flip (b : Bool) (_ : True) := if b then 9 else 8
def select (x : Nat) :=
  let base := x / 17
  if base % 3 == 0 then 3 else flip (base % 2 == 0) inherited

factor_observation select as tree
example : select = tree := tree_link
#guard (List.range 500).all fun i => select i == tree i

open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  for name in [``tree, ``tree_transport] do
    unless (← collectAxioms name).isEmpty do
      throwError "abstract interface mentions an axiom"
  unless (← collectAxioms ``tree_link).contains ``Classical.choice do
    throwError "link lost a dependency"
  for n in [``select,``entry] do
    if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? n).isSome then
      throwError "factoring must not install a rule"
  -- A theorem from outside the allowed cone cannot be supplied even
  -- when no leaf would need it. Check rollback after a late conflict too.
  let rejects := fun dst laws => do
    let accepted ← try
      ObservationFactor.factor ``entry dst laws
      pure true
    catch _ => pure false
    if accepted || (← getEnv).contains dst then throwError "leaked result {dst}"
  rejects `FactorTest.bad #[``inherited]
  withoutModifyingEnv do
    addDecl (.thmDecl {name := `FactorTest.taken_link,levelParams := [],type := mkConst ``True,value := mkConst ``True.intro})
    rejects `FactorTest.taken #[]
    if (← getEnv).contains `FactorTest.taken_transport then throwError "leaked theorem"

end FactorTest
