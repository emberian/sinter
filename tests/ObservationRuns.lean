-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationRuns

set_option autoImplicit false
namespace RunTest
open Sinter.Core.Observation.Runs Sinter.Elab Lean Meta Elab Command

-- Independent implementation of the three cases. The matcher may
-- recover the collapse law without a registration or a particular name.
def compact {α : Type} [DecidableEq α] (xs : Array α) : Array α :=
  match xs.toList with
  | [] => #[]
  | [x] => #[x]
  | x::y::ys => ((y::ys).foldl (fun p z =>
    if p.1 = z then (z,p.2) else (z,p.2.push z)) (x,#[x])).2

def summarize (xs : Array Nat) : Nat :=
  let values := compact xs
  values.foldl (fun h x => h*31 + x) values.size

def chars (xs : Array Char) : Array Char := compact xs

-- Each near miss changes exactly one case. A sample check on the
-- empty array, or even several concrete arrays, cannot establish the law.
def badEmpty (xs : Array Nat) : Array Nat :=
  match xs.toList with
  | [] => #[7]
  | x::ys => (ys.foldl advance (x,#[x])).2
def badOne (xs : Array Nat) : Array Nat :=
  match xs.toList with
  | [] => #[]
  | [_] => #[]
  | x::ys => (ys.foldl advance (x,#[x])).2
def badMany (xs : Array Nat) : Array Nat :=
  match xs.toList with
  | [] => #[]
  | [x] => #[x]
  | x::ys => (ys.foldl (fun p z => (z,p.2.push z)) (x,#[x])).2

def badA (xs : Array Nat) := badEmpty xs
def badB (xs : Array Nat) := badOne xs
def badC (xs : Array Nat) := badMany xs

private def testPlan (n target : Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo n | throwError "missing client"
  unless ObservationRuns.candidate (← getEnv) d do throwError "missed the producer in {n}"
  let (v,pf) ← ObservationRuns.plan d
  if v.getUsedConstants.contains ``compact || !v.getUsedConstants.contains ``compress then
    throwError "unexpected plan {v}"
  if n == ``summarize then
    let .lam _ _ (.letE _ _ _ _ _) _ := v | throwError "lost the strict let"
  addDecl (.defnDecl {name := target,levelParams := [],type := d.type,value := v,hints := .abbrev,safety := .safe})
  let type ← mkEq (mkConst n) (mkConst target)
  addDecl (.thmDecl {name := target.appendAfter "_link",levelParams := [],type,value := pf})

run_cmd liftTermElabM do
  testPlan ``summarize `RunTest.fused
  testPlan ``chars `RunTest.charRuns
  for n in [``badA,``badB,``badC] do
    let .defnInfo d ← getConstInfo n | throwError "missing control"
    unless ObservationRuns.candidate (← getEnv) d do throwError "control skipped early"
    if (← observing? (ObservationRuns.plan d)).isSome then throwError "accepted {n}"
  unless (← collectAxioms ``compress).isEmpty do throwError "unexpected target axiom"

example : summarize = fused := fused_link
example : chars = charRuns := charRuns_link
#guard compress (#[] : Array Nat) == #[]
#guard compress #[2^70] == #[2^70]
#guard compress #[3,3,1,1,1,3,4,4] == #[3,1,3,4]
#guard compress #['α','α','β','γ','γ','α'] == #['α','β','γ','α']
end RunTest
