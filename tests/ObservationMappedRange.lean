-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
namespace MappedRangeTest

def sample (x : Nat) := x*3+1
def corpus (k : Nat) :=
  let seed := sample k
  let xs := (List.range (k%19)).map fun i => sample (seed+i)
  let (a,b,_) := xs.foldl (fun (u,v,prev) x =>
    let h := x%5 == 0
    (if h != prev then u+1 else u, if h then v+x else v, h)) (0,0,false)
  a*31+b

def shared (n : Nat) :=
  let xs := (List.range n).map sample
  xs.foldl (· + ·) 0 + xs.length

def delayed (n : Nat) :=
  let xs := (List.range n).map sample
  (List.range n).foldl (fun s _ => xs.foldl (· + ·) s) 0

open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``corpus | failure
  let (v,h) ← ObservationMappedRange.plan d
  Lean.addDecl (.defnDecl {name := `MappedRangeTest.faster,levelParams := [],type := d.type,
                            value := v,hints := .abbrev,safety := .safe})
  let t ← mkEq (mkConst ``corpus) (mkConst `MappedRangeTest.faster)
  Lean.addDecl (.thmDecl {name := `MappedRangeTest.link,levelParams := [],type := t,value := h})
  -- Count occurrences, not just physically distinct subexpressions.
  let rec count : Expr → Nat
    | .app a b | .lam _ a b _ | .forallE _ a b _ => count a + count b
    | .letE _ t a b _ => count t + count a + count b
    | .mdata _ e | .proj _ _ e => count e
    | e => if e.isConstOf ``Sinter.Core.Observation.MappedRange.walk then 1 else 0
  unless count v == 1 do throwError "expected exactly one traversal"
  if (v.find? (·.isConstOf ``List.map)).isSome then throwError "mapped list survived"
  for name in [``shared,``delayed] do
    let .defnInfo bad ← getConstInfo name | failure
    if (← observing? (ObservationMappedRange.plan bad)).isSome then
      throwError "should not move a shared or delayed producer"

example : corpus = faster := link

end MappedRangeTest
