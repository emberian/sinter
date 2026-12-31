-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationPlanner

set_option autoImplicit false
namespace Sinter.Perceus.ObservationAudit.Tests

private def row (e : AnfExp) : AnfFunDecl := {name := "test",params := [(0,.owned)],body := e}
private def caller : AnfFunDecl := row (.letVal 1 (.directCall 1 [.var 0]) (.ret (.var 1)))
private def a : AnfModule := ⟨[caller,row (.ret (.scalar 3))],0⟩
private def b : AnfModule := ⟨[caller,row (.ret (.scalar 4))],0⟩

-- Equal scores cannot certify an unchanged program.
#guard ObservationSearch.measure a.funcs == ObservationSearch.measure b.funcs &&
  changed a b == [1] && (changed a a).isEmpty
#guard let x := inspect a
  x.population.bound == 1 && x.population.unchecked == 0 &&
  x.population.routes == [(.materialize .residual,1)] &&
  x.population.residuals == [("return",1)] && x.treeOffers == 0 && x.selected.isNone && x.estimates.isEmpty

-- An ill-formed call is counted before the arity filter.
private def bad : AnfModule := ⟨[row (.letVal 1 (.directCall 1 []) (.ret (.var 1))),
  row (.ret (.var 0))],0⟩
#guard let c := census bad (ObservationPlanner.analyze bad)
  c.calls == 1 && c.bound == 1 && c.unchecked == 1 && !c.demandChecked

inductive Pair where
  | mk (x y : Nat)
def pack (x : Nat) := Pair.mk x 1
def usePair (k : Nat) : Pair → Nat
  | .mk x _ => Nat.add k x
def exampleCall (x : Nat) := usePair x (pack x)
#sinter_audit exampleCall

end Sinter.Perceus.ObservationAudit.Tests
