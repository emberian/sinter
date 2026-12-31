-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationRecipe
import Sinter.Perceus.ObservationFlow

/-! Index questions by execution site. Retain the aggregate demand separately
from the demand at this caller. Invalid flow cannot justify a narrow result.
Rebuild after a table edit, including ordinal or binder changes. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationPlanner
open ObservationRecipe ObservationFlow

structure Index where
  graph : ObservationGraph.Graph
  flow : Option Solution
  requests : Array Request
  byBinder : Std.HashMap (Nat × AnfVar) (Option Nat)

/-- A binder name is an optional convenience for passes with a separate
    no-shadow check. Multiple sites never silently resolve to the first. -/
def analyze (m : AnfModule) (exports : List Nat := []) : Index := Id.run do
  let g := ObservationGraph.build m exports
  let requests := fromGraph g m
  let mut byBinder := ∅
  for h : i in [:requests.size] do
    let r := requests[i]
    let k := (r.caller,r.binder)
    byBinder := Std.HashMap.insert byBinder k
      (if Std.HashMap.contains byBinder k then none else some i)
  return ⟨g,solve? g,requests,byBinder⟩

def Index.find? (a : Index) (caller x producer : Nat) (args : List AnfAtom) :
    Option Request := do
  let some i ← a.byBinder[(caller,x)]? | none
  let r ← a.requests[i]?
  guard (r.caller == caller && r.binder == x && r.key.producer == producer && r.args == args)
  return r

structure DemandPair where
  here : Demand
  publicResult : Demand
  deriving Repr, DecidableEq

def Index.demand (a : Index) (r : Request) : DemandPair :=
  match a.flow with
  | none => ⟨.all,.all⟩
  | some s =>
    if s.graph.calls[r.call]?.any fun c =>
        c.caller == r.caller && c.callee == r.key.producer && c.result == some r.binding &&
        c.site == r.site then
      ⟨s.call r.call,s.result r.key.producer⟩
    else ⟨.all,.all⟩

/-- One possible cut of an observer, indexed by the producer execution
    supplying a distinguished argument. Keep blocked alternatives visible. -/
structure Cut where
  request : Request
  input : Nat
  adjacent : Bool
  ready : Bool
  capture : Option Capture

/-- An observer receiving two calls has one decision, even if it has two
    producer requests. The earlier cut may need the later result. The
    later cut can instead accept the earlier result as ordinary input.
    A repeated operand still names just one execution. -/
def Index.cuts (a : Index) (ds : Array AnfFunDecl) : Array (Array Cut) := Id.run do
  let mut groups := Array.replicate a.graph.calls.size #[]
  for r in a.requests do
    for u in r.uses do
      if u.env.isEmpty then continue
      let cut : Cut := ⟨r,u.input,u.site == r.site+1,u.readyAt a.graph r.site,
        r.capture? a.graph ds⟩
      groups := groups.modify u.call (·.push cut)
  return groups

/-- Adjacent, local, layout-compatible and with no residual use. This
    grants permission to try inlining. The inline pass itself checks
    applicability and supplies the simulation. -/
def Cut.target? (xs : Array Cut) : Option Capture := do
  let x ← xs.find? fun x => x.adjacent && x.capture.isSome
  x.capture

end Sinter.Perceus.ObservationPlanner
