-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.Inspect
import Sinter.Perceus.ObservationForward
import Sinter.Perceus.ObservationAudit
import Sinter.Perceus.ObservationPaths

/-! Inspect observation requests on the actual erased expression, before
specialization. Show the reason for a fallback as well as positive matches. -/
set_option autoImplicit false
namespace Sinter.Elab
open Lean Lean.Elab Command Sinter.Perceus

private def demandText (d : ObservationFlow.Demand) : String :=
  if d.whole then "whole" else if d.dead then "dead"
  else (if d.tag then "tag+" else "") ++ "mask=" ++ toString d.fields

private def pathText (d : ObservationPaths.Demand) : String :=
  if d.whole then "whole" else if d.dead then "dead" else
  let path := fun (xs : List Nat) => String.join (xs.map fun i => s!".{i+1}")
  String.intercalate "+" (d.paths.map path ++ d.tags.map (fun p => path p ++ ".tag"))

def showRequests (m : AnfModule) : String := Id.run do
  let a := ObservationPlanner.analyze m
  let paths := ObservationPaths.solve? a.graph
  let ds := m.funcs.toArray
  let name := fun i : Nat => (ds[i]?.map (·.name)).getD s!"#{i}"
  let forward := a.flow.any fun s => s.forward?.isSome
  let mut lines := #[s!"{a.requests.size} bound calls, demand checked={a.flow.isSome}, forward checked={forward}, paths checked={paths.isSome}"]
  for r in a.requests do
    let d := a.demand r
    let shape := match r.route with
      | .materialize reason => "materialize " ++ ((reprStr reason).splitOn "." |>.getLast?.getD "?")
      | .scalar => "scalar"
      | .scalarTail => "scalar tail"
      | .both => "pair"
    let observers := String.intercalate ", " (r.key.observers.map name)
    let verdict := if r.scalarTail?.isSome then
        let q := ObservationOptimize.decideAt ObservationOptimize.defaultPolicy m.funcs r
        if q.pick.isSome then "checked candidate"
        else if q.trace.isEmpty then "no tree rule"
        else if q.trace.all (·.rejected.isSome) then "validation failed" else "keep by cost"
      else "inspect only"
    let detail := match paths with
      | none => ""
      | some s =>
        let here := s.call r.call
        if here.whole || here.dead then "" else
          s!"  paths {pathText here}, aggregate {pathText (s.result r.key.producer)}"
    lines := lines.push <| s!"{name r.caller}@{r.site} {name r.key.producer} → [{observers}]" ++
      s!"  {shape}  here {demandText d.here}, aggregate {demandText d.publicResult}{detail}  {verdict}"
  let groups := a.cuts ds
  for h : i in [:groups.size] do
    let xs := groups[i]
    if xs.isEmpty then continue
    let status := xs.toList.map fun x =>
      let state := if !x.ready then "unavailable" else if x.capture.isNone then "blocked"
        else if x.adjacent then "adjacent" else "ready"
      s!"arg {x.input} from @{x.request.site} {state}"
    lines := lines.push s!"observer call {i}  {String.intercalate ", " status}"
  return String.intercalate "\n" lines.toList

elab "#sinter_requests " id:ident : command => do
  let i ← reflectInput id
  logInfo m!"{i.name}\n{showRequests i.raw}"

private def costLine (c : ObservationSearch.Cost) : String :=
  s!"{c.calls} calls, {c.alloc} allocations, {c.code} nodes, {c.pressure} peak live names"

private def auditLines (m : AnfModule) (stage : String) : String := Id.run do
  let a := ObservationAudit.inspect m
  let c := a.population
  let mut lines := #[s!"{stage} static sites · {costLine a.baseline}"]
  lines := lines.push s!"direct {c.calls}, bound {c.bound}, unresolved bound {c.unchecked}, joins {c.joins}"
  lines := lines.push s!"demand checked={c.demandChecked}, below whole {c.narrow}"
  for (route,n) in c.routes do
    let label := match route with
      | .materialize reason => (reprStr reason).splitOn "." |>.getLast?.getD "?"
      | .scalar => "scalar"
      | .scalarTail => "scalar tail"
      | .both => "pair"
    lines := lines.push s!"  {label} {n}"
  for (k,n) in c.residuals do
    lines := lines.push s!"  residual use · {k} {n}"
  lines := lines.push s!"tree alternatives {a.treeOffers}, validated {a.treeValidated}"
  lines := lines.push <| s!"environment calls {c.captureGroups}, ready {c.available}, adjacent {c.adjacent}, " ++
    s!"including recursive {c.recursive} and oversized {c.tooLarge}"
  for t in a.trials do
    let names := (t.rows.take 8).map fun i => (m.funcs[i]?.map (·.name)).getD s!"#{i}"
    lines := lines.push s!"  {t.label} changed {t.rows.length} bodies {names} · {costLine t.cost}"
  for t in a.estimates do
    let label := (a.trials[t.id+1]?.map (·.label)).getD "?"
    let verdict := if t.selected then "selected" else if t.probing then "explore" else "declined"
    lines := lines.push s!"  capture {label} {verdict}, score {t.score.getD 0} vs {ObservationSearch.Policy.speed.weights.score a.baseline}"
  return String.intercalate "\n" lines.toList

/-- Two independent snapshots. The second starts after one specialization
    step. Neither changes the user's selected schedule. -/
elab "#sinter_audit " id:ident : command => do
  let i ← reflectInput id
  let opt := Perceus.Specialize.optimizeAnf i.raw {}
  logInfo m!"{i.name}\n{auditLines i.raw "erased"}\n{auditLines opt "specialized"}"

end Sinter.Elab
