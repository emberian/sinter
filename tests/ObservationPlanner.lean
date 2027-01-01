-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationPlanner
import Sinter.Elab.Schedule

set_option autoImplicit false
namespace Sinter.Perceus.ObservationPlanner.Tests
open ObservationCheck ObservationOptimize

private def row (xs : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "row", params := xs.map (·,.owned), body, nextFreshId := 8}

private def fold : Fold := ⟨1,.mul,.add⟩

private def program (stride : UInt64) : AnfModule := ⟨[
  row [0,1] (client 1 2), row [0,1] (producer 1 stride),
  row [0] (observer 2 fold), row [0,1] (.tailCall 0 [.var 0,.var 1])],3⟩

private def request (m : AnfModule) := (analyze m).find? 0 2 1 [.var 0,.var 1]

#guard (request (program 0)).any fun r =>
  let q := decideAt defaultPolicy (program 0).funcs r
  q.trace.length == 2 && q.trace[0]!.selected && !q.trace[1]!.selected &&
  q.pick.any fun p => Uplift.fits p.worker.body (worker 0 0 fold true)

#guard (request (program 2)).any fun r =>
  let ds := (program 2).funcs
  let stale := proposals (program 0).funcs r
  let q := rank defaultPolicy ds r stale
  q.pick.isNone && q.trace.length == 2 && q.trace.all (·.rejected.isSome)

#guard (analyze (program 2)).find? 0 2 1 [.var 1,.var 0] |>.isNone
#guard (analyze (program 2)).find? 0 2 0 [.var 0,.var 1] |>.isNone
#guard Uplift.fits (run (program 0) .size).funcs[0]!.body (client 1 2)
#guard Uplift.fits (run (program 2)).funcs[0]!.body (worker 0 2 fold false) &&
  evalPureModule 64 (run (program 2)) [.scalar 2,.scalar 3] == some (.scalar 18)

-- The actual scheduler uses the selected worker. A materializing fallback
-- on this input would require more than a trillion internal nodes.
#guard match Elab.prepare (Elab.start (program 0)) .observe with
  | .ok p => Uplift.fits p.anf.funcs[0]!.body (worker 0 0 fold true) &&
      evalPureModule 512 p.anf [.scalar 40,.scalar 1] == some (.scalar 1099511627776)
  | .error _ => false

private def shadow : AnfModule := ⟨[
  row [0] (.letVal 1 (.directCall 1 [.var 0])
    (.letVal 1 (.directCall 1 [.var 0]) (.ret (.var 1)))), row [0] (.ret (.var 0))],0⟩

#guard (analyze shadow).requests.size == 2 && ((analyze shadow).find? 0 1 1 [.var 0]).isNone

private def deep : AnfModule := ⟨[
  row [0] (.letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.projField 1 0)
      (.letVal 3 (.projField 2 1) (.ret (.var 3))))),
  row [0] (.ret (.var 0))],0⟩

#guard (Elab.showRequests deep).contains "paths .1.2, aggregate .1.2"

private def two : AnfModule := ⟨[
  row [0] (.letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.directCall 2 [.var 0]) (.tailCall 3 [.var 1,.var 2]))),
  row [0] (.ret (.var 0)),
  row [0] (.letVal 1 (.ctorBox 9 [.var 0]) (.ret (.var 1))),
  row [0,1] (.letVal 2 (.projField 1 0)
    (.letVal 3 (.prim .add (.var 0) (.var 2)) (.ret (.var 3))))],0⟩

#guard Id.run do
  let groups := (analyze two).cuts two.funcs.toArray
  let some xs := groups[2]? | return false
  let [l,r] := xs.toList | return false
  let some c := Cut.target? xs | return false
  return !l.ready && r.ready && l.request.call != r.request.call &&
    c.key == (2,3,1) && c.args == [.var 0,.var 1]

#guard exposure two == [(0,3,[2,3])]
#guard (ObservationSearch.measure (capture two).out.funcs).calls <
  (ObservationSearch.measure two.funcs).calls &&
  evalPureModule 64 (capture two).out [.scalar 12] == some (.scalar 24)
#guard (ObservationSearch.measure (capture two {limit := 0}).out.funcs).calls ==
  (ObservationSearch.measure two.funcs).calls

def bump (x : Nat) := x + 1
def twice (x : Nat) := bump (bump x)
#sinter_requests twice
#sinter_orders twice
#sinter_schedule twice do
  observe
  capture
  virtualize
  narrow
  perceus_borrows
  lower_ssa
  emit_certified

end Sinter.Perceus.ObservationPlanner.Tests
