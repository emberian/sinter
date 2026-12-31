/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.ObservationSearch
import Sinter.Perceus.ObservationRecipe

set_option autoImplicit false
namespace Sinter.Perceus.ObservationSearch.Tests
open ObservationRecipe

private def fn (body : AnfExp) (name := "entry") : AnfFunDecl :=
  {name, params := [], body}

private def result : AnfExp := .ret (.scalar 42)
private def base := [fn (.letVal 0 (.ctorBox 0 [.scalar 42])
    (.letVal 1 (.projField 0 0) (.drop 0 (.ret (.var 1)))))]

-- Same returned scalar via an in-place branch or a new worker.
private def branch : Draft String :=
  {item := "inline", rows := [fn (.ifScalar (.scalar 1) result result)]}
private def recipe : Recipe :=
  {request := default, worker := fn result "worker", inputSlots := []}
private def viaWorker (r : Recipe) : Draft String :=
  {item := "worker", rows := fn (.tailCall 1 []) :: r.workers}
private def call := viaWorker recipe
private def choices := [branch, call]

#guard measure base == {alloc := 1, words := 2, rc := 1, code := 4, pressure := 2, area := 4}
#guard measure branch.rows == {branches := 1, code := 3}
#guard measure call.rows == {calls := 1, code := 2}
#guard (select .speed base choices).pick == some "inline"
#guard (select .size base choices).pick == some "worker"
#guard (select .speed base choices).frontier == ["inline", "worker"]
-- Account for both generated workers, so this ties the existing region on size.
#guard (select .size branch.rows [viaWorker {recipe with more := some (fn result "more")}]).pick == none

-- Pressure must include compact names, distant live names, shadowing,
-- and free variables of other arms even when only one arm executes.
private def wide := fn (.cases 2 [.mk 0 false [8] (.tailCall 1 [.var 8, .var 123456789])]
  (some (.letVal 2 (.atom (.var 1030)) (.ret (.var 2)))))
#guard measure [wide] == {calls := 1, branches := 1, code := 4, pressure := 3, area := 7}

private def deny : Draft String :=
  {item := "illegal", rejected := some "escaped alias", credit := 999, rows := []}
private def profitable : Draft String := {call with credit := 20}
private def more : Draft String := {branch with credit := 40}
private def direct := [fn result]
private def queue := select {Policy.speed with probes := 1} direct [deny, profitable, more]
#guard queue.pick == none && queue.frontier == [] && queue.explore == ["inline"]
#guard (queue.trace.map (·.dominatedBy)) == [none, some 0, some 0]
#guard (queue.trace.map (·.probing)) == [false, false, true]
#guard (queue.trace.map (·.rejected)) == [some "escaped alias", none, none]
-- Price the opportunity explicitly. Even the largest credit cannot override denial.
private def opt := select {Policy.speed with opportunityWeight := 1, limit := 2}
  direct [deny, profitable, more]
#guard opt.pick == some "worker" && opt.truncated && opt.trace.length == 2
#guard (opt.trace.map (·.score)) == [none, some (-14)]
#guard (select {Policy.speed with limit := 0} base choices).pick == none

-- No mixing static proxies and profile counters, and no hint required on rejection.
private def byInstructions : Policy :=
  {weights := {instructions := 1}, baselineHint := some {instructions := 33}}
private def measuredCall : Draft String := {call with hint := some {instructions := 8}}
private def measuredBranch : Draft String := {branch with hint := some {instructions := 20}}
private def profile := select byInstructions base [deny, measuredCall, measuredBranch]
#guard profile.profiled && profile.pick == some "worker" && profile.frontier == ["worker"]
#guard (profile.trace.map (·.dominatedBy)) == [none, none, some 2]
-- Equal objective, more retained memory. The earlier draft loses even
-- though this policy ignores memory.
private def expensive : Draft String :=
  {branch with hint := some {instructions := 8, peakBytes := 1024}}
#guard (select byInstructions base [expensive, measuredCall]).pick == some "worker"
private def partialProfile := select byInstructions base [deny, measuredCall, branch]
#guard !partialProfile.profiled && partialProfile.pick == none && partialProfile.baseline == measure base

end Sinter.Perceus.ObservationSearch.Tests
