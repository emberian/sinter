-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.MonadUnbox

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ObservationStateTest
open Sinter.Perceus Sinter.Core.MonadUnbox

-- A small independent step consumes a pair, returning a new pair and
-- the old index. A caller of the loop sees only the final accumulator.
private def step : AnfFunDecl :=
  {name := "advance", nextFreshId := 6, params := [(0,.owned)]
   body := .cases 0 [.mk 0 false [1,2]
     (.letVal 3 (.prim .add (.var 1) (.scalar 1))
       (.letVal 4 (.ctorBox 0 [.var 3,.var 2])
         (.letVal 5 (.ctorBox 0 [.var 4,.var 1]) (.ret (.var 5)))))] none}

private def loop : AnfFunDecl :=
  {name := "sum", nextFreshId := 10, params := [(0,.owned),(1,.owned),(2,.owned)]
   body := .ifScalar (.var 1)
     (.cases 0 [.mk 0 false [3]
       (.letVal 4 (.directCall 0 [.var 3])
         (.cases 4 [.mk 0 false [5,6]
           (.letVal 7 (.prim .add (.var 2) (.var 6))
             (.letVal 8 (.prim .sub (.var 1) (.scalar 1))
               (.letVal 9 (.ctorBox 0 [.var 5]) (.tailCall 1 [.var 9,.var 8,.var 7]))))] none))] none)
     (.ret (.var 2))}

private def start : AnfFunDecl :=
  {name := "start", nextFreshId := 4, params := [(0,.owned),(1,.owned)]
   body := .letVal 2 (.ctorBox 0 [.var 0,.scalar 77])
     (.letVal 3 (.ctorBox 0 [.var 2]) (.tailCall 1 [.var 3,.var 1,.scalar 0]))}

private def source : AnfModule := ⟨[step,loop,start],2⟩
private def run := ObservationState.run closedIndependent stackFits
private def after := run source

-- Make the optimization an assertion. Equality alone would also hold
-- if the planner never succeeded.
#guard after.funcs.length > source.funcs.length && stackFits after
-- A disposable wrapper lets local simplification break even on boxes.
-- Both plans remove the step. Only one makes the loop scalar.
private def competing : AnfModule :=
  let d := {loop with nextFreshId := 11, body := .letVal 10 (.ctorBox 1 [.var 0]) loop.body}
  ⟨[step,d,start],2⟩

#guard !(ObservationNarrow.plan competing).accepted.isEmpty
#guard !(selectObservation competing).keys.isEmpty
#guard (ObservationState.plan? closedIndependent stackFits
  (ObservationNarrow.run competing)).isNone
#guard (selectObservation source).out.funcs.length == after.funcs.length
#guard !(selectObservation source).keys.isEmpty
#guard (after.funcs.take 3).map (·.params) == source.funcs.map (·.params)
#guard (List.range 9).all fun n =>
  let args := [PureVal.scalar 3,PureVal.scalar n.toUInt64]
  let expected := some (PureVal.scalar (n*(n+5)/2).toUInt64)
  evalPureModule 256 source args == expected && evalPureModule 256 after args == expected

theorem anyInput (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i source xs = some v) ↔
    (∃ j, evalPureModule j after xs = some v) :=
  ObservationState.sound closedIndependent stackFits source xs v

-- Changing the accepted slot set is unsafe when even one row can
-- invoke a caller-supplied closure. Refuse instead.
private def callback : AnfFunDecl :=
  {name := "indirect", nextFreshId := 2, params := [(0,.owned)]
   body := .letVal 1 (.applyN (.var 0) []) (.ret (.var 1))}

#guard (ObservationState.plan? closedIndependent stackFits
          {source with funcs := source.funcs ++ [callback]}).isNone
#guard (ObservationState.plan? closedIndependent stackFits
          {source with entryFunc := 3}).isNone
#guard (ObservationState.plan? closedIndependent (fun _ => false) source).isNone
#guard (ObservationState.plan? closedIndependent stackFits
          {source with funcs := source.funcs.set 0 {step with body := .ret (.var 0)}}).isNone

end ObservationStateTest

namespace ObservationStateTest
open Sinter.Perceus Sinter.Core.MonadUnbox
private def sampled := ObservationOrder.explore competing passes orderBudget
-- The exact same step is available at the root and unavailable after
-- the local transformation. Distinguish this from a skipped trial.
#guard sampled.available 0 0 == some true
#guard Id.run do
  let some i := sampled.nodes.findIdx? (·.order == [1]) | return false
  return sampled.change 0 i 0 == some .lost &&
    (ObservationOrder.explore competing passes 3).change 0 i 0 == none
end ObservationStateTest
