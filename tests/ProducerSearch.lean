-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured
set_option autoImplicit false
namespace ProducerSearchTest
open Sinter.Perceus Specialize

-- Capturing and returning a partial application creates no call edge.
-- Saturating one can create a request even without a direct call.
private def leaf := AnfExp.letVal 2 (.mkPap 1 2 [.var 0]) (.ret (.var 2))
private def apply := AnfExp.letVal 3 (.applyN (.var 2) [.scalar 7]) (.ret (.var 3))
private def call := AnfExp.letVal 3 (.directCall 1 [.scalar 7]) (.ret (.var 3))
#guard !Hybrid.hasRequestSite leaf
#guard Hybrid.hasRequestSite (.jp 7 [2] apply (.jmp 7 [.var 0]))
#guard Hybrid.hasRequestSite (.jp 7 [2] leaf call)
#guard Hybrid.hasRequestSite (.cases 0 [.mk 0 true [] leaf] (some call))
#guard Hybrid.hasRequestSite (.cases 0 [.mk 0 true [] leaf,.mk 1 false [2] apply] none)
#guard Hybrid.hasRequestSite (.ifScalar (.var 0) leaf (.tailCall 1 [.var 0]))

private def pair : AnfFunDecl := {
  name := "pair", params := [(0,.owned)], nextFreshId := 2
  body := .letVal 1 (.ctorBox 0 [.var 0,.var 0]) (.ret (.var 1)) }

-- Compare the keys actually discovered through both ways of reaching
-- the same literal specialization. A function value alone is not a call.
private def keys (body : AnfExp) :=
  let driver : AnfFunDecl := {name := "driver",params := [(0,.owned)],body}
  Hybrid.discover [driver,pair] {} (fun _ => true)

#guard (keys (.letVal 2 (.mkPap 1 1 []) (.ret (.var 2)))).isEmpty
#guard !(keys call).isEmpty
#guard keys (.letVal 2 (.mkPap 1 1 []) apply) == keys call
#guard keys (.cases 0 [.mk 0 true [] (.ret (.scalar 0))] (some call)) == keys call

private def sample (n : Nat) : AnfModule :=
  let finish := AnfExp.letVal (n+1) (.directCall 1 [.var n])
    (.cases (n+1) [.mk 0 false [n+2,n+3] (.ret (.var (n+2)))] none)
  let e := (List.range n).foldr (fun i rest =>
    AnfExp.letVal (i+1) (.prim .add (.var i) (.scalar 1)) rest) finish
  ⟨[{name := "observe",params := [(0,.owned)],body := e,nextFreshId := n+4},pair],0⟩

-- A nonempty plan is not evidence of progress. The caller already
-- exceeds the inliner's limit and cannot absorb a returned constructor.
private def stable := Structured.expose 1 (sample Inline.bodyLimit)
#guard !(Structured.producers stable.funcs).isEmpty
#guard (ObservationOrder.sameInput stable (Structured.expose 1 stable)).isSome
#guard (ObservationOrder.sameInput stable (Structured.expose 6 stable)).isSome
#guard (ObservationOrder.sameInput stable {stable with entryFunc := 1}).isNone
#guard (ObservationOrder.sameInput stable
  {stable with funcs := stable.funcs.modify 1 fun d => {d with nextFreshId := 99}}).isNone

-- The same pattern in a smaller caller does make progress.
private def small := sample 3
private def result := Structured.expose 6 small
#guard !(Structured.producers small.funcs).isEmpty
#guard (ObservationOrder.sameInput small result).isNone
#guard (Inline.edges result.funcs[0]!.body).isEmpty
#guard evalPureModule 30 result [.scalar 4] == some (.scalar 7)
end ProducerSearchTest
