-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationForward
import Sinter.Perceus.ObservationPlanner

set_option autoImplicit false
namespace Sinter.Perceus.ObservationFlow.Forward.Tests
open Sinter.Core

private def fn (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "fixture", params := ps.map (·,.owned), body}

-- Recursive forwarding, with two entry calls and a join. The base case
-- can return either the actual argument or the literal 7.
private def recursive (other : UInt64) : AnfModule := {funcs := [
  fn [0] (.ifScalar (.var 0)
    (.tailCall 1 [.var 0,.scalar 7]) (.tailCall 1 [.var 0,.scalar other])),
  fn [0,1] (.jp 0 [2] (.tailCall 2 [.var 0,.var 2]) (.jmp 0 [.var 1])),
  fn [0,1] <| .ifScalar (.var 0)
    (.ifScalar (.var 0) (.ret (.var 1)) (.ret (.scalar 7)))
    (.letVal 2 (.directCall 1 [.var 0,.var 1]) (.ret (.var 2)))]}

#guard (infer? (recursive 7)).any fun s => s.forward?.any fun t =>
  t.formal 1 1 == some (Bidir.literal 7) && t.formal 2 1 == some (Bidir.literal 7) &&
  t.result 0 == some (Bidir.literal 7) && t.actual 2 1 == some (Bidir.literal 7) &&
  t.formal 2 0 == some .Top && t.actual 2 2 == some .Top &&
  !(check s.graph (t.values.setIfInBounds (resultId s.graph 1) none))

-- Literal returns must participate in disagreement, including when the
-- other path is a value reached via an interprocedural back edge.
#guard (infer? (recursive 8)).any fun s => s.forward?.any fun t =>
  t.actual 0 1 == some (Bidir.literal 7) && t.actual 1 1 == some (Bidir.literal 8) &&
  t.formal 1 1 == some .Top && t.formal 2 1 == some .Top && t.result 0 == some .Top

#guard (infer? (recursive 7) [2]).any fun s => s.forward?.any fun t =>
  t.actual 0 1 == some (Bidir.literal 7) &&
  t.formal 1 1 == some .Top && t.formal 2 1 == some .Top && t.result 0 == some .Top

-- Exact lexical constructor identity crosses three direct calls and a
-- join. The demand for its second field travels in the other direction.
private def sandwich : AnfModule := {funcs := [
  fn [0,1] <| .letVal 2 (.directCall 1 [.var 0,.var 1]) (.tailCall 2 [.var 2]),
  fn [0,1] <| .letVal 2 (.ctorBox 6 [.var 0,.var 1]) (.ret (.var 2)),
  fn [0] <| .tailCall 3 [.var 0],
  fn [0] <| .jp 7 [1] (.letVal 2 (.projField 1 1) (.ret (.var 2))) (.jmp 7 [.var 0])]}

#guard (infer? sandwich).any fun s => s.forward?.any fun t =>
  (s.formal 0 0).dead && (s.formal 0 1).whole && (s.result 1).fields == 2 &&
  match t.formal 2 0 with
  | some (.KnownCtor 6 id) =>
    t.actual 1 0 == t.result 1 && t.formal 2 0 == t.result 1 &&
    s.graph.bindings[id.toNat]?.any (fun b => b.owner == 1 && b.name == 2)
  | _ => false

-- An exported producer must still return the whole object to unknown
-- clients. At this occurrence the planner can request field 1 alone,
-- even through a forwarding helper between the call and the join.
#guard Id.run do
  let index := ObservationPlanner.analyze sandwich [1]
  let some req := index.find? 0 2 1 [.var 0,.var 1] | return false
  let d := index.demand req
  let some s := index.flow | return false
  let some t := s.forward? | return false
  return d.publicResult.whole && !d.here.whole && d.here.fields == 2 &&
    t.result 1 == t.actual 1 0 && t.result 1 == t.formal 3 0 &&
    (t.result 1).any fun f => match f with | .KnownCtor 6 _ => true | _ => false

-- The tag alone does not establish a shared definition.
private def split : AnfModule := {funcs := [fn [0] <| .ifScalar (.var 0)
  (.letVal 1 (.ctorBox 6 [.scalar 8]) (.ret (.var 1)))
  (.letVal 1 (.ctorBox 6 [.scalar 8]) (.ret (.var 1)))]}

#guard (infer? split).any fun s => s.forward?.any fun t => t.result 0 == some .Top

end Sinter.Perceus.ObservationFlow.Forward.Tests
