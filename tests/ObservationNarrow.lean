-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationNarrow

set_option autoImplicit false
namespace Sinter.Perceus.ObservationNarrow.Tests

private def row (name : String) (body : AnfExp) : AnfFunDecl :=
  {name,params := [(0,.owned)],body}

private def pair (x y : AnfAtom) : AnfExp :=
  .letVal 1 (.ctorBox 0 [x,y]) (.letVal 2 (.ctorBox 1 [.var 1,.scalar 73]) (.ret (.var 2)))

private def producer := row "produce" <| .ifScalar (.var 0)
  (pair (.var 0) (.scalar 17)) (pair (.scalar 29) (.var 0))

private def reader (i : Nat) : AnfExp :=
  .letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.projField 1 0) (.letVal 3 (.projField 2 i) (.ret (.var 3))))

private def whole : AnfExp := .letVal 1 (.directCall 1 [.var 0]) (.ret (.var 1))

private def clients : AnfModule := ⟨[
  row "left" (reader 0), producer, row "right" (reader 1),
  row "whole" whole,
  row "escaped" (.letVal 1 (.mkPap 1 1 []) (.ret (.var 1))),
  row "tagged" <| .letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.projField 1 0)
      (.cases 2 [.mk 0 false [3,4] (.ret (.var 4))] none)),
  -- The inner pair must still be boxed. Reject this trial independently.
  row "inner" <| .letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.projField 1 0) (.ret (.var 2))),
  -- The current inliner cannot expose just one of these two occurrences.
  row "mixed" (.ifScalar (.var 0) (reader 0) whole)],0⟩

private def p := plan clients

#guard ObservationVirtual.routes clients.funcs.toArray clients.funcs[0]!.body == []
#guard (ObservationPaths.infer? clients (List.range 8)).any fun s =>
  (s.result 1).whole && (s.call 0).single? == some [0,0] &&
  (s.call 1).single? == some [0,1] && (s.call 2).whole &&
  (s.call 3).paths == [[0,1]] && (s.call 3).tags == [[0]]

#guard p.proposed.map Prod.fst == [0,2,5,6]
#guard p.accepted.map Prod.fst == [0,2,5]
#guard p.accepted.all fun (i,_,_) =>
  let cost := ObservationSearch.measure [p.out.funcs[i]!]
  cost.alloc == 0 && cost.calls == 0 && cost.words == 0
#guard [3,6,7].all fun i => (Inline.edges p.out.funcs[i]!.body).contains 1

private def runRc (m : AnfModule) (i : Nat) := Specialize.rcMeasure {m with entryFunc := i}

#guard [0,2,5].all fun i => [0,20].all fun x =>
  let answer := if i == 0 then (if x == 0 then 29 else x) else (if x == 0 then 0 else 17)
  runRc clients i x == some (answer,2) && runRc p.out i x == some (answer,0)

private def eval (i : Nat) (x : UInt64) :=
  evalPureModule 64 {p.out with entryFunc := i} [.scalar x]

#guard Id.run do
  let expected : PureVal := .ctor 1 [.ctor 0 [.scalar 20,.scalar 17],.scalar 73]
  let some pap := eval 4 20 | return false
  return eval 3 20 == some expected && evalPureApply 64 p.out.funcs pap [.scalar 20] == some expected &&
    eval 6 20 == some (.ctor 0 [.scalar 20,.scalar 17]) &&
    eval 7 0 == some (.ctor 1 [.ctor 0 [.scalar 29,.scalar 0],.scalar 73])

-- Simplification is keyed by name. A second declaration with the same
-- name must not be accidentally pulled into the batch.
#guard (sites {clients with funcs := clients.funcs ++ [row "left" whole]}).all
  fun (i,_,_) => i != 0

-- Repeated narrow occurrences are one exposure request. Check both
-- return branches and charge both eliminated direct edges.
private def twice : AnfModule := ⟨[
  row "twice" (.ifScalar (.var 0) (reader 1) (reader 0)),producer],0⟩

#guard Id.run do
  let t := plan twice
  return t.accepted == [(0,9,[1])] && (Specialize.count t.out).calls == 0 &&
    runRc t.out 0 0 == some (29,0) && runRc t.out 0 9 == some (17,0)

-- Shape of the slice position worker. An exposed numeric operation is
-- still real work, but no longer requires the two nested constructors.
private def slice : AnfFunDecl :=
  {name := "slice",params := [(0,.borrowed),(1,.borrowed),(2,.borrowed)]
   body := .letVal 3 (.projField 2 0)
     (.cases 3 [.mk 0 false [4]
       (.letVal 5 (.atom (.scalar 0))
       (.letVal 6 (.runtimeCall (.numeric .add) [.var 5,.var 4])
       (.letVal 7 (.ctorBox 0 [.var 6])
       (.letVal 8 (.ctorBox 0 [.var 7,.scalar 0]) (.ret (.var 8))))))] none)}

private def sliceClient : AnfModule := ⟨[
  row "position" <| .letVal 1 (.directCall 1 [.scalar 0,.scalar 0,.var 0])
    (.letVal 2 (.projField 1 0) (.letVal 3 (.projField 2 0) (.ret (.var 3)))),
  slice],0⟩

#guard Id.run do
  let t := plan sliceClient
  let args : List PureVal := [.ctor 1 [.ctor 0 [.scalar 23]]]
  return !t.accepted.isEmpty && (Inline.edges t.out.funcs[0]!.body).isEmpty &&
    (ObservationSearch.measure [t.out.funcs[0]!]).alloc == 0 &&
    evalPureModule 64 sliceClient args == some (.scalar 23) &&
    evalPureModule 64 t.out args == some (.scalar 23)

-- The projection spine belongs to another declaration. A second call
-- to the same reader on unrelated data vetoes joint exposure.
private def viaReader (other : Bool) : AnfModule :=
  let k := if other then AnfExp.letVal 3 (.directCall 2 [.var 0])
      (.letVal 4 (.ctorBox 0 [.var 2,.var 3]) (.ret (.var 4))) else .ret (.var 2)
  ⟨[row "client" (.letVal 1 (.directCall 1 [.var 0])
        (.letVal 2 (.directCall 2 [.var 1]) k)),
     producer,
     row "field" (.letVal 1 (.projField 0 0) (.letVal 2 (.projField 1 1) (.ret (.var 2))))],0⟩

#guard Id.run do
  let m := viaReader false
  let t := plan m
  return t.accepted == [(0,3,[1,2])] && (Inline.edges t.out.funcs[0]!.body).isEmpty &&
    runRc m 0 9 == some (17,2) && runRc t.out 0 9 == some (17,0)
#guard sites (viaReader true) == [(0,5,[1])]

end Sinter.Perceus.ObservationNarrow.Tests
