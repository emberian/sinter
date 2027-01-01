-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationNarrow
import Sinter.Core.MonadUnbox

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
  -- Both arms bind the same name and call the same function.
  row "mixed" (.ifScalar (.var 0) (reader 0) whole)],0⟩

private def p := plan clients

#guard ObservationVirtual.routes clients.funcs.toArray clients.funcs[0]!.body == []
#guard (ObservationPaths.infer? clients (List.range 8)).any fun s =>
  (s.result 1).whole && (s.call 0).single? == some [0,0] &&
  (s.call 1).single? == some [0,1] && (s.call 2).whole &&
  (s.call 3).paths == [[0,1]] && (s.call 3).tags == [[0]]

#guard p.proposed.map Prod.fst == [0,2,7,5,6]
#guard p.accepted.map Prod.fst == [0,2,7,5]
#guard p.accepted.all fun (i,_,_) =>
  let cost := ObservationSearch.measure [p.out.funcs[i]!]
  cost.alloc == 0 && cost.calls == (if i == 7 then 1 else 0) && cost.words == 0
#guard [3,6,7].all fun i => (Inline.edges p.out.funcs[i]!.body).contains 1
#guard (p.edits.filter Selection.mixed).map Selection.mask == [[(1,true),(1,false)]]

private def runRc (m : AnfModule) (i : Nat) := Specialize.rcMeasure {m with entryFunc := i}

#guard [0,2,5].all fun i => [0,20].all fun x =>
  let answer := if i == 0 then (if x == 0 then 29 else x) else (if x == 0 then 0 else 17)
  runRc clients i x == some (answer,2) && runRc p.out i x == some (answer,0)
#guard runRc clients 7 20 == some (20,2) && runRc p.out 7 20 == some (20,0)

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
-- to the same reader obtains an unrelated result from a separate input.
private def viaReader (other : Bool) : AnfModule :=
  let k := if other then AnfExp.letVal 3 (.directCall 2 [.var 5])
      (.letVal 4 (.ctorBox 0 [.var 2,.var 3]) (.ret (.var 4))) else .ret (.var 2)
  let main := row "client" (.letVal 1 (.directCall 1 [.var 0])
        (.letVal 2 (.directCall 2 [.var 1]) k))
  ⟨[if other then {main with params := [(0,.owned),(5,.owned)]} else main,
     producer,
     row "field" (.letVal 1 (.projField 0 0) (.letVal 2 (.projField 1 1) (.ret (.var 2))))],0⟩

#guard Id.run do
  let m := viaReader false
  let t := plan m
  return t.accepted == [(0,3,[1,2])] && (Inline.edges t.out.funcs[0]!.body).isEmpty &&
    runRc m 0 9 == some (17,2) && runRc t.out 0 9 == some (17,0)
#guard Id.run do
  let m := viaReader true
  let t := plan m
  let args : List PureVal := [.scalar 9,.ctor 1 [.ctor 0 [.scalar 31,.scalar 41],.scalar 0]]
  let expected : PureVal := .ctor 0 [.scalar 17,.scalar 41]
  return t.accepted == [(0,5,[1,2])] && Inline.edges t.out.funcs[0]!.body == [2] &&
    t.edits.head!.mask == [(1,true),(2,true),(2,false)] &&
    evalPureModule 128 m args == some expected && evalPureModule 128 t.out args == some expected

private def fresh (m : AnfModule) (fn : Nat) (x : UInt64) : Option Nat := do
  let rc := perceusCompileModule m
  let d ← rc.funcs[fn]?
  let [(p,_)] := d.params | none
  let (_,h) ← (evalRcExp 512 rc.funcs {} {owned := [(p,.scalar x)]} [] d.body).toOption
  return h.freshAllocs

-- One whole invocation and two narrow invocations, including a repeated
-- binder. All three run on every input.
private def simultaneous : AnfModule := ⟨[
  row "all" <| .letVal 1 (.directCall 1 [.var 0])
    (.letVal 2 (.directCall 1 [.var 0])
    (.letVal 3 (.projField 2 0)
    (.letVal 4 (.projField 3 0)
    (.letVal 2 (.directCall 1 [.var 0])
    (.letVal 3 (.projField 2 0)
    (.letVal 5 (.projField 3 1)
    (.letVal 6 (.ctorBox 0 [.var 1,.var 4,.var 5]) (.ret (.var 6))))))))),
  producer],0⟩

private def three : AnfModule := ⟨[
  row "cases" (.cases 0 [.mk 0 true [] (reader 0), .mk 1 true [] (reader 1)]
    (some (.tailCall 1 [.var 0]))),producer],0⟩

private def joined : AnfModule := ⟨[
  row "join" (.jp 11 [] (reader 1)
    (.ifScalar (.var 0) (.jmp 11 []) whole)),producer],0⟩

#guard Id.run do
  let t := plan simultaneous
  let some edit := t.edits.head? | return false
  return edit.mask == [(1,false),(1,true),(1,true)] &&
    Inline.edges t.out.funcs[0]!.body == [1] &&
    (Specialize.count ⟨[t.out.funcs[0]!],0⟩).box == 4 &&
    [0,12].all fun x =>
      let args : List PureVal := [.scalar x]
      let l : PureVal := .scalar (if x == 0 then 29 else x)
      let r : PureVal := .scalar (if x == 0 then 0 else 17)
      let answer : PureVal := .ctor 0 [.ctor 1 [.ctor 0 [l,r],.scalar 73],l,r]
      evalPureModule 256 simultaneous args == some answer &&
      evalPureModule 256 t.out args == some answer &&
      fresh simultaneous 0 x == some 7 && fresh t.out 0 x == some 3

-- The last occurrence is in the default arm and remains a tail call.
#guard Id.run do
  let t := plan three
  let some edit := t.edits.head? | return false
  return edit.mask == [(1,true),(1,true),(1,false)] &&
    Inline.edges t.out.funcs[0]!.body == [1] &&
    runRc t.out 0 0 == some (29,0) && runRc t.out 0 1 == some (17,0) &&
    fresh t.out 0 12 == some 2 &&
    evalPureModule 128 t.out [.scalar 12] ==
      some (.ctor 1 [.ctor 0 [.scalar 12,.scalar 17],.scalar 73])

-- Join steps precede their bodies in the graph. The body contains
-- the whole path and the jump into the narrow path.
#guard Id.run do
  let t := plan joined
  let some edit := t.edits.head? | return false
  return edit.mask == [(1,true),(1,false)] && Inline.edges t.out.funcs[0]!.body == [1] &&
    fresh t.out 0 0 == some 2 && runRc t.out 0 1 == some (17,0)

-- Reject stale targets, missing calls and leftover requests. Preserve
-- the source row when replay fails even after seeing a valid prefix.
#guard [[(1,false),(1,true),(9,true)],[(1,false),(1,true)],
    [(1,false),(1,true),(1,true),(1,false)]].all fun mask =>
  let t := AtCall.step simultaneous [("all",mask)]
  Inline.edges t.out.funcs[0]!.body == [1,1,1]

-- The productive mixed plan owes credit for exactly two removals.
#guard Id.run do
  let t := plan simultaneous
  let some edit := t.edits.head? | return false
  let stale := {edit with mask := [(1,true),(1,true),(1,true)]}
  return edit.accounted simultaneous t.out && !stale.accounted simultaneous t.out

-- Check that the benefits reach ordinary constructed-result lowering.
-- Count fresh heap allocations with the RC interpreter on the residual,
-- including the returned object on every live whole path.
#guard Id.run do
  let both := Sinter.Core.MonadUnbox.run simultaneous
  let arms := Sinter.Core.MonadUnbox.run three
  let loop := Sinter.Core.MonadUnbox.run joined
  return [0,1,12].all fun x =>
    fresh both 0 x == some 3 &&
    fresh arms 0 x == some (if x ≤ 1 then 0 else 2) &&
    fresh loop 0 x == some (if x == 0 then 2 else 0) &&
    [(simultaneous,both),(three,arms),(joined,loop)].all fun (src,dst) =>
      evalPureModule 256 src [.scalar x] == evalPureModule 256 dst [.scalar x]

end Sinter.Perceus.ObservationNarrow.Tests
