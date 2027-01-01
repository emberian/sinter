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


-- Relocate the builder, reader and mixed caller beyond the former
-- module limit. A second arm with the very same builder still escapes.
-- The reader reaches a distinct call through a join and alias.
private def distant (n : Nat) : AnfModule :=
  let consume := row "take" (.letVal 1 (.projField 0 0)
    (.letVal 2 (.projField 1 1) (.ret (.var 2))))
  let body := AnfExp.letVal 1 (.directCall (n+1) [.var 0])
    (.letVal 2 (.atom (.var 1)) (.jp 17 [3] (.tailCall n [.var 3]) (.jmp 17 [.var 2])))
  let choose := row "choose" (.ifScalar (.var 0) body (.tailCall (n+1) [.var 0]))
  ⟨List.replicate n (row "padding" (.ret (.var 0))) ++ [consume,producer,choose],n+2⟩

#guard Id.run do
  let input := distant 4978
  let q := inspect input
  let t := plan input
  let some pick := q.selected.head? | return false
  return q.solved == 1 && q.attempts == 1 && q.readers == 1 && q.boundaries == 1 &&
    q.units == (inspect (distant 0)).units && q.units < 64 &&
    pick.mask == [(4979,true),(4978,true),(4979,false)] &&
    t.accepted == [pick.site] && pick.site.1 == 4980 &&
    Inline.edges t.out.funcs[4980]!.body == [4979] &&
    runRc input 4980 9 == some (17,2) && runRc t.out 4980 9 == some (17,0) &&
    fresh t.out 4980 0 == some 2 &&
    evalPureModule 128 t.out [.scalar 0] ==
      some (.ctor 1 [.ctor 0 [.scalar 29,.scalar 0],.scalar 73])

-- The budget can be directed at a caller already known to the planner.
-- Opaque readers consume their arguments completely, even when they are
-- otherwise pure and their result would have been a narrow demand.
#guard Id.run do
  let input := distant 4978
  let q := inspect input {} (some #[4980])
  let hidden := inspect input {readers := 0} (some #[4980])
  let tiny := inspect input {islandUnits := 4} (some #[4980])
  return q.scanned == 1 && q.selected.length == 1 &&
    hidden.solved == 1 && hidden.boundaries == 2 && hidden.selected.isEmpty &&
    tiny.solved == 0 && tiny.clipped == 1 && tiny.selected.isEmpty &&
    (planWith input {targets := 1}).accepted.isEmpty &&
    (inspect input {maxRoots := 0}).scanned == 0 &&
    (inspect input {} (some #[0,1,4978,4979])).attempts == 0

-- Unrelated operand volume cannot exhaust a caller's demand budget.
private def giant : AnfFunDecl :=
  row "giant" (.letVal 1 (.mkArray (List.replicate 270000 (.scalar 0))) (.ret (.var 1)))

#guard Id.run do
  let patched := {twice with funcs := twice.funcs ++ [giant]}
  let q := inspect patched
  return q.solved == 1 && q.units == (inspect twice).units &&
    (plan patched).accepted == (plan twice).accepted &&
    (inspect ⟨[giant,producer],0⟩).units == 0

-- Cutting an unsupported call does not make its argument dead. Even
-- if the substituted helper discards it, require enough information to
-- answer arbitrary uses. Invalid arity cannot create a usable mask.
#guard Id.run do
  let read := row "read" <|
    .letVal 1 (.directCall 1 [.var 0])
      (.letVal 2 (.projField 1 0)
      (.letVal 3 (.projField 2 0)
      (.letVal 4 (.directCall 2 [.var 1])
      (.letVal 5 (.ctorBox 7 [.var 3,.var 4]) (.ret (.var 5))))))
  let input : AnfModule := ⟨[read,producer,row "ignore" (.ret (.scalar 0))],0⟩
  let full := inspect input
  let cut := inspect input {readers := 0}
  -- The first observer always demands [0,0]. Only the second observer
  -- changes. An accidentally dead boundary would keep the proposal.
  return full.selected.length == 1 && cut.solved == 1 && cut.selected.isEmpty

#guard Id.run do
  let input := viaReader false
  let broken := {input with funcs := input.funcs.set 2 {input.funcs[2]! with params := []}}
  let report := inspect broken
  let bounded := inspect clients {maxRoots := 1}
  return report.invalid == 1 && report.selected.isEmpty &&
    bounded.limited && bounded.solved == 1 && bounded.selected.length == 1 &&
    (inspect input {maxUnits := 1}).selected.isEmpty

-- The PAP reference is renumbered for graph construction but does not
-- consume an ordinal. Its capture forces a separate result to stay whole.
#guard Id.run do
  let body := AnfExp.letVal 1 (.directCall 2 [.var 0])
    (.letVal 2 (.mkPap 1 2 [.var 1])
    (.letVal 3 (.directCall 2 [.var 0])
    (.letVal 4 (.projField 3 0)
    (.letVal 5 (.projField 4 1)
    (.letVal 6 (.ctorBox 0 [.var 2,.var 5]) (.ret (.var 6)))))))
  let f : AnfFunDecl := {name := "first",params := [(0,.owned),(1,.owned)],body := .ret (.var 0)}
  let input : AnfModule := ⟨[row "hold" body,f,producer],0⟩
  let q := inspect input
  return q.solved == 1 && q.readers == 0 && q.boundaries == 2 &&
    q.selected.map Selection.mask == [[(2,false),(2,true)]]


-- Many nested projections on one producer should neither exclude a
-- later cheap producer nor be displaced entirely by a diversity pass.
-- The second family has only an outer-field client. Give it a distinct
-- name and put both the producer and its client after the busy prefix.
private def crowded (n : Nat) : AnfModule :=
  let first := row "first" (reader 0)
  let many := (List.range n).map fun i => row ("repeat" ++ toString i) (reader (i%2))
  let simple := row "simple" <| .letVal 1 (.ctorBox 0 [.var 0,.scalar 53]) (.ret (.var 1))
  let last := row "last" <| .letVal 1 (.directCall (n+2) [.var 0])
    (.letVal 2 (.projField 1 1) (.ret (.var 2)))
  ⟨[first,producer] ++ many ++ [simple,last],n+3⟩

#guard Id.run do
  let input := crowded 150
  let q := inspect input
  let t := plan input
  return q.attempts == 128 && q.limited && q.selected.length == 24 &&
    t.accepted.length == 24 && (t.accepted.map Prod.fst).contains input.entryFunc &&
    (t.accepted.map Prod.fst).contains 0 &&
    Specialize.rcMeasure input 29 == some (53,1) &&
    Specialize.rcMeasure t.out 29 == some (53,0) &&
    runRc t.out 0 29 == some (29,0)

-- No saturation of the analysis budget here. The independent 24-site
-- emission choice must also escape the prefix of identical targets.
#guard Id.run do
  let input := crowded 31
  let q := inspect input
  return q.attempts == 33 && !q.limited && q.selected.length == 24 &&
    (q.selected.map (·.site.1)).contains input.entryFunc

-- All reads here have exactly the same path. The late builder has two
-- exits and costs more to expose. Sorting only by size would exclude it.
#guard Id.run do
  let pair := fun x => AnfExp.letVal 1 (.ctorBox 0 [x,.scalar 0]) (.ret (.var 1))
  let first := row "cheap" (pair (.var 0))
  let later := row "branch" (.ifScalar (.var 0) (pair (.scalar 23)) (pair (.scalar 42)))
  let read := fun n target => row ("read" ++ toString n) <|
    .letVal 1 (.directCall target [.var 0]) (.letVal 2 (.projField 1 0) (.ret (.var 2)))
  let input : AnfModule := ⟨[first,later] ++ (List.range 34).map (fun n => read n 0) ++ [read 34 1],36⟩
  let t := plan input
  return t.accepted.length == 24 && t.accepted.any (fun s => s.1 == 36 && s.2.2 == [1]) &&
    runRc t.out 36 1 == some (23,0) && runRc t.out 36 0 == some (42,0)

-- Explicit caller frontiers remain in the requested order. A small
-- frontier with exactly one slot should run the caller the user asked for.
#guard Id.run do
  let input := crowded 150
  let ask := fun a b => (inspect input {maxRoots := 1} (some #[a,b])).selected.map (·.site.1)
  return ask 0 input.entryFunc == [0] && ask input.entryFunc 0 == [input.entryFunc]

end Sinter.Perceus.ObservationNarrow.Tests
