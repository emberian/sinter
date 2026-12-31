-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationLink

/-! Load the same recipe in a module with a different declaration order,
    old boxed clients, a narrow client and an escaping, captured callback.
    These checks exercise the actual ANF evaluator and linker. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationLink.Tests
open ObservationRecipe CallArity

private def decl (n ar : Nat) (body : AnfExp) (signature : FieldLayout := {}) : AnfFunDecl :=
  {name := "", params := (List.range ar).map fun i => (i,.owned), body, signature,
   origin := some {decl := .num .anonymous n}}

private def args : List AnfAtom := [.var 0,.var 1]
private def producer := decl 10 2
  (.letVal 2 (.ctorBox 1 args) (.ret (.var 2))) (.scalars [0,1])
private def observer := decl 11 1
  (.letVal 1 (.projField 0 1) (.ret (.var 1)) .tagged63) (.scalars [] true)
private def client (p o : Nat) := decl 12 2
  (.letVal 2 (.directCall p args) (.tailCall o [.var 2])) (.scalars [0,1] true)
private def core : AnfModule := {funcs := [client 1 2,producer,observer]}
private def worker :=
  ((extract core)[0]!.propose (decl 13 2 (.ret (.var 1)) (.scalars [0,1] true)) [0,1]).worker
private def narrow (w : Nat) := decl 14 2 (.tailCall w args) (.scalars [0,1] true)
private def boxed (p : Nat) := decl 15 2 (.tailCall p args) (.scalars [0,1])
private def capture (p : Nat) := decl 16 1
  (.letVal 1 (.mkPap p 2 [.var 0]) (.ret (.var 1))) (.scalars [0])

private def old := prepare {funcs := core.funcs ++ [worker,narrow 3]} [1,4]
-- Pin the fixture's expected ordinal so the proof kernel need not run
-- graph extraction. The executable check below independently verifies it.
private def offer : Offer := ⟨{(extract old.code)[0]! with caller := 0},3,[0,1],.privateTo 4⟩

#guard offer.request == (extract old.code)[0]!

private def load (p := producer) (w := worker) (o := observer) (cb := capture 5)
    (extras : List AnfFunDecl := []) (exports : List Nat := []) : Image :=
  prepare {funcs := [boxed 5,o,narrow 4,cb,w,p,client 5 1] ++ extras} ([2,3,5,6] ++ exports)

private def current := load (p := producer)
private def accepts (m : Image) := (link? old m offer).isSome

#guard Id.run do
  let some hit := link? old current offer | return false
  return hit.worker.dst == 4 && hit.caller.dst == 6 &&
    hit.request.call != offer.request.call && hit.request.binding != offer.request.binding &&
    hit.request.scalarTail? == some (5,1) &&
    (hit.target.recheck? current.graph current.code.funcs.toArray).isSome

private def input : List PureVal := [.scalar 17,.scalar 29]
private def pair : PureVal := .ctor 1 input
private def run (m : Image) (f : Nat) := C m.code.funcs f input 32
#guard run current 0 == some pair
#guard run current 2 == some (.scalar 29)
#guard run current 6 == some (.scalar 29)
#guard Id.run do
  let some pap := C current.code.funcs 3 [.scalar 17] 32 | return false
  return evalPureApply 32 current.code.funcs pap [.scalar 29] == some pair

-- The producer alone changed. The new occurrence still passes local
-- route and ABI checks and keeps the same origin, but its answer changed.
private def stale := load (p := {producer with
  body := .letVal 2 (.ctorBox 1 [.var 1,.var 0]) (.ret (.var 2))})
#guard run stale 6 == some (.scalar 17)
#guard run stale 2 == some (.scalar 29)
#guard Id.run do
  let some hit := link? old current offer | return false
  return (hit.target.recheck? stale.graph stale.code.funcs.toArray).isSome
#guard !accepts stale
#guard (transfer? old.code stale.code 1).isNone
#guard (transfer? old.code stale.code 3).isSome

-- Changes to the other participants and duplicate names also fail closed.
#guard !accepts (load (o := {observer with body := .ret (.scalar 9)}))
#guard !accepts (load (w := {worker with body := .ret (.var 0)}))
#guard !accepts (load (w := {worker with params := [(0,.borrowed),(1,.owned)]}))
#guard !accepts (load (p := {producer with origin := none}))
#guard !accepts (load (extras := [producer]))
#guard accepts (load (extras := [decl 17 0 (.ret (.scalar 42))]))

-- Exposure and new calls invalidate the *private* assumption alone.
private def escaped := load (cb := capture 4)
#guard !accepts escaped
#guard !accepts (load (exports := [4]))
#guard !accepts (load (extras := [decl 18 2 (.tailCall 4 args)]))
#guard !accepts (load (extras := [decl 19 1 (.letVal 1 (.applyN (.var 0) []) (.ret (.var 1)))]))
#guard (link? old escaped {offer with access := .unconditional}).isSome
#guard (transfer? old.code escaped.code 3).isSome

-- Merely keeping the named client as the sole incoming caller is
-- insufficient. Its new call reverses the arguments to the worker.
private def changedClient :=
  let d := {narrow 4 with body := .tailCall 4 [.var 1,.var 0]}
  prepare {current.code with funcs := current.code.funcs.set 2 d} current.exports
#guard confined changedClient.graph 4 2 && run changedClient 2 == some (.scalar 17)
#guard !accepts changedClient
#guard (link? old changedClient {offer with access := .unconditional}).isSome
#guard (link? (prepare old.code [1,3,4]) current offer).isNone

-- Two identical keys and binders in the same caller. The second
-- occurrence must remain the second occurrence after the table moves.
private def twice (p o : Nat) :=
  let body : AnfExp :=
    .letVal 2 (.directCall p args) (
    .letVal 3 (.directCall o [.var 2]) (
    .letVal 2 (.directCall p args) (
    .letVal 3 (.directCall o [.var 2]) (.ret (.var 3)) .tagged63)) .tagged63)
  {client p o with body}

#guard Id.run do
  let a := prepare {old.code with funcs := old.code.funcs.set 0 (twice 1 2)} old.exports
  let b := prepare {current.code with funcs := current.code.funcs.set 6 (twice 5 1)} current.exports
  let [u,v] := ((extract a.code).filter (·.scalar?.isSome)).toList | return false
  let [_,last] := ((extract b.code).filter (·.scalar?.isSome)).toList | return false
  let some hit := link? a b {offer with request := v} | return false
  return u.binder == v.binder && u.key == v.key && u.binding != v.binding &&
    hit.request == last && last.call != v.call

-- A recursive dependency can move even if the old and new root bodies
-- contain different numeric targets and there is an unrelated declaration.
private def recurse (n next : Nat) (stop : UInt64) :=
  decl n 1 (.ifScalar (.var 0) (.tailCall next [.scalar 0]) (.ret (.scalar stop)))
    (.scalars [0] true)

#guard Id.run do
  let a : AnfModule := ⟨[recurse 20 1 3,recurse 21 0 5],0⟩
  let b : AnfModule := ⟨[recurse 21 2 5,producer,recurse 20 0 3],2⟩
  let c := {b with funcs := b.funcs.set 0 (recurse 21 2 7)}
  let some t := transfer? a b 0 | return false
  return t.dst == 2 && (transfer? a c 0).isNone &&
    evalPureModule 10 b [.scalar 1] == some (.scalar 5) &&
    evalPureModule 10 c [.scalar 1] == some (.scalar 7)

-- One proof for all inputs, transported to every accepting table.
private def law (boxedClient direct : List PureVal → Run) : Prop :=
  ∀ (x y : UInt64) (k : Nat),
    boxedClient [.scalar x,.scalar y] (k+6) = direct [.scalar x,.scalar y] (k+6)

private theorem original : law (C old.code.funcs 0) (C old.code.funcs 3) := by
  intro x y k
  rfl

example {m : Image} (hit : Linked old m offer) :
    law (C m.code.funcs hit.caller.dst) (C m.code.funcs hit.worker.dst) :=
  hit.caller.transport hit.worker law original

end Sinter.Perceus.ObservationLink.Tests
