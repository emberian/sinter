-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationRecipe

/-! Executable call-boundary checks. The two worker families are identified
    by the ANF shapes and layouts, never the benchmark or worker names.
    These fixtures test routing, leaving body validation to the checker. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationRecipe.Tests

private def decl (id : Nat) (n : Nat) (body : AnfExp) (signature : FieldLayout := {}) :
    AnfFunDecl :=
  {name := "", params := (List.range n).map fun x => (x,.owned), body, signature,
   origin := some {decl := .num .anonymous id}}

private def raw : SlotRep := .rawWord 64
private def wide : FieldLayout := {slots := [(0,raw,false),(1,raw,false)]}
private def ret : AnfExp := .ret (.var 0)
private def mk (k : AnfExp) (abi : FieldLayout := wide)
    (out : SlotRep := .scannedPtr 0) : AnfModule :=
  {funcs := [
    decl 0 2 (.letVal 2 (.directCall 1 [.var 0,.var 1]) k) {abi with result := out},
    decl 1 2 (.letVal 2 (.ctorBox 0 [.var 1]) (.ret (.var 2))) abi,
    decl 2 1 (.letVal 1 (.projField 0 0) (.ret (.var 1)) raw) {result := raw},
    decl 3 1 (.ret (.scalar 17)),
    decl 4 1 ret,
    decl 5 3 ret]}

private def single : AnfModule := mk
  (.letVal 3 (.atom (.scalar 1))
    (.letVal 4 (.directCall 2 [.var 2]) (.ret (.var 4)) raw)) wide raw

private def paired : AnfModule := mk
  (.letVal 3 (.directCall 3 [.var 2])
    (.letVal 4 (.directCall 4 [.var 2])
      (.letVal 5 (.ctorBox 0 [.var 3,.var 4]) (.ret (.var 5))))) {}

private def scalarWorker := decl 6 1 ret {slots := [(0,raw,false)],result := raw}
private def recipe : Recipe := (extract single)[0]!.propose scalarWorker [1]

#guard (ObservationGraph.build single).valid
#guard recipe.request.scalar? == some (1,2)
#guard recipe.request.route == .scalar
#guard recipe.request.origin == single.funcs[1]!.origin
#guard recipe.request.callerOrigin == single.funcs[0]!.origin
#guard recipe.worker.origin.isSome
#guard recipe.worker.origin != recipe.request.origin
#guard Id.run do
  let some call := recipe.recheck? (ObservationGraph.build single) single.funcs.toArray
    | return false
  return call.args == [.var 1] && call.inputs == [(.owned,raw)] &&
    call.answers.map Answer.source == [.direct] && call.inherited.isNone

private def pairedWorker : AnfFunDecl :=
  decl 6 2 (.letVal 2 (.ctorBox 0 [.var 1])
    (.letVal 3 (.ctorBox 0 [.var 2,.scalar 17]) (.ret (.var 3))))

private def pairedRecipe : Recipe :=
  (extract paired)[0]!.propose pairedWorker [0,1] (some (decl 7 3 ret))

private def validPair : Bool := Id.run do
  let r := pairedRecipe
  let q := r.request
  let some call := r.invocation? paired.funcs.toArray | return false
  return q.both? == some (1,3,4) && q.route == .both && q.uses[0]!.site < q.uses[1]!.site &&
    call.answers.map Answer.source == [.field 1,.field 0] &&
    call.inherited == some (call.inputs ++ [(.owned,.scannedPtr 0)]) &&
    call.args == q.args && r.workers.length == 2 &&
    r.worker.origin != r.more.get!.origin &&
    (({r with more := none} : Recipe).invocation? paired.funcs.toArray).isNone
#guard validPair

-- Worker identity survives a declaration reorder. The key belongs to
-- the current table and does change under this reindexing.
#guard Id.run do
  let [d,p,c,a,b,h] := single.funcs | return false
  let changed := {d with body := (.letVal 2 (.directCall 2 [.var 0,.var 1])
    (.letVal 4 (.directCall 1 [.var 2]) (.ret (.var 4)) raw))}
  let q := (extract {funcs := [changed,c,p,a,b,h]})[0]!
  return q.key != recipe.request.key && q.workerOrigin [1] false == recipe.worker.origin

-- Same key, distinct calls. Repeated formal uses of one invocation are a
-- third case, neither independent executions nor distinct consumers.
#guard Id.run do
  let rs := extract (mk (.letVal 3 (.directCall 2 [.var 2])
    (.letVal 4 (.directCall 1 [.var 0,.var 1])
      (.letVal 5 (.directCall 2 [.var 4]) (.ret (.var 5)) raw)) raw))
  let [a,b] := (rs.filter (·.scalar?.isSome)).toList | return false
  return a.key == b.key && !a.sameOccurrence b &&
    a.workerOrigin [1] false == b.workerOrigin [1] false

private def ask (k : AnfExp) : Request := (extract (mk k))[0]!
#guard (ask (.tailCall 2 [.var 2])).scalarTail? == some (1,2)
#guard (ask (.tailCall 2 [.var 2])).scalar?.isNone
#guard (ask (.tailCall 5 [.var 2,.var 2,.var 0])).route == .materialize .repeatedOperand
#guard (ask (.ifScalar (.var 0) (.tailCall 2 [.var 2]) ret)).route == .materialize .branch
#guard (ask ret).route == .materialize .dead
#guard Id.run do
  let q := ask (.tailCall 5 [.var 0,.var 2,.scalar 7])
  let [u] := q.uses | return false
  return q.route == .materialize .environment && u.input == 1 &&
    u.env == [.var 0,.scalar 7] && u.origin == single.funcs[5]!.origin &&
    u.apply (.var 8) == .directCall 5 [.var 0,.var 8,.scalar 7]
#guard Id.run do
  let m := mk (.tailCall 5 [.var 2,.var 2,.var 0])
  let q := (extract m)[0]!
  let [a,b] := q.uses | return false
  let g := ObservationGraph.build m
  return a.matchesCall q.binding g && b.matchesCall q.binding g &&
    a.apply (.var 9) == .directCall 5 [.var 9,.var 2,.var 0] &&
    b.apply (.var 9) == .directCall 5 [.var 2,.var 9,.var 0]

-- Same question and argument position. Only the first environment can
-- be supplied when the producer starts. The second needs a later binding.
#guard Id.run do
  let early := mk (.tailCall 5 [.var 0,.var 2,.scalar 7]) {}
  let late := mk (.letVal 6 (.atom (.var 0)) (.tailCall 5 [.var 6,.var 2,.scalar 7])) {}
  let ready := fun (m : AnfModule) =>
    let q := (extract m)[0]!
    q.uses[0]!.readyAt (ObservationGraph.build m) q.site
  let capture := fun (m : AnfModule) =>
    (extract m)[0]!.capture? (ObservationGraph.build m) m.funcs.toArray
  let some call := capture early | return false
  let some other := capture (mk (.tailCall 5 [.var 2,.var 0,.scalar 7]) {}) | return false
  return ready early && !ready late && (capture late).isNone &&
    call.key == (1,5,1) && call.args == [.var 0,.var 1,.var 0,.scalar 7] &&
    call.inputs.length == call.args.length && call.args == other.args && call.key != other.key

private def retained : AnfModule := mk
  (.letVal 3 (.atom (.scalar 1))
    (.letVal 4 (.directCall 2 [.var 2]) (.ret (.var 2)) raw))
#guard (extract retained)[0]!.key.retain
#guard (extract retained)[0]!.route == .materialize .residual
#guard (extract retained)[0]!.scalar?.isNone
#guard (recipe.recheck? (ObservationGraph.build retained) retained.funcs.toArray).isNone

-- Guard against dropped, permuted, duplicated or reinterpreted arguments.
#guard (({recipe with inputSlots := [2]} : Recipe).invocation? single.funcs.toArray).isNone
#guard (({recipe with inputSlots := [1,0]} : Recipe).invocation? single.funcs.toArray).isNone
#guard (({recipe with inputSlots := [1,1]} : Recipe).invocation? single.funcs.toArray).isNone
#guard (({recipe with worker.params := [(0,.borrowed)]} : Recipe).invocation?
  single.funcs.toArray).isNone
#guard (({recipe with worker.signature.result := .rawWord 32} : Recipe).invocation?
  single.funcs.toArray).isNone

#guard Id.run do
  let p := single.funcs[1]!
  let ds := single.funcs.toArray.set! 1 {p with signature.slots := [(1,raw,false)]}
  return (recipe.invocation? ds).isNone

-- Interpret the same finite arrangement for both shapes and run the
-- resulting ANF. Distinct answers expose an accidental field swap.
private def replay (m : AnfModule) (r : Recipe) (test : PureVal → Bool) : Bool := Id.run do
  let some candidate := r.replay? m | return false
  let args := [PureVal.scalar 9,.scalar 41]
  return (evalPureModule 64 m args).any test && (evalPureModule 64 candidate args).any test &&
    candidate.funcs.length == m.funcs.length + r.workers.length

#guard replay single recipe fun
  | .scalar 41 => true
  | _ => false
#guard replay paired pairedRecipe fun
  | .ctor 0 [.scalar 17,.ctor 0 [.scalar 41]] => true
  | _ => false

-- A call outside the recognized observation set may have effects. The
-- request is still present, but this interpreter cannot move through it.
#guard Id.run do
  let m := mk (.letVal 3 (.directCall 3 [.var 0])
    (.letVal 4 (.directCall 2 [.var 2]) (.ret (.var 4)) raw))
  let r := (extract m)[0]!.propose scalarWorker [1]
  return r.request.route == .scalar && (r.replay? m).isNone

end Sinter.Perceus.ObservationRecipe.Tests
