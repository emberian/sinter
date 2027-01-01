-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationEta
import Sinter.Perceus.Optimize

set_option autoImplicit false
namespace Sinter.Perceus.ObservationEta.Test

-- LowerM.bind destructures a LowerSt and reconstructs its 36 fields
-- after calling the continuation. Seven trailing fields are unscanned.
private def fields := List.range' 7 36

private def state : AnfModule :=
  let tailReps : List SlotRep := [
    .rawWord 16,.rawWord 16,.rawWord 8,.rawWord 16,.rawWord 16,.rawWord 32,.tagged63]
  let tailFields := ((fields.drop 29).zip tailReps).map fun (v,rep) => (v,rep,true)
  let arm := AnfExp.letVal 43 (.directCall 1 [.var 0]) (
      .letVal 44 (.projField 43 0) (
      .letVal 45 (.ctorBox 0 (fields.map .var)) (
      .letVal 46 (.projField 45 0) (
      .letVal 47 (.projField 6 0) (
      .letVal 48 (.prim .add (.var 44) (.var 46)) (
      .letVal 49 (.prim .add (.var 48) (.var 47)) (.ret (.var 49)))))) (.scannedPtr 7)))
  let casesAt := AnfExp.cases 6 [.mk 2 true [] (.ret (.scalar 20)),
    .mk 0 false fields arm] (some (.ret (.scalar 21)))
  let main : AnfFunDecl := {
    name := "step", params := [(0,.owned)], signature := {slots := tailFields}
    body := .letVal 1 (.ctorBox 0 (.var 0 :: List.replicate 35 (.scalar 3)))
      (.jp 2 [6] casesAt (.jmp 2 [.var 1])) (.scannedPtr 7) }
  let k : AnfFunDecl := {
    name := "resume", params := [(0,.owned)],
    body := .letVal 1 (.ctorBox 4 [.var 0]) (.ret (.var 1))}
  ⟨[main,k],0⟩

-- Retain the parent after assembly as well. Ordinary RC reuse cannot
-- reclaim its shell here. The checked rewrite eliminates the allocation.
#guard Id.run do
  let out := run state
  return (Specialize.count state).box == 3 && (Specialize.count out).box == 2 &&
    (Specialize.count out).calls == 1 && (Specialize.count (run out)).box == 2 &&
    out.funcs.head!.signature == state.funcs.head!.signature &&
    Specialize.rcMeasure state 13 == some (39,3) &&
    Specialize.rcMeasure out 13 == some (39,2)

private def client (b : AnfExp) (ps : List Nat := [1,2]) (raw : List Nat := []) : AnfModule :=
  let d : AnfFunDecl := {
    name := "pass", params := [(0,.borrowed)], signature := .reads raw
    body := .cases 0 [.mk 5 false ps b] (some (.ret (.scalar 42))) }
  ⟨[d],0⟩

private def build (xs : List Nat := [1,2]) (t : UInt16 := 5) (rep : SlotRep := .scannedPtr 0)
    (k : AnfExp := .ret (.var 3)) : AnfExp :=
  .letVal 3 (.ctorBox t (xs.map .var)) k rep

-- A failed match must still take the default, never blindly return x.
#guard Id.run do
  let out := run (client (build (xs := [1,2])))
  let ok := fun v => evalPureModule 20 out [v] == some (.scalar 42)
  return (Specialize.count out).box == 0 && ok (.scalar 5) && ok (.ctor 5 [.scalar 4]) &&
    ok (.ctor 6 [.scalar 4,.scalar 0]) &&
    evalPureModule 20 out [.ctor 5 [.scalar 4,.scalar 0]] ==
      some (.ctor 5 [.scalar 4,.scalar 0])

-- The scrutinee and the complete field tuple must still denote the
-- original values. A competing user keeps the fields materialized.
#guard Id.run do
  let b := build [1,2]
  let bind := fun x => AnfExp.letVal x (.atom (.scalar 11)) b
  let mixed := build [1,2] 5 (.scannedPtr 1)
  let misses := [client (build [2,1]),client (build [1,2] 6),
    client (build [1,1]) [1,1],client (build [0,1]) [0,1],
    client (bind 0),client (bind 1),client (.letVal 7 (.atom (.var 1)) b),
    client (build [1,2] 5 (.scannedPtr 0) (.ret (.var 1))),
    client mixed,client mixed [1,2] [1],client b [1,2] [2]]
  return misses.all (fun m => (Specialize.count (run m)).box == 1) &&
    (Specialize.count (run (client mixed [1,2] [2]))).box == 0

-- A reconstruction beyond the bounded straight-line search is left alone.
#guard Id.run do
  let spine := fun n => (List.range n).foldr (fun i next =>
    AnfExp.letVal (10+i) (.atom (.scalar 0)) next) (build [1,2])
  return (Specialize.count (run (client (spine 11)))).box == 0 &&
    (Specialize.count (run (client (spine 12)))).box == 1

-- Keep a failing intervening call in its original evaluation order.
#guard Id.run do
  let bad := client (.letVal 7 (.directCall 999 []) (build [1,2]))
  let out := run bad
  return (Specialize.count out).box == 0 && (Specialize.count out).calls == 1 &&
    (evalPureModule 20 out [.ctor 5 [.scalar 1,.scalar 2]]).isNone

-- Respect the physical layout limit and leave one-field wrappers to
-- state specialization.
#guard Id.run do
  let ps := List.range' 10 256
  return (Specialize.count (run (client (build ps) ps))).box == 1 &&
    (Specialize.count (run (client (build [1]) [1]))).box == 1

end Sinter.Perceus.ObservationEta.Test
