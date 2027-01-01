-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNetwork

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.NetworkTest
open Frontend Term OpenNbe NatPrefix

-- Both clients share the same open suffix, but ask for opposite outputs.
-- A third query waits on a different input. The fourth item is an
-- equation, whose solution will automatically wake the first two.
private def boolTy := KExpr.const (.mkSimple "Bool") []
private def motive := KExpr.lam .anonymous boolTy ty
private def code := (prepare {} 1 (List.replicate 1024 7)).extend
  [.cases .casesBool (.succ .zero) motive (nat 2) (nat 8), .left .add (nat 3)]
private def diamond : Option (Network {}) := do
  let s ← Network.declare? {} 0 [.mkSimple "tail"]
  let s ← s.declare? 1 [.mkSimple "tail"]
  let s ← s.declare? 2
  let s ← s.submit? (Job.one code 0 (nat 11))
  let s ← s.submit? (Job.one code 0 (nat 5))
  let s ← s.submit? (Job.one code 2 (nat 11))
  -- ?0 tail = ?1 tail, with an explicit occurrence scope.
  let x := KExpr.fvar (.mkSimple "tail")
  let s := s.submitEq ⟨⟨0,[x]⟩,.hole ⟨1,[x]⟩,[.mkSimple "tail"],0⟩
  return s.run 1

#guard diamond.any fun s => s.ready.isEmpty && s.turns == 1 &&
  s.watchers 1 == [3] && s.watchers 0 == [0,1,3] && s.watchers 2 == [2] &&
  (s.run 80).turns == 1 && (s.set? 1 (.bvar 0)).isNone &&
  (s.set? 1 (.fvar (.mkSimple "wrong"))).isNone

private def branch (value : KExpr) : Option (Network {}) := do
  let s ← diamond
  let t ← s.set? 1 value
  guard (t.ready == [3] && (t.set? 1 value).isNone)
  let u := t.run 1
  guard (u.ready == [0,1] && (u.assignment? 3).isSome &&
    (u.watchers 0).isEmpty && u.watchers 2 == [2])
  return u

private def resolved (value : KExpr) (win lose : Nat) : Bool :=
  (branch value).any fun s =>
    let t := s.run 32
    t.ready.isEmpty && (t.certificate? win).isSome && (t.certificate? lose).isNone &&
      t.status? 2 == some .waiting && (t.assignment? 3).isSome

#guard resolved (quoteList [1,2]) 0 1
#guard resolved (quoteList [2,0]) 1 0
#guard diamond.any fun s => (s.store.value? 0).isNone && (s.store.value? 1).isNone

-- A rigid suffix preserves alternatives. The scheduler gives each
-- query one turn before returning to either of them.
#guard (branch (.fvar (.mkSimple "tail"))).any fun s =>
  let t := s.run 2
  let done := t.run 64
  t.ready == [0,1] && done.ready.isEmpty && done.status? 0 == some (.finished .pending) &&
    (done.certificate? 0).isNone && (done.certificate? 1).isNone

-- Rewatch only the missing input. Argument order and multiplicity survive
-- deduplication of the wake subscriptions.
private def several : Job {} where
  inputs := [7,8,7]
  source xs := (xs.headD default)
  program := ⟨fun xs => xs.headD default, fun _ => .refl⟩
  target := nat 5
#guard ((do
  let s ← Network.declare? {} 7
  guard (s.submit? several).isNone
  let s ← s.declare? 8
  let s ← s.submit? several
  guard (s.watchers 7 == [0] && s.watchers 8 == [0])
  let t ← s.set? 7 (nat 5)
  guard (t.ready.isEmpty && t.blockedOn 0 == [8] && (t.run 1).turns == 0)
  let t ← t.set? 8 (nat 8)
  (t.run 1).certificate? 0 |>.map (·.values)) : Option (List KExpr)) ==
    some [nat 5,nat 8,nat 5]

-- Filling the LHS outside the scheduler cancels a pending orientation,
-- even if its right-hand side never becomes available.
#guard (diamond.bind (·.set? 0 (quoteList [2]))).any fun s =>
  let t := s.run 32
  t.status? 3 == some (.oriented .rejected) && (t.assignment? 3).isNone &&
    (t.watchers 1).isEmpty && (t.certificate? 0).isSome

-- A dependency cycle sleeps rather than recursively binding a term
-- containing an unsolved variable. A direct occurs check rejects.
#guard ((do
  let s ← Network.declare? {} 4
  let s ← s.declare? 5
  let s := s.submitEq {lhs := ⟨4,[]⟩,rhs := .hole ⟨5,[]⟩}
  let s := s.submitEq {lhs := ⟨5,[]⟩,rhs := .hole ⟨4,[]⟩}
  return (s.submitEq {lhs := ⟨4,[]⟩,rhs := .hole ⟨4,[]⟩}).run 100) : Option (Network {})).any
    fun t => t.turns == 3 && t.ready.isEmpty && t.status? 0 == some .waiting &&
      t.status? 1 == some .waiting && t.status? 2 == some (.oriented .occurs)

end Sinter.Jit.NetworkTest

-- An ordinary executable client needs no access to the scheduler internals.
-- One tested input uses a passing suffix, one a failing suffix, and one
-- a rigid suffix which must remain inconclusive.
namespace Sinter.Jit.NetworkTest
open Frontend Term OpenNbe NatPrefix

def answer (n : Nat) : Nat := Id.run do
  -- Probe a dynamic cut too. The pending predicate has one alternative,
  -- its enclosing Boolean case has two, and the outer add has none.
  if n ≥ 10 then
    let r := (code.supply 32 (.fvar (.mkSimple "tail"))).task?
    let some task := r | return 103
    return (task.offers (n-10)).length
  let suffix := if n == 2 then KExpr.fvar (.mkSimple "tail") else quoteList [n%2]
  let some s := branch suffix | return 100
  let t := s.run 32
  if (t.assignment? 3).isNone || t.status? 2 != some .waiting then return 101
  if (t.certificate? 0).isSome then return 11
  if (t.certificate? 1).isSome then return 5
  if t.status? 0 == some (.finished .pending) then return 0
  return 102

#guard answer 0 == 5 && answer 1 == 11 && answer 2 == 0
end Sinter.Jit.NetworkTest

#guard Sinter.Jit.NetworkTest.answer 10 == 1 && Sinter.Jit.NetworkTest.answer 11 == 2 &&
  Sinter.Jit.NetworkTest.answer 12 == 0 && Sinter.Jit.NetworkTest.answer 13 == 0

namespace Sinter.Jit.NetworkTest
open Frontend Term OpenNbe NatPrefix

private def reject := schedule {} 1 [5,0,7] 9
private def pass := schedule {} 1 [5,7] 9

-- The original unprojected job asks for the suffix even when the
-- known prefix already determines the result. A checked cut does not.
private def residuals : Option (Network {}) := do
  let s ← Network.submit? {} (reject.job (bool false))
  guard (s.submit? (pass.job (bool true))).isNone
  let t ← s.declare? 9
  let t ← t.submit? (pass.job (bool true))
  let t ← t.submit? (pass.job (bool false))
  let t ← t.submit? (Job.one (prepare {} 1 [5,0,7]) 9 (bool false))
  return t.run 32

#guard residuals.any fun s =>
  s.turns == 1 && s.ready.isEmpty && s.watchers 9 == [1,2,3] &&
  (s.store.value? 9).isNone && (s.supported? 0 reject (bool false)).isSome &&
  (s.supported? 0 reject (bool true)).isNone && (s.supported? 0 pass (bool false)).isNone &&
  s.status? 1 == some .waiting && s.status? 2 == some .waiting &&
  s.status? 3 == some .waiting

private def early := (residuals.get (by decide +kernel)).supported? 0 reject (bool false)
theorem everySuffix (tail : KExpr) :
    CicDefEq {} (source [5,0,7] 1 (.head (.blocked tail))) (bool false) :=
  (early.get (by decide +kernel)).uniform rfl (fun _ => rfl) tail

-- Siblings solve opposite live clients. Neither reruns the early result.
private def splitCheck (xs : List Nat) (win lose : Nat) (answer : Bool) : Bool :=
  (residuals.bind (·.set? 9 (quoteList xs))).any fun t =>
    let u := t.run 32
    u.turns == 4 && (u.watchers 9).isEmpty &&
    (u.supported? 0 reject (bool false)).isSome &&
    (u.supported? win pass (bool answer)).isSome && (u.certificate? lose).isNone &&
    (u.certificate? 3).isSome

#guard splitCheck [4] 1 2 true
#guard splitCheck [0] 2 1 false

-- A live input at a different key, or a different residual with the
-- same keys and answer, cannot be substituted for the registered job.
#guard (residuals.bind (·.set? 9 (quoteList [4]))).any fun s =>
  let t := s.run 32
  (t.supported? 1 (schedule {} 1 [5] 8) (bool true)).isNone &&
  (t.supported? 1 (schedule {} 2 [5] 9) (bool true)).isNone

-- Extension retains exactly the same support through the outer frames.
private def extra := reject.extend
  [.cases .casesBool (.succ .zero) motive (nat 2) (nat 8),.left .add (nat 3)]
#guard (Network.submit? {} (extra.job (nat 5))).any fun s =>
  let t := s.run 1
  (t.supported? 0 extra (nat 5)).isSome && (t.store.allowed? 9).isNone

end Sinter.Jit.NetworkTest

namespace Sinter.Jit.NetworkTest
open Frontend Term OpenNbe NatPrefix

-- One early answer per pair. Only the live member subscribes, and
-- assignments on sibling snapshots cannot contaminate another run.
private def fanout (n : Nat) : Option Nat := do
  let mut s ← Network.declare? {} 9
  let stop := schedule {} 1 [5,0,7] 9
  let live := schedule {} 1 [5,7] 9
  for _ in [:n] do
    s ← s.submit? (stop.job (bool false))
    s ← s.submit? (live.job (bool true))
  let cut := s.run (2*n)
  guard (cut.turns == n && (cut.watchers 9).length == n && cut.ready.isEmpty)
  let l := (← cut.set? 9 (quoteList [1])).run (2*n)
  let r := (← cut.set? 9 (quoteList [0])).run (2*n)
  guard (l.turns == 2*n && r.turns == 2*n && (cut.store.value? 9).isNone)
  for i in [:n] do
    guard ((cut.supported? (2*i) stop (bool false)).isSome)
    guard ((cut.supported? (2*i+1) live (bool true)).isNone)
    guard ((l.supported? (2*i+1) live (bool true)).isSome)
    guard ((r.supported? (2*i+1) live (bool true)).isNone)
  return cut.turns

def supportBench (n : Nat) := (fanout n).getD (n+1)
#guard supportBench 8 == 8
end Sinter.Jit.NetworkTest
