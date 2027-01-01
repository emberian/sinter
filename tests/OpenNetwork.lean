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
