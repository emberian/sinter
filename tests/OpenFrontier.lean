-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenFrontier

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.OpenFrontierTest
open Frontend Term OpenNbe NatPrefix Frontier

private def tail := Neutral.head (.fvar (.mkSimple "tail"))
private def allTail := all .zero ty tail.read (predicate 1)
private def boolTy := KExpr.const (.mkSimple "Bool") []
private def guardTy := KExpr.lam .anonymous boolTy ty
private def goal := bin .add (cases .casesBool (.succ .zero) guardTy allTail (nat 2) (nat 8)) (nat 3)
private def work := search {} goal (nat 11) 10 64

-- With all three cuts available, the two distinct sufficient conditions
-- are tail = nil and allTail = true. The latter reaches the first by
-- another path. Exhaustive expansion shares that visit. The first child
-- gets a turn *before* the second root cut, with no rescan per child cut.
#guard work.status == .pending && work.pending.size == 2 && work.proof?.isNone
#guard work.pending[0]?.any fun a => a.need == tail.read && a.expected == nil .zero ty
#guard work.pending[1]?.any fun a => a.need == allTail && a.expected == Term.bool true
#guard work.trace == #[
  .visit 0 .rigid, .cut 0 0 [1] [] 0, .visit 1 .rigid,
  .cut 0 1 [2] [] 0, .visit 2 .rigid, .cut 0 2 [] [] 0,
  .cut 2 0 [] [1] 0]

-- Zero time gives no information. Resumption preserves discovery order.
private def start := search {} goal (nat 11) 10 0
#guard start.status == .exhausted && start.trace.isEmpty && start.remaining == 1
#guard ((List.range 8).map fun n => (start.resume n).remaining) == [1,1,2,1,2,2,1,0]
#guard ((List.range 8).all fun n => (start.resume n).hasWork == decide (n < 7))
#guard (start.resume 2).status == .exhausted && (start.resume 2).remaining == 2
#guard ((start.resume 2).resume 5).trace == work.trace
#guard (start.resume 7).status == .pending && (work.resume 128).trace == work.trace

-- Resource exhaustion does not silently turn into refusal.
private def hard := search {} goal (nat 11) 10 64 {maxTurns := 2}
#guard hard.status == .exhausted && (hard.resume 20).trace.size == 2
private def small := search {} goal (nat 11) 10 64 {maxGoals := 1}
#guard small.clipped == 1 && small.status == .exhausted && small.pending.size == 1 &&
  small.remaining == 0 && small.proof?.isNone
#guard (search {} goal (nat 42) 10 64).status == .refused
#guard (search {} (nat 1) (nat 2) 0 1).trace == #[.visit 0 .blocked]
#guard (search {} (nat 1) (nat 2) 1 1).trace == #[.visit 0 .concrete]
#guard (search {} (nat 1) (nat 1) 1 1).status == .solved

-- Two disjunctive ways to force the same answer with *opposite*
-- requirements on the same unknown. The target is part of the memo key.
private def unknown := KExpr.fvar (.mkSimple "unknown")
private def either := search {} (andThen unknown (bool false)) (bool false) 8 20
#guard either.pending.size == 2 && either.pending.all (fun d => d.need == unknown) &&
  either.pending.toList.map Demand.expected == [bool false,bool true] &&
  either.pending.all (fun d => (d.try? 8).isNone) && either.status == .pending

-- One saved low-fuel task. At the first cut, the right client stays
-- suspended. The next turn can prove the delayed beta step directly.
private def delayed := KExpr.app (.lam .anonymous boolTy (.bvar 0)) (bool false)
private def term := andThen delayed unknown
private def cached := (inspect {} 1 term).get (by decide +kernel)
private def almost := searchTask cached (bool false) 8 2
private def done := almost.resume 1
#guard almost.status == .exhausted && almost.pending.size == 1
#guard done.status == .solved && done.proof?.isSome && done.trace ==
  #[.visit 0 .blocked, .cut 0 0 [1] [] 0, .visit 1 .equal]

theorem solved : CicDefEq {} term (bool false) :=
  done.sound (by decide +kernel)

private def external := almost.pending[0]'(by decide +kernel)

theorem supplied : CicDefEq {} term (bool false) := by
  have eq : external.need = delayed ∧ external.expected = bool false := by decide +kernel
  apply external.close
  rw [eq.1,eq.2]
  exact CicDefEq.beta (n := .anonymous) (a := boolTy) (b := .bvar 0) (x := bool false)

-- The counted jobs are independent of the length of an already
-- processed prefix. No inference about total evaluator cost follows.
#guard (inspect {} 1 (source (List.replicate 1024 4) 1 tail)).any fun task =>
  let ctx := task.extend [.cases .casesBool (.succ .zero) guardTy (nat 2) (nat 8), .left .add (nat 3)]
  (searchTask ctx (nat 11) 10 64).trace == work.trace

#print axioms solved
end Sinter.Jit.OpenFrontierTest
