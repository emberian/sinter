-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenEvidence

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.OpenEvidenceTest
open Frontend Term OpenNbe Evidence Frontier

private def boolTy := KExpr.const (.mkSimple "Bool") []
private def rigid := KExpr.fvar (.mkSimple "future")
private def delayed := KExpr.app (.lam .anonymous boolTy (.bvar 0)) (bool false)
private theorem reduce : CicDefEq {} delayed (bool false) :=
  .beta (n := .anonymous) (a := boolTy) (b := .bvar 0) (x := bool false)

private def premise : Question := ⟨delayed,bool false⟩
private def opposite : Question := ⟨delayed,bool true⟩
private def first : Question := ⟨andThen delayed rigid,bool false⟩
private def either : Question := ⟨andThen delayed (bool false),bool false⟩
private def other : Question := ⟨andThen delayed (bool true),bool true⟩
private def chained : Question := ⟨andThen first.need rigid,bool false⟩

-- Stop immediately after the first cut, before the evaluator gets a
-- chance to discharge a single shared beta redex independently per root.
private def start (q : Question) := search {} q.need q.expected 1 2
private abbrev Base := Table ({} : Network {})
private def empty : Base := {}
private def family : Option Base := do
  let s ← empty.attach? (start first)
  let s ← s.attach? (start either)
  let s ← s.attach? (start other)
  let s ← s.attach? (start chained)
  return s

#guard family.any fun s =>
  s.size == 4 && s.questions == 6 && s.answered == 0 &&
  s.watchers premise == [0,1] && s.watchers opposite == [1,2] &&
  s.watchers first == [0,3] && (s.probe? premise 0).isNone

private def ready := family.bind fun s => s.supply? premise reduce

-- One arrival closes two different roots, cancels either's losing
-- alternative and leaves the opposite target alone. One more arrival
-- also closes the chained caller without another evaluator check.
#guard ready.any fun s =>
  let a := s.propagate 1
  let b := a.propagate 1
  (s.supply? premise reduce).isNone && (s.answer? first).isNone &&
  a.answered == 3 && a.pending == 2 &&
  (a.answer? first).isSome && (a.answer? either).isSome &&
  a.watchers opposite == [2] && a.watchers first == [3] &&
  a.watchers premise == [] && a.demands 1 == [] &&
  (a.answer? chained).isNone && (b.answer? chained).isSome &&
  b.answered == 4 && (b.propagate 100).pending == 0 &&
  (b.answer? opposite).isNone && (b.answer? other).isNone

-- Taking the other branch with a larger evaluator budget works too.
#guard family.any fun s => (s.probe? premise 8).any fun t =>
  ((t.propagate 2).answer? chained).isSome && s.answered == 0
#guard (empty.supply? premise reduce).isNone

-- Evidence before a new cut. Resumption consumes the original worklist.
-- A known winner avoids even interning the losing alternative.
#guard ((do
  let small : Base := {limits := {maxCells := 3}}
  let s ← small.attach? (start first)
  let s ← s.supply? premise reduce
  let s ← (s.propagate 2).attach? (search {} either.need either.expected 1 0)
  guard ((s.answer? either).isNone && s.questions == 3)
  s.resume? 1 2) : Option Base).any fun s =>
    (s.answer? either).isSome && s.answered == 3 && s.questions == 3

#guard (({limits := {maxCells := 2}} : Base).attach? (start either)).isNone
#guard (({limits := {maxAlternatives := 1}} : Base).attach? (start either)).isNone
#guard (({limits := {maxClients := 0}} : Base).attach? (start first)).isNone

-- Deliberate routing collision. Distinct universes cannot share a proof.
private def left : Question := ⟨.const (.mkSimple "u") [.zero],.const (.mkSimple "u") [.zero]⟩
private def right : Question :=
  ⟨.const (.mkSimple "u") [.succ .zero],.const (.mkSimple "u") [.succ .zero]⟩
#guard hash left == hash right && left != right
#guard ((do
  let s ← empty.attach? (search {} left.need left.expected 1 0)
  let s ← s.attach? (search {} right.need right.expected 1 0)
  s.supply? left .refl) : Option Base).any fun s =>
    s.questions == 2 && (s.answer? left).isSome && (s.answer? right).isNone

-- Neither of these conversions is proved merely by waiting on its inverse.
private def inverse (x y : KExpr) : Report {} x y :=
  {fuel := 1, pending := #[⟨y,x,fun h => .symm h⟩]}
#guard ((do
  let s ← empty.attach? (inverse rigid (bool true))
  s.attach? (inverse (bool true) rigid)) : Option Base).any fun s =>
    (s.propagate 500).answered == 0 && s.questions == 2 && s.pending == 0

-- Connect an actual family to the side table. Its source is a let,
-- while the table indexes only the residual application.
private def client (y : KExpr) : Job {} :=
  let f := fun x => andThen x y
  let src := fun x => KExpr.letE .anonymous boolTy (f x) (.bvar 0)
  let p : Family {} KExpr src := ⟨f,fun x =>
    CicDefEq.zeta (n := .anonymous) (a := boolTy) (v := f x) (b := .bvar 0)⟩
  {Job.one p 0 (bool false) with fuel := 1}

private def branch (x : KExpr) : Option (Network {}) := do
  let s ← Network.declare? {} 0 [.mkSimple "future"]
  let s ← s.submit? (client rigid)
  let s ← s.submit? (client (bool false))
  let s ← s.set? 0 x
  return s.run 4

private def subscribed (s : Network {}) : Option (Table s) := do
  let b ← ({} : Table s).subscribe? 0
  b.subscribe? 1

#guard (branch delayed).any fun s =>
  (s.certificate? 0).isNone && (s.certificate? 1).isNone &&
  (subscribed s).any fun t => (t.supply? premise reduce).any fun board =>
    let done := board.propagate 1
    (done.certificate? 0).isSome && (done.certificate? 1).isSome &&
      (t.certificate? 0).isNone

-- The same ordinals with a different assignment have no such question.
#guard (branch rigid).any fun s =>
  (subscribed s).any fun t => (t.supply? premise reduce).isNone && (t.certificate? 0).isNone

-- The selected two-step proof can be replayed without the hash index,
-- and the kernel checks each link independently of evaluator execution.
private def derivation : Option (PLift (chained.Holds {})) := do
  let firstProof ← discharge? (start first) premise reduce
  discharge? (start chained) first firstProof.down

theorem replay : CicDefEq {} chained.need chained.expected :=
  (derivation.get (by decide +kernel)).down

#print axioms replay
end Sinter.Jit.OpenEvidenceTest

namespace Sinter.Jit.OpenEvidenceTest
open Frontend Term OpenNbe Evidence

-- The projected job is still subject to independent evidence checks.
-- No question about its unobserved input is allocated.
private def staticAll := NatPrefix.schedule {} 1 [5,0] 17
private def board : Option (Network {}) := do
  let s ← Network.submit? {} (staticAll.job (bool false))
  return s.run 1

#guard board.any fun s =>
  (s.store.allowed? 17).isNone &&
  (({} : Table s).subscribe? 0).any fun t =>
    t.questions == 1 && t.answered == 1 &&
    (t.certificate? 0).any fun c =>
      (c.lift? staticAll (bool false)).isSome &&
      (c.lift? staticAll (bool true)).isNone &&
      (c.lift? (NatPrefix.schedule {} 1 [5] 17) (bool false)).isNone

end Sinter.Jit.OpenEvidenceTest
