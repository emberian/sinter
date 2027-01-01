-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenDeadline
import tests.ObservationCrossing

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Sinter.Jit.OpenDeadlineTest
open Frontend Term OpenNbe OpenNbe.Deadline Sinter.Core.Omni
open Sinter.Core.Observation.CrossingTest Sinter.Core.Observation.Crossing

private def ask (n : Nat) := bin .add (nat n) (nat 0)
private def issued : Request attempts 1 where
  id := 0
  source := ask
  target := nat 1
  authority := fun _ => true
  bill := bill
  budget := 0

private def pending : Option (Network {}) := do
  let s ← Network.declare? {} 0
  let f : Family {} KExpr (fun x => bin .add x (nat 0)) :=
    ⟨fun x => bin .add x (nat 0),fun _ => .refl⟩
  s.submit? (Job.one f 0 (nat 1))

private def solved : Option (Network {}) := do
  let s ← pending
  let next ← s.set? 0 (nat 1)
  return next.run 4

private def moved : attempts.Run 1 0 := ⟨1,rfl⟩

-- The same solver run is timely if the machine stays put, and late if
-- it consumes the last item. An unrelated declaration cannot take its place.
#guard pending.any fun s => (receipt? issued s).isNone
#guard solved.any fun s =>
  s.turns > 0 && (receipt? issued s).isSome &&
    (admission? issued s (attempts.stay 1)).isSome &&
    (admission? issued s moved).isNone &&
    (admission? {issued with budget := 1} s moved).isSome &&
    (admission? {issued with budget := 1, authority := fun _ => false} s moved).isNone &&
    (receipt? (M := attempts) (x := 1) {issued with target := nat 0} s).isNone &&
    (receipt? (M := attempts) (x := 1) {issued with source := fun _ => nat 1} s).isNone

-- Waiting through even a free visible event is unsafe.
private theorem publishes (n m : Nat) :
    List.replicate (n+m) (Event.observe 0) =
      List.replicate n (Event.observe 0) ++ List.replicate m (Event.observe 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

private def publication : Trjitt.SkewSpan.Effect attempts Bill where
  none := .idle
  add := Grade.seq
  none_add := Grade.idle_seq
  add_none := Grade.seq_idle
  of p := ⟨List.replicate p.val (.observe 0),0⟩
  of_seq a b := by
    change (⟨List.replicate (a.val+b.val) (.observe 0),0⟩ : Bill) =
      ⟨List.replicate a.val (.observe 0) ++ List.replicate b.val (.observe 0),0⟩
    rw [publishes]

#guard solved.any fun s =>
  let q : Request attempts 1 := {issued with bill := publication}
  (receipt? q s).isSome && (admission? q s moved).isNone

private def audit : History attempts ask remaining Bool where
  kept := bit.kept
  read := fun h y => ask (bit.read h y)
  correct := fun ok => congrArg ask (bit.correct ok)

private theorem saved : audit.kept moved true := ⟨Nat.le_refl _,rfl⟩

theorem historical (s : Network {}) (ok : (receipt? issued s).isSome)
    {z : Nat} (r : attempts.Run 0 z) :
    CicDefEq {} (audit.read true 0) (nat 1) ∧
    bill.of (attempts.seq moved r) = Grade.seq (bill.of moved) (bill.of r) :=
  report issued audit moved true saved s ok r rfl

-- Remember the earlier positive count; a second advance must fail.
example : bit.read true 0 = 1 ∧ ¬ Nonempty (attempts.Run 0 1) := by
  refine ⟨rfl,?_⟩
  rintro ⟨k,h⟩
  exact Nat.zero_ne_one ((Nat.zero_sub k).symm.trans h)

-- No increase in proof-search budget can repair this missed deadline.
example (s : Network {}) (turns : Nat) {z : Nat} (r : attempts.Run 0 z) :
    admission? issued (s.run turns) (attempts.seq moved r) = none :=
  expired issued (s.run turns) moved r rfl (Nat.le_refl 1)

end Sinter.Jit.OpenDeadlineTest
