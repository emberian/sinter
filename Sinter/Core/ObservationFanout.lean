-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationFeedback

/-!
# Fan-out from a single execution

Two exact answers about the same producer can be paired by traversing
the two plans in lockstep. Each external command is issued once and the
same reply goes to both consumers. The argument uses the full branching
structure of the trees. Agreement on one recorded trace would not suffice.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation
open Sinter.Core.Omni

variable {E : EffectSig} {I X A B : Type}

/-- Erase only the return value. Keep the commands, silent steps and
    every continuation indexed by a possible reply. -/
def shape (t : OmniTree E A) : OmniTree E Unit := t.bind fun _ => .ret ()

theorem Answers.shape_eq {p : OmniTree E X} {f : X → A} {q : OmniTree E A}
    (a : Answers p f q) : shape p = shape q :=
  a Unit (fun _ => .ret ())

namespace Fanout

private theorem sameCommand {e d : E.Cmd} {l : E.Reply e → OmniTree E A}
    {r : E.Reply d → OmniTree E B}
    (h : shape (.vis e l) = shape (.vis d r)) : e = d :=
  (OmniTree.vis.inj h).1

private theorem sameBranch {e d : E.Cmd} {l : E.Reply e → OmniTree E A}
    {r : E.Reply d → OmniTree E B}
    (h : shape (.vis e l) = shape (.vis d r)) (i : E.Reply e) :
    shape (l i) = shape (r (sameCommand h ▸ i)) := by
  have eq := sameCommand h
  subst d
  exact congrFun (eq_of_heq (OmniTree.vis.inj h).2) i

/-- The shape witness is erased. No equality test on commands or
    inspection of the space of replies is needed at runtime. -/
def zip (l : OmniTree E A) (r : OmniTree E B) (h : shape l = shape r) : OmniTree E (A × B) :=
  match l, r with
  | .ret a, .ret b => .ret (a,b)
  | .tau p, .tau q => .tau (zip p q (OmniTree.tau.inj h))
  | .vis e k, .vis _ j =>
    .vis e fun i => zip (k i) (j (sameCommand h ▸ i)) (sameBranch h i)
  | .ret _, .tau _ | .ret _, .vis .. | .tau _, .ret _ | .tau _, .vis ..
  | .vis .., .ret _ | .vis .., .tau _ => by simp [shape,OmniTree.bind] at h

private theorem zip_materialize (p : OmniTree E X) (f : X → A) (g : X → B)
    (h : shape (materialize p f) = shape (materialize p g)) :
    zip (materialize p f) (materialize p g) h = materialize p (fun x => (f x,g x)) := by
  induction p with
  | ret x => rfl
  | tau t ih => exact congrArg OmniTree.tau (ih _)
  | vis e k ih => exact congrArg (OmniTree.vis e) (funext fun i => ih i _)

end Fanout

variable {p : OmniTree E X} {f : X → A} {g : X → B}

/-- The two projections are observations of one producer. -/
theorem Answers.pair {l : OmniTree E A} {r : OmniTree E B}
    (a : Answers p f l) (b : Answers p g r) :
    Answers p (fun x => (f x,g x))
      (Fanout.zip l r (a.shape_eq.symm.trans b.shape_eq)) := by
  obtain rfl := answers_iff.mp a
  obtain rfl := answers_iff.mp b
  exact answers_iff.mpr (Fanout.zip_materialize _ _ _ _).symm

namespace Plan
variable {source : I → OmniTree E X}

/-- Both input projections are obtained before the shared execution.
    The subtype excludes incompatible inputs to the two independent plans. -/
def pair (a : Plan source f) (b : Plan source g) :
    Plan source (fun x => (f x,g x)) where
  Input := { i : a.Input × b.Input // shape (a.run i.1) = shape (b.run i.2) }
  project i := ⟨(a.project i,b.project i),
    (a.correct i).shape_eq.symm.trans (b.correct i).shape_eq⟩
  run i := Fanout.zip (a.run i.val.1) (b.run i.val.2) i.property
  correct i := (a.correct i).pair (b.correct i)

end Plan

/-- The exact contract is determined by both projections. It suffices
    to check the two projections of the *same* candidate computation. -/
theorem answers_pair_iff {q : OmniTree E (A × B)} :
    Answers p (fun x => (f x,g x)) q ↔
      Answers p f (materialize q Prod.fst) ∧ Answers p g (materialize q Prod.snd) := by
  constructor
  · intro a
    exact ⟨a.decode _ (fun _ => rfl),a.decode _ (fun _ => rfl)⟩
  · rintro ⟨l,r⟩
    have eq := (l.pair r)
    rw [Fanout.zip_materialize] at eq
    change Answers p (fun x => (f x,g x)) (q.bind .ret) at eq
    rwa [bind_ret] at eq

variable {S : Type} {h : Handler E S}

/-- Exact criterion under a handler. Once the source is enabled, the
    combined computation must be safe and each of its executions must
    have ONE source execution accounting for both results, final state
    and bill. Two separately existential witnesses are insufficient. -/
theorem supplies_pair_iff {q : OmniTree E (A × B)} :
    Supplies h p (fun x => (f x,g x)) q ↔
      ∀ s, OmniWP h p s (fun _ _ _ => True) →
        OmniWP h q s (fun y t d =>
          ∃ x b, Exec h p s x t b ∧ f x = y.1 ∧ g x = y.2 ∧ b.covers d) := by
  constructor
  · intro impl s safe
    apply impl s _ _ _ safe.strongest
    rintro x _ u b d rfl cost run
    exact ⟨x,b,run,rfl,rfl,cost⟩
  · intro joint s P Q imp wp
    apply (joint s (wp.mono (fun _ _ _ _ => trivial))).mono
    rintro y t d ⟨x,b,run,l,r,cost⟩
    exact imp x y t b d (Prod.ext l r) cost (wp.sound run)

/-- Safe optimization order. Resolve any choices in a common producer,
    then derive both answers from that single implementation. -/
theorem Supplies.fanout {Y : Type} {project : X → Y} {shared : OmniTree E Y}
    {a : Y → A} {b : Y → B} {l : OmniTree E A} {r : OmniTree E B}
    (common : Supplies h p project shared)
    (left : Answers shared a l) (right : Answers shared b r) :
    Supplies h p (fun x => (a (project x),b (project x)))
      (Fanout.zip l r (left.shape_eq.symm.trans right.shape_eq)) := by
  intro s P Q imp wp
  let mid : Post Y S := fun y t d =>
    ∃ x k, project x = y ∧ k.covers d ∧ P x t k
  have step : OmniWP h shared s mid :=
    common s P mid (fun x y t k d eq cost hx => ⟨x,k,eq,cost,hx⟩) wp
  apply (left.pair right).supplies h s mid Q _ step
  rintro y z t k d eq cost ⟨x,u,rfl,first,hx⟩
  exact imp x z t u d eq ⟨first.1.trans cost.1,Nat.le_trans cost.2 first.2⟩ hx


namespace Fanout

/-- A local invariant on every possible return, including branches
    that a specific handler might never reach. -/
private def All (ok : A → Prop) : OmniTree E A → Prop
  | .ret x => ok x
  | .tau k => All ok k
  | .vis _ k => ∀ i, All ok (k i)

private theorem holds {ok : A → Prop} (valid : ∀ x, ok (f x)) (p : OmniTree E X) :
    All ok (materialize p f) := by
  induction p with
  | ret => exact valid _
  | tau _ ih => exact ih
  | vis _ _ ih => exact ih

private def certify (ok : A → Prop) (finish : ∀ a, ok a → B)
    (t : OmniTree E A) (h : All ok t) : OmniTree E B :=
  match t with
  | .ret x => .ret (finish x h)
  | .tau k => .tau (certify ok finish k h)
  | .vis e k => .vis e fun i => certify ok finish (k i) (h i)

private theorem certified {ok : A → Prop} {finish : ∀ a, ok a → B}
    (post : ∀ x h, finish (f x) h = g x) (p : OmniTree E X)
    (h : All ok (materialize p f)) :
    certify ok finish (materialize p f) h = materialize p g := by
  induction p with
  | ret x => exact congrArg OmniTree.ret (post x _)
  | tau _ ih => exact congrArg OmniTree.tau (ih _)
  | vis e k ih => exact congrArg (OmniTree.vis e) (funext fun i => ih i _)

end Fanout

namespace Feedback
variable {O V C : Type} {m : AgentMod I O E} {ask : O → A} {see : O → B}
  {l : m.State → V} {r : m.State → C}

/-- Only pairs with a common source state are valid loop inputs. The
    witness lives in Prop and no representative is needed at runtime. -/
def pairedState (l : X → V) (r : X → C) (x : X) :
    {bc : V × C // ∃ y, (l y,r y) = bc} :=
  ⟨(l x,r x),x,rfl⟩

private def together (a : Feedback m ask l) (b : Feedback m see r)
    (s : {bc : V × C // ∃ y, (l y,r y) = bc}) (i : I) :=
  let agree : shape (a.turn s.val.1 i) = shape (b.turn s.val.2 i) := by
    obtain ⟨⟨u,v⟩,x,h⟩ := s
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (a.correct x i).shape_eq.symm.trans (b.correct x i).shape_eq
  Fanout.zip (a.turn s.val.1 i) (b.turn s.val.2 i) agree

/-- A single shared interaction produces both current observations and
    the next pair of summaries. The output invariant reestablishes the
    input condition for the next turn. -/
def pair (a : Feedback m ask l) (b : Feedback m see r) :
    Feedback m (fun x => (ask x,see x)) (pairedState l r) where
  turn s i :=
    let ok := fun (z : (A × V) × (B × C)) => ∃ y, (l y,r y) = (z.1.2,z.2.2)
    Fanout.certify ok (fun z h => ((z.1.1,z.2.1),⟨(z.1.2,z.2.2),h⟩)) (together a b s i) (by
      obtain ⟨⟨u,v⟩,x,h⟩ := s
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      change Fanout.All ok (together a b (pairedState l r x) i)
      unfold together pairedState
      have joint := (a.correct x i).pair (b.correct x i)
      rw [← answers_iff.mp joint]
      exact Fanout.holds (fun z => ⟨z.2,rfl⟩) _)
  correct x i := by
    apply answers_iff.mpr
    have joint := (a.correct x i).pair (b.correct x i)
    suffices aux : ∀ (t : OmniTree E ((A × V) × (B × C)))
        (eq : materialize (m.turn x i) (fun z => ((ask z.1,l z.2),(see z.1,r z.2))) = t)
        (h : Fanout.All (fun z => ∃ y, (l y,r y) = (z.1.2,z.2.2)) t),
        materialize (m.turn x i) (fun z => ((ask z.1,see z.1),pairedState l r z.2)) =
          Fanout.certify (fun z => ∃ y, (l y,r y) = (z.1.2,z.2.2))
            (fun z pr => ((z.1.1,z.2.1),⟨(z.1.2,z.2.2),pr⟩)) t h by
      exact aux _ (answers_iff.mp joint) _
    rintro _ rfl h
    exact (Fanout.certified (fun _ _ => rfl) _ h).symm

end Feedback
end Sinter.Core.Observation
