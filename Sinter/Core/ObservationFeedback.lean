-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation

/-!
# Observations across repeated calls

A question answered once may discard data needed by the next call. To
use the same representation at a loop header, ask each turn for both
the visible answer and the projection of its successor. This local
condition gives an open simulation for every handler.

For a deterministic transition table the local condition becomes a
finite check. A failed check rules out the specified projection. Two
different successor projections need not yield different external
answers, so distinguishing a pair by a public trace is a separate test.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation
open Sinter.Core.Omni

variable {E : EffectSig} {I O A X B S : Type}

/-- The saved state is chosen before the next input. All replies to
    commands during a turn must support this same state projection. -/
structure Feedback (m : AgentMod I O E) (ask : O → A) (project : m.State → B) where
  turn : B → I → OmniTree E (A × B)
  correct : ∀ x i, Answers (m.turn x i)
    (fun r => (ask r.1, project r.2)) (turn (project x) i)

namespace Feedback
variable {m : AgentMod I O E} {ask : O → A} {project : m.State → B}

def machine (d : Feedback m ask project) : AgentMod I A E :=
  ⟨B, project m.start, d.turn⟩

/-- Closing the feedback wire preserves the visible answers under
    further linking. OpenRefines.prefixSim then covers finite prefixes
    whenever the source turns are safe. -/
theorem openRefines (d : Feedback m ask project) (h : Handler E S) :
    OpenRefines h (wrapMod id ask m) d.machine := by
  refine ⟨fun x b => project x = b, rfl, ?_⟩
  intro x b eq i
  change project x = b at eq
  subst b
  change Refines h (fun a b => a.1 = b.1 ∧ project a.2 = b.2)
    ((m.turn x i).bind fun r => .ret (ask r.1,r.2)) (d.turn (project x) i)
  rw [← answers_iff.mp (d.correct x i)]
  apply Refines.bind (Refines.refl h (m.turn x i))
  rintro _ _ rfl
  exact Refines.ret ⟨rfl,rfl⟩

section Deterministic
variable (step : X → I → O × X) (observe : O → A) (save : X → B)

def source (start : X) : AgentMod I O E :=
  ⟨X,start,fun x i => .ret (step x i)⟩

def delivery (x : X) (i : I) : A × B :=
  let r := step x i
  (observe r.1,save r.2)

/-- Equal summaries agree on each answer and stay equal on each
    successor. This is stronger than agreement at the current turn. -/
def Stable : Prop :=
  ∀ x y, save x = save y → ∀ i, delivery step observe save x i = delivery step observe save y i

theorem necessary {start : X} (d : Feedback (source (E := E) step start) observe save) :
    Stable step observe save := by
  intro x y eq i
  have commute (z : X) : OmniTree.ret (E := E) (delivery step observe save z i) =
      d.turn (save z) i := answers_iff.mp (d.correct z i)
  apply OmniTree.ret.inj (E := E)
  rw [commute,commute,eq]

/-- Any representative of the same summary can implement a turn.
    The representative need only be defined correctly on the image. -/
def fromStable (start : X) (repr : B → X) (sectionLaw : ∀ x, save (repr (save x)) = save x)
    (stable : Stable step observe save) :
    Feedback (source (E := E) step start) observe save where
  turn b i := .ret (delivery step observe save (repr b) i)
  correct x i := Answers.pure (stable x _ (sectionLaw x).symm i)

def replies (x : X) : List I → List A
  | [] => []
  | i :: is =>
    let r := step x i
    observe r.1 :: replies r.2 is

theorem replies_eq (stable : Stable step observe save) {x y : X} (eq : save x = save y)
    (is : List I) : replies step observe x is = replies step observe y is := by
  induction is generalizing x y with
  | nil => rfl
  | cons i is ih =>
    have turn := stable x y eq i
    unfold delivery at turn
    have head : observe (step x i).1 = observe (step y i).1 := congrArg Prod.fst turn
    have tail : save (step x i).2 = save (step y i).2 := congrArg Prod.snd turn
    simp only [replies,head,ih tail]

/-- The response function on finite future input lists is itself
    stable. By `replies_eq`, every stable projection refines its kernel.
    This characterizes the coarsest partition when all inputs remain
    legal. The response function may close over the whole source state. -/
theorem future_stable : Stable step observe (replies step observe) := by
  intro x y eq i
  refine Prod.ext ?_ ?_
  · exact (List.cons.inj (congrFun eq [i])).1
  · funext is
    exact (List.cons.inj (congrFun eq (i::is))).2

variable [DecidableEq A] [DecidableEq B]

/-- Exhaustive diagnosis for small finite domains. The witness identifies
    the two source states and the input on which their deliveries disagree. -/
def conflict? (states : List X) (inputs : List I) : Option (X × X × I) :=
  states.findSome? fun x => states.findSome? fun y =>
    if save x = save y then
      inputs.findSome? fun i =>
        if delivery step observe save x i = delivery step observe save y i then none
        else some (x,y,i)
    else none

/-- A reported collision rules out this representation even when the
    samples cover only part of the state and input spaces. -/
theorem conflict_some {states : List X} {inputs : List I} {x y : X} {i : I}
    (hit : conflict? step observe save states inputs = some (x,y,i)) :
    save x = save y ∧ delivery step observe save x i ≠ delivery step observe save y i := by
  obtain ⟨_,x',_,_,hx,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨_,y',_,_,hy,_⟩ := List.findSome?_eq_some_iff.mp hx
  split at hy
  · obtain ⟨_,i',_,_,hi,_⟩ := List.findSome?_eq_some_iff.mp hy
    split at hi
    · contradiction
    · cases hi; exact ⟨by assumption, by assumption⟩
  · contradiction

theorem conflict_none_iff {states : List X} {inputs : List I}
    (total : ∀ x, x ∈ states) (allInputs : ∀ i, i ∈ inputs) :
    conflict? step observe save states inputs = none ↔ Stable step observe save := by
  simp only [conflict?, List.findSome?_eq_none_iff]
  constructor
  · intro h x y eq i
    have cell := h x (total x) y (total y)
    rw [ite_eq_left eq,List.findSome?_eq_none_iff] at cell
    specialize cell i (allInputs i)
    split at cell
    · assumption
    · contradiction
  · intro h x _ y _
    split
    · rename_i eq
      apply List.findSome?_eq_none_iff.mpr
      intro i _
      rw [ite_eq_left (h x y eq i)]
    · rfl

/-- Finite reference synthesis. A summary in the image always has a
    representative. The fallback state handles unreachable encodings. -/
def synthesize? (start : X) (states : List X) (inputs : List I)
    (total : ∀ x, x ∈ states) (allInputs : ∀ i, i ∈ inputs) :
    Option (Feedback (source (E := E) step start) observe save) :=
  if ok : conflict? step observe save states inputs = none then
    let find := fun b => states.find? fun x => decide (save x = b)
    have sectionLaw : ∀ x, save ((find (save x)).getD start) = save x := by
      intro x
      cases eq : find (save x) with
      | none =>
        have absent := List.find?_eq_none.mp eq x (total x)
        exact False.elim (absent (decide_eq_true rfl))
      | some y =>
        have arrived := List.find?_some eq
        exact of_decide_eq_true arrived
    some (fromStable step observe save start (fun b => (find b).getD start)
      sectionLaw ((conflict_none_iff step observe save total allInputs).mp ok))
  else none

/-- With complete enumerations, failure rules out every implementation
    satisfying this projection on every table state. A client that can
    prove some states unreachable may admit a smaller implementation. -/
theorem synthesize_iff (start : X) (states : List X) (inputs : List I)
    (total : ∀ x, x ∈ states) (allInputs : ∀ i, i ∈ inputs) :
    (synthesize? (E := E) step observe save start states inputs total allInputs).isSome = true ↔
      Nonempty (Feedback (source (E := E) step start) observe save) := by
  constructor
  · intro ok
    exact ⟨Option.get _ ok⟩
  · rintro ⟨d⟩
    have h := (conflict_none_iff step observe save total allInputs).mpr
      (necessary step observe save d)
    unfold synthesize?
    rw [dite_eq_left h]
    rfl

end Deterministic
end Feedback
end Sinter.Core.Observation
