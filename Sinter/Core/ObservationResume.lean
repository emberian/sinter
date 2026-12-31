-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationRecurrence
import Sinter.Core.ObservationFeedback

/-! A projected recurrence can be suspended, queried and resumed.
Each caller sees an early observation, chooses a legal question, and
receives a late answer before deciding which inputs to commit. Both
decisions can involve commands, including ones with multiple replies.
The implementation keeps only the early observation and saved data
between turns. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Resume
open Sinter.Core.Omni

variable {S I V B A R : Type} {E : EffectSig} {Q : V → Type}
  {early : S → V} {want : (s : S) → Q (early s) → A}

/-- The caller can change policy at every turn. A question may depend on
the early observation. Its answer can influence both the public result
and the updates to commit. -/
structure Policy (E : EffectSig) (Q : V → Type) (A I R : Type) where
  choose : (v : V) → OmniTree E (Q v)
  commit : (v : V) → Q v → A → OmniTree E (R × List I)

/-- Reference implementation of one interruption. -/
def source (step : S → I → S) (start : S) (early : S → V)
    (want : (s : S) → Q (early s) → A) : AgentMod (Policy E Q A I R) R E where
  State := S
  start := start
  turn s p := (p.choose (early s)).bind fun q =>
    (p.commit (early s) q (want s q)).bind fun r =>
      .ret (r.1, r.2.foldl step s)

/-- The saved state must support the next turn even when the commit
differs from the query. Checking commutation on single inputs suffices
for every subsequent sequence of interactive policies. -/
def compile (d : Deferred early Q want B)
    (step : S → I → S) (next : V × B → I → V × B)
    (turn : ∀ s i, d.pack (step s i) = next (d.pack s) i) (start : S) :
    Feedback (source (E := E) (R := R) step start early want) id d.pack where
  turn t p := (p.choose t.1).bind fun q =>
    (p.commit t.1 q (d.read t.1 t.2 q)).bind fun r =>
      .ret (r.1, r.2.foldl next t)
  correct s p := by
    change Answers ((p.choose (early s)).bind fun q =>
        (p.commit (early s) q (want s q)).bind fun r => .ret (r.1, r.2.foldl step s))
      (fun r => (r.1, d.pack r.2)) _
    refine Answers.bind (Answers.id _) (fun q => ?_)
    simp only [id, Deferred.pack]
    rw [d.correct s q]
    refine Answers.bind (Answers.id (p.commit (early s) q (want s q))) (fun r => ?_)
    apply Answers.pure
    exact Prod.ext rfl (Recurrence.left step d.pack next turn d.pack id
      (fun _ => rfl) s (d.pack s) rfl r.2)

/-- Ask for the observation *if* the loop were advanced by a proposed
chunk. This leaves the current state intact. The caller can choose a
different chunk after seeing the prediction. -/
def preview (step : S → I → S) (early : S → V) (save : S → B)
    (next : V × B → I → V × B)
    (turn : ∀ s i, (early (step s i), save (step s i)) = next (early s,save s) i)
    (trial : (v : V) → Q v → List I) :
    Deferred early Q (fun s q => early ((trial (early s) q).foldl step s)) B where
  save := save
  read v b q := ((trial v q).foldl next (v,b)).1
  correct s q :=
    (Recurrence.left step (fun s => (early s,save s)) next turn early
      Prod.fst (fun _ => rfl) s (early s,save s) rfl (trial (early s) q)).symm

/-- A single finite experiment can certify that an open summary retains
exactly the distinctions needed for every public trace. -/
theorem complete (step : S → I → V × S) (save : S → B)
    (stable : Feedback.Stable step id save) (probe : List I)
    (separate : ∀ s t, Feedback.replies step id s probe = Feedback.replies step id t probe →
      save s = save t) (s t : S) :
    Feedback.replies step id s = Feedback.replies step id t ↔ save s = save t :=
  ⟨fun h => separate s t (congrFun h probe),
   fun h => funext (Feedback.replies_eq step id save stable h)⟩

/-- The live loop and the saved checkpoint may have different layouts.
Only states at reachable cuts require a lossless round trip. Reconstruction
is paid once on resume, independently of the number of later inputs. -/
theorem checkpoint {K : Type} (step : S → I → S) (save : S → B) (next : B → I → B)
    (turn : ∀ s i, save (step s i) = next (save s) i)
    (inv : B → Prop) (preserve : ∀ b i, inv b → inv (next b i))
    (freeze : B → K) (thaw : K → B) (recover : ∀ b, inv b → thaw (freeze b) = b)
    (seed : S) (ok : inv (save seed)) (before after : List I) :
    save ((before ++ after).foldl step seed) =
      after.foldl next (thaw (freeze (before.foldl next (save seed)))) := by
  have closed (b : B) (h : inv b) : inv (before.foldl next b) := by
    induction before generalizing b with
    | nil => exact h
    | cons i xs ih => exact ih _ (preserve b i h)
  rw [recover _ (closed _ ok)]
  exact (Recurrence.left step save next turn save id (fun _ => rfl)
    seed _ rfl (before ++ after)).trans List.foldl_append

end Sinter.Core.Observation.Resume
