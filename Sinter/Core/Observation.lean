-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.OmniTower

/-!
An observation is the part of a producer's result exposed to the next
continuation. The continuation may issue arbitrary commands and branch
on their replies. This module gives a sufficient, handler-independent
contract for replacing a producer. Equality here includes silent steps.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation
open Sinter.Core.Omni

variable {E F : EffectSig} {X A B C R S T : Type}

/-- Supply the answer directly, with the same interaction tree at every
    continuation. Only the answer is promised to the continuation. -/
def Answers (source : OmniTree E X) (ask : X → A) (target : OmniTree E A) : Prop :=
  ∀ (R : Type) (k : A → OmniTree E R), source.bind (fun x => k (ask x)) = target.bind k

theorem Answers.pure {x : X} {ask : X → A} {a : A} (h : ask x = a) :
    Answers (E := E) (.ret x) ask (.ret a) := by
  intro _ k
  exact congrArg k h

variable {p : OmniTree E X} {q : OmniTree E A} {r : OmniTree E B}
  {f : X → A} {g : A → B}

theorem Answers.id (p : OmniTree E X) : Answers p (fun x => x) p :=
  fun _ _ => rfl

theorem Answers.comp (a : Answers p f q) (b : Answers q g r) :
    Answers p (g ∘ f) r :=
  fun _ k => (a _ (fun x => k (g x))).trans (b _ k)

theorem bind_assoc (p : OmniTree E X) (u : X → OmniTree E A) (k : A → OmniTree E R) :
    (p.bind u).bind k = p.bind (fun x => (u x).bind k) := by
  induction p with
  | ret => rfl
  | tau _ ih => exact congrArg OmniTree.tau ih
  | vis op _ ih => exact congrArg (OmniTree.vis op) (funext ih)

/-- Pull a request through a call. The producer need only supply f x
    when the remaining computation can answer its question using f x. -/
theorem Answers.bind (a : Answers p f q) {u : X → OmniTree E B}
    {v : A → OmniTree E C} {ask : B → C}
    (b : ∀ x, Answers (u x) ask (v (f x))) :
    Answers (p.bind u) ask (q.bind v) := by
  intro _ k
  rw [bind_assoc, bind_assoc]
  exact (congrArg (OmniTree.bind p) (funext fun x => b x _ k)).trans (a _ (fun y => (v y).bind k))

theorem bind_ret (p : OmniTree E X) : p.bind OmniTree.ret = p := by
  induction p with
  | ret => rfl
  | tau _ ih => exact congrArg OmniTree.tau ih
  | vis op _ ih => exact congrArg (OmniTree.vis op) (funext ih)

/-- The original representation always supplies a fallback plan. -/
def materialize (p : OmniTree E X) (f : X → A) : OmniTree E A :=
  p.bind fun x => .ret (f x)

theorem answers_iff : Answers p f q ↔ materialize p f = q := by
  constructor
  · intro a
    exact (a _ .ret).trans (bind_ret q)
  · rintro rfl _ k
    exact (bind_assoc p (fun x => .ret (f x)) k).symm

/-- Convert a richer answer into a weaker one, without rerunning the
    producer. The decoder can close over evidence supplied by the caller. -/
theorem Answers.decode (a : Answers p f q) (read : A → B) {want : X → B}
    (law : ∀ x, read (f x) = want x) :
    Answers p want (materialize q read) := by
  have eq : read ∘ f = want := funext law
  rw [← eq]
  exact a.comp (answers_iff.mpr rfl)

/-- Semantic limit on any decoder in this context, independent of the
    representation of the target program. -/
theorem cannot_decode {x y : X} {want : X → B} (same : f x = f y)
    (different : want x ≠ want y) :
    ¬ ∃ read : A → B, ∀ z, read (f z) = want z := by
  rintro ⟨read,law⟩
  exact different ((law x).symm.trans ((congrArg read same).trans (law y)))

/-- Handler-specific implementations may resolve choices or lower cost.
    They still owe every visible event, the same final handler state and
    the requested answer. This is a one-way refinement. -/
def Supplies (h : Handler E S) (p : OmniTree E X) (f : X → A) (q : OmniTree E A) :=
  Refines h (fun x y => f x = y) p q

variable {h : Handler E S}

theorem Answers.supplies (a : Answers p f q) (h : Handler E S) : Supplies h p f q := by
  intro s P Q imp wp
  rw [← answers_iff.mp a, materialize, wp_bind]
  exact wp.mono fun x u b ok => .ret (imp x (f x) u b (b.seq .idle) rfl
    (by rw [Grade.seq_idle]; exact ⟨rfl,Nat.le_refl _⟩) ok)

/-- The next client is unrestricted once it has the answer. -/
theorem Supplies.client (a : Supplies h p f q) (k : A → OmniTree E R) :
    Refines h Eq (p.bind (fun x => k (f x))) (q.bind k) := by
  apply Refines.bind a
  rintro x _ rfl
  exact Refines.refl h _

/-- Observation selection and implementation lowering can be proved
    separately. The latter can change effect signatures and state. -/
theorem Answers.lower (a : Answers p f q) (k : A → OmniTree E R)
    {j : Handler F T} {c : Lowering E F} {rel : S → T → Prop} {s : S} {t : T}
    {P : Post R S} {Q : Post R T} (impl : Implements c h j rel) (initial : rel s t)
    (wp : OmniWP h (p.bind (fun x => k (f x))) s P)
    (post : ∀ x u v b d, rel u v → b.covers d → P x u b → Q x v d) :
    OmniWP j (Omni.lower c (q.bind k)) t Q := by
  rw [a _ k] at wp
  exact omni_forward_sim impl wp initial post

variable {I : Type} {source : I → OmniTree E X}

/-- An implementation carries an executable input projection. A planner
    can compare the retained inputs of two plans for the same question.
    The projection specifies semantic dependence. Costs and permission
    to discard a physical owner need separate evidence. -/
structure Plan (source : I → OmniTree E X) (ask : X → A) where
  Input : Type
  project : I → Input
  run : Input → OmniTree E A
  correct : ∀ i, Answers (source i) ask (run (project i))

namespace Plan

def fallback (source : I → OmniTree E X) (ask : X → A) : Plan source ask where
  Input := I
  project := id
  run i := materialize (source i) ask
  correct _ := answers_iff.mpr rfl

/-- Dispatch before running either producer. The retained input records
    the chosen branch and only the data needed by that branch. -/
def select (useLeft : I → Bool) (left right : Plan source f) : Plan source f where
  Input := Sum left.Input right.Input
  project i := if useLeft i then .inl (left.project i) else .inr (right.project i)
  run := Sum.elim left.run right.run
  correct i := by
    split
    · exact left.correct i
    · exact right.correct i

/-- All clients of this answer are insensitive to changes outside the
    projection. The observable contract still includes producer effects. -/
theorem frame (a : Plan source f) {i j : I} (same : a.project i = a.project j)
    (k : A → OmniTree E R) :
    (source i).bind (fun x => k (f x)) = (source j).bind (fun x => k (f x)) := by
  rw [a.correct i R k, a.correct j R k, same]

/-- Retain the first projection while passing its answer straight to a
    second plan. No assumption is made about their intermediate inputs. -/
def through (a : Plan source f) {u : X → OmniTree E B} {v : A → OmniTree E C}
    {ask : B → C} (b : ∀ x, Answers (u x) ask (v (f x))) :
    Plan (fun i => (source i).bind u) ask where
  Input := a.Input
  project := a.project
  run i := (a.run i).bind v
  correct i := (a.correct i).bind b

end Plan

/-- The client sees the early answer and then chooses a question, possibly
    through an effectful interaction. The implementation must fix one
    retained value before that choice. The type of legal questions can
    depend on what the client was told. -/
structure Deferred {V : Type} (early : X → V) (Question : V → Type)
    (want : (x : X) → Question (early x) → A) (Saved : Type) where
  save : X → Saved
  read : (v : V) → Saved → Question v → A
  correct : ∀ x q, read (early x) (save x) q = want x q

namespace Deferred

variable {V Saved : Type} {early : X → V} {Question : V → Type}
  {want : (x : X) → Question (early x) → A}

def pack (d : Deferred early Question want Saved) (x : X) := (early x, d.save x)

/-- A plan for the early delivery and the private residual suffices for
    every legal later choice. Keep the original chooser and continuation,
    even if a particular answer is constant. -/
def serve (d : Deferred early Question want Saved) (a : Plan source d.pack)
    (choose : (v : V) → OmniTree E (Question v))
    (finish : (v : V) → Question v → A → OmniTree E R) :
    Plan (fun i => (source i).bind fun x =>
      (choose (early x)).bind fun q => finish (early x) q (want x q)) id :=
  a.through (v := fun pair => (choose pair.1).bind fun q =>
    finish pair.1 q (d.read pair.1 pair.2 q)) (fun x => by
      simp only [pack, d.correct]
      exact Answers.id _)

end Deferred

end Sinter.Core.Observation
