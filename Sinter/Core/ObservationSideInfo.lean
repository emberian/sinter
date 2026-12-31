-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation

/-!
# Observations with receiver context

The source produces x. A receiver has context y and can ask questions
whose type depends on y. The producer can specialize only to reveal y.
A constant projection models receiver-only information. The identity
projection makes the entire context available before encoding.

The communication measure here is the message alphabet. Availability,
ownership and the cost of computing a code remain distinct obligations.
-/
set_option autoImplicit false

namespace Sinter.Core.Observation.SideInfo
open Sinter.Core.Omni

structure Demand (X Y : Type) (Q : Y → Type) (A : Type) where
  legal : X → Y → Prop
  want : X → (y : Y) → Q y → A

variable {X Y P Z M N A : Type} {Q : Y → Type}

def hidden (_ : Y) : Unit := ()

/-- A single message must serve all later questions. A decoder can
decline inputs outside its contract. -/
structure Code (d : Demand X Y Q A) (reveal : Y → P) (M : Type) where
  encode : X → P → M
  read : M → (y : Y) → Q y → Option A
  correct : ∀ x y, d.legal x y → ∀ q, read (encode x (reveal y)) y q = some (d.want x y q)

/-- Two results can share a message at p if every receiver who could
see either of them at p must receive the same answers. -/
def Agree (d : Demand X Y Q A) (reveal : Y → P) (p : P) (x z : X) :=
  ∀ y, reveal y = p → d.legal x y → d.legal z y → ∀ q, d.want x y q = d.want z y q

def Safe (d : Demand X Y Q A) (reveal : Y → P) (encode : X → P → M) :=
  ∀ p x z, encode x p = encode z p → Agree d reveal p x z

variable {d : Demand X Y Q A} {reveal : Y → P} {enc : X → P → M}

theorem Code.safe (c : Code d reveal M) : Safe d reveal c.encode := by
  rintro p x z eq y rfl hx hz q
  have h := c.correct x y hx q
  rw [eq,c.correct z y hz q] at h
  exact (Option.some.inj h).symm

/-- A producer with more information can run a plan for a coarser
view, provided the old view can be computed from the new one. -/
def Code.refine (c : Code d reveal M) (view : Y → Z) (project : Z → P)
    (law : ∀ y, project (view y) = reveal y) : Code d view M where
  encode x z := c.encode x (project z)
  read := c.read
  correct x y ok q := by rw [law]; exact c.correct x y ok q

section Product
variable {U V B : Type} {T : V → Type} {e : Demand U V T B} {showRight : V → Z}

/-- Two independent observations with their respective contexts.
A planner can compare separate messages against a joint encoding. -/
def Demand.prod (d : Demand X Y Q A) (e : Demand U V T B) :
    Demand (X × U) (Y × V) (fun y => Q y.1 × T y.2) (A × B) where
  legal x y := d.legal x.1 y.1 ∧ e.legal x.2 y.2
  want x y q := (d.want x.1 y.1 q.1, e.want x.2 y.2 q.2)

def Code.prod (c : Code d reveal M) (b : Code e showRight N) :
    Code (d.prod e) (Prod.map reveal showRight) (M × N) where
  encode x p := (c.encode x.1 p.1, b.encode x.2 p.2)
  read m y q := Prod.mk <$> c.read m.1 y.1 q.1 <*> b.read m.2 y.2 q.2
  correct x y h q := by
    simp only [Prod.map,c.correct _ _ h.1,b.correct _ _ h.2]
    rfl

end Product

/-- A finite reference decoder, searching for any representative
compatible with the received context and message. -/
def decode (d : Demand X Y Q A) [∀ x y, Decidable (d.legal x y)]
    (reveal : Y → P) (enc : X → P → M) [DecidableEq M]
    (xs : List X) (m : M) (y : Y) (q : Q y) : Option A := do
  let x ← xs.find? fun x => decide (d.legal x y ∧ enc x (reveal y) = m)
  return d.want x y q

section Finite
variable [∀ x y, Decidable (d.legal x y)] [DecidableEq M]

/-- Coverage is required only for inputs that may actually occur. -/
def Safe.code (safe : Safe d reveal enc) (xs : List X)
    (cover : ∀ x y, d.legal x y → x ∈ xs) : Code d reveal M where
  encode := enc
  read := decode d reveal enc xs
  correct x y ok q := by
    unfold decode
    cases h : xs.find? (fun z => decide (d.legal z y ∧ enc z (reveal y) = enc x (reveal y))) with
    | none =>
      exact False.elim (List.find?_eq_none.mp h x (cover x y ok) (decide_eq_true ⟨ok,rfl⟩))
    | some z =>
      have mem : decide (d.legal z y ∧ enc z (reveal y) = enc x (reveal y)) = true :=
        List.find?_some (p := fun t => decide (d.legal t y ∧ enc t (reveal y) = enc x (reveal y))) h
      obtain ⟨hz,eq⟩ := of_decide_eq_true mem
      exact congrArg some (safe _ z x eq y rfl hz ok q)

theorem criterion (xs : List X) (cover : ∀ x y, d.legal x y → x ∈ xs) :
    Safe d reveal enc ↔ ∃ c : Code d reveal M, c.encode = enc := by
  constructor
  · exact fun h => ⟨h.code xs cover,rfl⟩
  · rintro ⟨c,rfl⟩
    exact c.safe

end Finite

/-- Ignore arbitrary encoder choices on impossible inputs. In
particular an impossible middle point cannot force two live
messages at the same producer view to coincide. -/
def Live (d : Demand X Y Q A) (reveal : Y → P) (p : P) (x : X) :=
  ∃ y, reveal y = p ∧ d.legal x y

def Coarsens (d : Demand X Y Q A) (reveal : Y → P) (f : X → P → M) (g : X → P → N) :=
  ∀ p x z, Live d reveal p x → Live d reveal p z → f x p = f z p → g x p = g z p

def Coarsest (d : Demand X Y Q A) (reveal : Y → P) (enc : X → P → M) :=
  Safe d reveal enc ∧ ∀ (N : Type) (f : X → P → N), Safe d reveal f → Coarsens d reveal f enc

variable {p : P} {x z : X}

theorem Agree.refl (d : Demand X Y Q A) (reveal : Y → P) (p : P) (x : X) :
    Agree d reveal p x x := fun _ _ _ _ _ => rfl

theorem Agree.symm (h : Agree d reveal p x z) : Agree d reveal p z x :=
  fun y hy hz hx q => (h y hy hx hz q).symm

/-- A single incompatible pair connected by two individually permitted
merges rules out every common coarsening, whatever its alphabet. -/
theorem no_common_coarsening {B : Type} {f : X → P → M} {g : X → P → N}
    {mid : X} (l : f x p = f mid p) (r : g mid p = g z p)
    (live : Live d reveal p mid) (bad : ¬Agree d reveal p x z) (h : X → P → B)
    (left : Coarsens d reveal f h) (right : Coarsens d reveal g h) : ¬Safe d reveal h :=
  fun ok => bad fun y eq hx hz =>
    ok p x z ((left p x mid ⟨y,eq,hx⟩ live l).trans
      (right p mid z live ⟨y,eq,hz⟩ r)) y eq hx hz

def TransitiveAt (d : Demand X Y Q A) (reveal : Y → P) (p : P) :=
  ∀ {x y z}, Live d reveal p y → Agree d reveal p x y → Agree d reveal p y z → Agree d reveal p x z

/-- A coarsest code must identify every pair that can safely be
merged in isolation. Hence contextual agreement must be transitive. -/
theorem Coarsest.transitive [DecidableEq X] [DecidableEq P]
    (best : Coarsest d reveal enc) (p : P) : TransitiveAt d reveal p := by
  have merge (u v : X) (hu : Live d reveal p u) (hv : Live d reveal p v)
      (ok : Agree d reveal p u v) : enc u p = enc v p := by
    let f := fun (t : X) (i : P) => if i = p ∧ t = v then u else t
    have safe : Safe d reveal f := by
      intro i a b eq
      unfold f at eq
      split at eq <;> split at eq
      · next av bv => rw [av.2,bv.2]; exact Agree.refl _ _ _ _
      · next av _ => rw [av.1,av.2,← eq]; exact ok.symm
      · next _ bv => rw [bv.1,bv.2,eq]; exact ok
      · rw [eq]; exact Agree.refl _ _ _ _
    exact best.2 X f safe p u v hu hv (by simp [f])
  intro a b c hb left right y eq ha hc
  exact best.1 p a c ((merge a b ⟨y,eq,ha⟩ hb left).trans
    (merge b c hb ⟨y,eq,hc⟩ right)) y eq ha hc

/-- An executable class label when agreement is decidable. -/
def representative (d : Demand X Y Q A) (reveal : Y → P)
    [∀ p x z, Decidable (Agree d reveal p x z)] [∀ p x, Decidable (Live d reveal p x)]
    (xs : List X) (x : X) (p : P) : Option X :=
  if Live d reveal p x then
    xs.find? fun z => decide (Live d reveal p z ∧ Agree d reveal p x z)
  else none

theorem representative_coarsest [∀ p x z, Decidable (Agree d reveal p x z)]
    [∀ p x, Decidable (Live d reveal p x)]
    (xs : List X) (all : ∀ x, x ∈ xs) (trans : ∀ p, TransitiveAt d reveal p) :
    Coarsest d reveal (representative d reveal xs) := by
  have found (p : P) (x : X) (hx : Live d reveal p x) :
      ∃ z, representative d reveal xs x p = some z ∧ Live d reveal p z ∧ Agree d reveal p x z := by
    rw [representative,ite_eq_left hx]
    cases h : xs.find? (fun z => decide (Live d reveal p z ∧ Agree d reveal p x z)) with
    | none => exact False.elim (List.find?_eq_none.mp h x (all x) (decide_eq_true ⟨hx,Agree.refl _ _ _ _⟩))
    | some z =>
      exact ⟨z,rfl,of_decide_eq_true (List.find?_some
        (p := fun t => decide (Live d reveal p t ∧ Agree d reveal p x t)) h)⟩
  constructor
  · intro p x z eq y he hx hz
    obtain ⟨a,ha,live,left⟩ := found p x ⟨y,he,hx⟩
    obtain ⟨b,hb,_,right⟩ := found p z ⟨y,he,hz⟩
    rw [ha,hb] at eq
    cases eq
    exact trans p live left right.symm y he hx hz
  · intro N f ok p x z hx hz eq
    have same := ok p x z eq
    rw [representative,representative,ite_eq_left hx,ite_eq_left hz]
    apply congrArg (fun pred => xs.find? pred)
    funext t
    have iff : Agree d reveal p x t ↔ Agree d reveal p z t :=
      ⟨trans p hx same.symm,trans p hz same⟩
    simp [iff]

/-- For finite inputs and decidable agreement, transitivity exactly
characterizes the existence of a coarsest executable code. -/
theorem coarsest_iff [DecidableEq X] [DecidableEq P] [∀ x y, Decidable (d.legal x y)]
    [∀ p x z, Decidable (Agree d reveal p x z)] [∀ p x, Decidable (Live d reveal p x)]
    (xs : List X) (all : ∀ x, x ∈ xs) :
    (∃ (B : Type) (c : Code d reveal B), Coarsest d reveal c.encode) ↔
      ∀ p, TransitiveAt d reveal p := by
  constructor
  · rintro ⟨_,_,best⟩
    exact best.transitive
  · intro trans
    have h := representative_coarsest xs all trans
    exact ⟨_,h.1.code xs (fun x _ _ => all x),h⟩

/-- Early knowledge makes all live inputs at a view comparable
in that exact context. Thus the obstruction above disappears. -/
theorem transitive_known (d : Demand X Y Q A) (y : Y) : TransitiveAt d id y := by
  rintro x m z ⟨u,rfl,possible⟩ left right t eq hx hz q
  change t = u at eq
  subst t
  exact (left _ rfl hx possible q).trans (right _ rfl possible hz q)

variable {E : EffectSig} {I R : Type} {source : I → OmniTree E X}

/-- All possible replies count, including ones a specific handler
might disable. This is the same handler-independent scope as Answers. -/
def ValidAt (d : Demand X Y Q A) (y : Y) : OmniTree E X → Prop
  | .ret x => d.legal x y
  | .tau t => ValidAt d y t
  | .vis _ next => ∀ r, ValidAt d y (next r)

structure Input (d : Demand X Y Q A) (source : I → OmniTree E X) where
  arg : I
  context : Y
  valid : ValidAt d context (source arg)

namespace Code

variable (c : Code d reveal M)
  (sender : (p : P) → Plan source (fun x => c.encode x p))

/-- The emitter sees the ordinary input and the revealed part of
the context. It cannot specialize to any further receiver choices. -/
def emit (i : I) (p : P) : OmniTree E M :=
  (sender p).run ((sender p).project i)

private theorem read_bind (y : Y) (consume : (Q y → Option A) → OmniTree E R)
    {t : OmniTree E X} (ok : ValidAt d y t) :
    t.bind (fun x => consume (fun q => some (d.want x y q))) =
      t.bind (fun x => consume (c.read (c.encode x (reveal y)) y)) := by
  induction t with
  | ret x =>
    exact congrArg consume (funext fun q => (c.correct x y ok q).symm)
  | tau _ ih => exact congrArg OmniTree.tau (ih ok)
  | vis op _ ih => exact congrArg (OmniTree.vis op) (funext fun r => ih r (ok r))

/-- The sender's plan supplies the response function at every
compatible context, before any particular question is chosen. -/
theorem answers (i : I) (y : Y) (ok : ValidAt d y (source i)) :
    Answers (source i) (fun x q => some (d.want x y q))
      (materialize (c.emit sender i (reveal y)) (fun m => c.read m y)) := by
  intro B k
  rw [c.read_bind y k ok,materialize,bind_assoc]
  exact (sender (reveal y)).correct i B (fun m => k (c.read m y))

/-- The receiver gets a response function. It can issue arbitrarily
many questions, choosing later ones based on earlier answers and
effects. The emitter executes once, before any of these questions.
Its input projection is indexed by the producer view alone. -/
def serve (consume : (y : Y) → (Q y → Option A) → OmniTree E R) :
    Plan (fun i : Input d source => (source i.arg).bind fun x =>
      consume i.context (fun q => some (d.want x i.context q))) id where
  Input := Σ y : Y, (sender (reveal y)).Input
  project i := ⟨i.context,(sender (reveal i.context)).project i.arg⟩
  run i := (sender (reveal i.1)).run i.2 |>.bind fun m => consume i.1 (c.read m i.1)
  correct i := by
    have answer := (sender (reveal i.context)).correct i.arg R
      (fun m => consume i.context (c.read m i.context))
    rw [c.read_bind i.context (consume i.context) i.valid,answer]
    exact Answers.id _

end Code
end Sinter.Core.Observation.SideInfo
