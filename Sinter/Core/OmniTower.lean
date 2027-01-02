/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Towers.Core
import Sinter.Core.RepIso

/-!
# Omnisemantics at a skew boundary

Finite interaction trees describe a turn. A coalgebra on turn states can keep
serving requests forever. Total correctness of a turn and observation of a
finite prefix of a server therefore have different induction principles.

See Charguéraud et al. §§2,6, Vistrup et al. §3, Sammler et al. §3 and
Rideau's appendices MutualImplementation and Lifting.
-/
set_option autoImplicit false
open Trjitt.SkewSpan
namespace Sinter.Core.Omni

structure EffectSig where
  Cmd : Type
  Reply : Cmd → Type

abbrev EffectSig.sum (E F : EffectSig) : EffectSig :=
  ⟨Sum E.Cmd F.Cmd, Sum.elim E.Reply F.Reply⟩

inductive Memory where
  | load (cap addr : UInt64)
  | store (cap addr value : UInt64)

structure CAS where
  expected : UInt64
  desired : UInt64

abbrev MemCapE : EffectSig := ⟨Memory, fun | .load .. => UInt64 | .store .. => Unit⟩
abbrev NondetE : EffectSig := ⟨Nat, fun _ => Nat⟩
abbrev AtomicE : EffectSig := ⟨CAS, fun _ => Bool⟩
abbrev SyscallE : EffectSig := ⟨UInt64, fun _ => UInt64⟩
abbrev ObservePtE : EffectSig := ⟨Nat, fun _ => Unit⟩
abbrev CostCreditE : EffectSig := ⟨Nat, fun _ => Unit⟩

abbrev Menu := MemCapE.sum (NondetE.sum (AtomicE.sum (SyscallE.sum (ObservePtE.sum CostCreditE))))

inductive Event where
  | syscall (request answer : UInt64)
  | observe (point : Nat)
  deriving DecidableEq, Repr

@[ext] structure Grade (V : Type := Event) where
  trace : List V
  cost : Nat
  deriving DecidableEq, Repr

namespace Grade
variable {V : Type}
def idle : Grade V := ⟨[], 0⟩
def seq (a b : Grade V) : Grade V := ⟨a.trace ++ b.trace, a.cost + b.cost⟩
@[simp] theorem idle_seq (a : Grade V) : idle.seq a = a := by simp [idle, seq]
@[simp] theorem seq_idle (a : Grade V) : a.seq idle = a := by simp [idle, seq]
theorem assoc (a b c : Grade V) : (a.seq b).seq c = a.seq (b.seq c) := by
  simp [seq, List.append_assoc, Nat.add_assoc]

def covers (a b : Grade V) := a.trace = b.trace ∧ b.cost ≤ a.cost
theorem covers.seq {a b c d : Grade V} (h : a.covers b) (k : c.covers d) :
    (a.seq c).covers (b.seq d) :=
  ⟨by simp only [Grade.seq, h.1, k.1], Nat.add_le_add h.2 k.2⟩
end Grade

abbrev Bill := Grade Event
variable {E F : EffectSig} {S T R U V X Y : Type}

/-- A relational effect handler. Lack of a legal reply means stuck. -/
abbrev Handler (E : EffectSig) (S : Type) :=
  (e : E.Cmd) → S → E.Reply e → S → Bill → Prop

def Handler.sum (h : Handler E S) (k : Handler F S) : Handler (E.sum F) S
  | .inl e => h e
  | .inr e => k e

def wp_handler (h : Handler E S) (e : E.Cmd) (s : S)
    (Q : E.Reply e → S → Bill → Prop) : Prop :=
  (∃ a t b, h e s a t b) ∧ ∀ a t b, h e s a t b → Q a t b

theorem wp_handler_mono {h : Handler E S} {e : E.Cmd} {s : S} {P Q : E.Reply e → S → Bill → Prop}
    (imp : ∀ a t b, P a t b → Q a t b) (p : wp_handler h e s P) : wp_handler h e s Q :=
  ⟨p.1, fun a t b r => imp _ _ _ (p.2 a t b r)⟩

def demonic : Handler NondetE S :=
  fun n s i t b => i < n ∧ t = s ∧ b = .idle

def syscall (allowed : UInt64 → UInt64 → Prop) : Handler SyscallE S :=
  fun req s ans t b => allowed req ans ∧ t = s ∧ b = ⟨[.syscall req ans], 0⟩

def observe : Handler ObservePtE S :=
  fun p s _ t b => t = s ∧ b = ⟨[.observe p], 0⟩

def charge : Handler CostCreditE S :=
  fun n s _ t b => t = s ∧ b = ⟨[], n⟩

def cas : Handler AtomicE UInt64 :=
  fun op s ok t b => ok = decide (s = op.expected) ∧
    t = (if s = op.expected then op.desired else s) ∧ b = .idle

def memory (owns : UInt64 → UInt64 → Prop) : Handler MemCapE (UInt64 → UInt64)
  | .load cap addr => fun s v t b => owns cap addr ∧ v = s addr ∧ t = s ∧ b = .idle
  | .store cap addr v => fun s _ t b => owns cap addr ∧
      t = (fun i => if i = addr then v else s i) ∧ b = .idle

inductive OmniTree (E : EffectSig) (R : Type) where
  | ret (r : R)
  | tau (t : OmniTree E R)
  | vis (e : E.Cmd) (k : E.Reply e → OmniTree E R)

def OmniTree.bind (t : OmniTree E R) (k : R → OmniTree E U) : OmniTree E U :=
  match t with
  | .ret x => k x
  | .tau u => .tau (u.bind k)
  | .vis e f => .vis e fun a => (f a).bind k

def trigger (e : E.Cmd) : OmniTree E (E.Reply e) := .vis e .ret

abbrev Post (R S : Type) := R → S → Bill → Prop
def after (g : Bill) (Q : Post R S) : Post R S := fun r s b => Q r s (g.seq b)

/-- Total demonic WP. Both premises of the visible rule matter, even for
empty reply types and finite allocators. -/
inductive OmniWP (h : Handler E S) : OmniTree E R → S → Post R S → Prop where
  | ret {x s Q} (ok : Q x s Grade.idle) : OmniWP h (.ret x) s Q
  | tau {t s Q} (next : OmniWP h t s Q) : OmniWP h (.tau t) s Q
  | vis {e k s Q} (enabled : ∃ a t b, h e s a t b)
      (all : ∀ a t b, h e s a t b → OmniWP h (k a) t (after b Q)) :
      OmniWP h (.vis e k) s Q

variable {h : Handler E S} {j : Handler F T} {t : OmniTree E R} {s : S} {Q : Post R S}

theorem wp_vis {e : E.Cmd} {k : E.Reply e → OmniTree E R} :
    OmniWP h (.vis e k) s Q ↔ wp_handler h e s (fun a u b => OmniWP h (k a) u (after b Q)) :=
  ⟨fun | .vis en all => ⟨en, all⟩, fun p => .vis p.1 p.2⟩

theorem OmniWP.mono (p : OmniWP h t s Q) {P : Post R S} (imp : ∀ x u b, Q x u b → P x u b) :
    OmniWP h t s P := by
  induction p generalizing P with
  | ret ok => exact .ret (imp _ _ _ ok)
  | tau _ ih => exact .tau (ih imp)
  | vis en _ ih => exact .vis en fun a u b r => ih a u b r fun x v _ => imp x v _

theorem wp_bind (k : R → OmniTree E U) (P : Post U S) :
    OmniWP h (t.bind k) s P ↔ OmniWP h t s (fun x u b => OmniWP h (k x) u (after b P)) := by
  induction t generalizing s P with
  | ret x =>
    have eq : after Grade.idle P = P := by funext r u b; simp [after]
    rw [OmniTree.bind]
    constructor
    · intro p; exact .ret (by rw [eq]; exact p)
    · intro p; cases p with | ret p => rwa [eq] at p
  | tau t ih =>
    rw [OmniTree.bind]
    constructor
    · intro p; cases p with | tau p => exact .tau ((ih _).mp p)
    · intro p; cases p with | tau p => exact .tau ((ih _).mpr p)
  | vis e f ih =>
    rw [OmniTree.bind, wp_vis, wp_vis]
    have eq (g b : Bill) : after b (after g P) = after (g.seq b) P := by
      funext x u d; simp [after, Grade.assoc]
    simp only [wp_handler, ih, eq]
    exact Iff.rfl

/-- A single execution records the same grade used by the logical handler. -/
inductive Exec (h : Handler E S) : OmniTree E R → S → R → S → Bill → Prop where
  | ret (x s) : Exec h (.ret x) s x s .idle
  | tau {t s x u b} (next : Exec h t s x u b) : Exec h (.tau t) s x u b
  | vis {e k s a v g x u b} (step : h e s a v g) (next : Exec h (k a) v x u b) :
      Exec h (.vis e k) s x u (g.seq b)

theorem OmniWP.sound (p : OmniWP h t s Q) {x u b} (run : Exec h t s x u b) : Q x u b := by
  induction run generalizing Q with
  | ret => cases p; assumption
  | tau _ ih => cases p; exact ih ‹_›
  | vis step _ ih => cases p with | vis _ all => exact ih (all _ _ _ step)

theorem OmniWP.inhabited (p : OmniWP h t s Q) : ∃ x u b, Exec h t s x u b ∧ Q x u b := by
  induction p with
  | ret ok => exact ⟨_, _, _, .ret .., ok⟩
  | tau _ ih => obtain ⟨_, _, _, r, q⟩ := ih; exact ⟨_, _, _, .tau r, q⟩
  | vis en _ ih =>
    obtain ⟨a, u, b, step⟩ := en
    obtain ⟨_, _, _, r, q⟩ := ih a u b step
    exact ⟨_, _, _, .vis step r, q⟩

abbrev Lowering (E F : EffectSig) := (e : E.Cmd) → OmniTree F (E.Reply e)

def lower (c : Lowering E F) : OmniTree E R → OmniTree F R
  | .ret x => .ret x
  | .tau u => .tau (lower c u)
  | .vis e k => (c e).bind fun a => lower c (k a)

/-- Each compiled operation may take many steps and resolve some choices.
It must still terminate under every target choice when the source is enabled. -/
def Implements (c : Lowering E F) (h : Handler E S) (j : Handler F T) (rel : S → T → Prop) :=
  ∀ e s z, rel s z → (∃ a u g, h e s a u g) →
    OmniWP j (c e) z fun a w d => ∃ u g, h e s a u g ∧ rel u w ∧ g.covers d

theorem omni_forward_sim {c : Lowering E F} {rel : S → T → Prop} (impl : Implements c h j rel)
    (p : OmniWP h t s Q) {z} (rz : rel s z) {P : Post R T}
    (post : ∀ x u w g d, rel u w → Grade.covers g d → Q x u g → P x w d) :
    OmniWP j (lower c t) z P := by
  induction p generalizing z P with
  | ret ok => exact .ret (post _ _ _ _ _ rz ⟨rfl, Nat.le_refl _⟩ ok)
  | tau _ ih => exact .tau (ih rz post)
  | vis en _ ih =>
    rw [lower, wp_bind]
    apply (impl _ _ _ rz en).mono
    rintro a w d ⟨u, g, step, r, cov⟩
    exact ih a u g step r fun x _ _ _ _ r' k => post x _ _ _ _ r' (cov.seq k)

/-! ## Prefixes and Towers. Preserve the boundaries between silent steps,
even when two paths yield the same total effect. -/

abbrev LTS (X V : Type) := X → Grade V → X → Prop

inductive Path (step : LTS X V) : X → List (Grade V) → X → Prop where
  | nil (x) : Path step x [] x
  | cons {x b y bs z} : step x b y → Path step y bs z → Path step x (b :: bs) z

variable {a : LTS X V} {d : LTS Y V}

theorem Path.append {x y z bs cs} (p : Path a x bs y) (q : Path a y cs z) :
    Path a x (bs ++ cs) z := by
  induction p with
  | nil => exact q
  | cons r _ ih => exact .cons r (ih q)

def total : List (Grade V) → Grade V
  | [] => .idle
  | g :: gs => g.seq (total gs)

theorem total_append (gs ds : List (Grade V)) :
    total (gs ++ ds) = (total gs).seq (total ds) := by
  induction gs <;> simp_all [total, Grade.assoc]

def toComp (a : LTS X V) : Comp where
  State := X
  Run x y := {bs // Path a x bs y}
  stay x := ⟨[], .nil x⟩
  seq f g := ⟨f.val ++ g.val, f.property.append g.property⟩
  stay_seq _ := rfl
  seq_stay _ := Subtype.ext (List.append_nil _)
  assoc _ _ _ := Subtype.ext (List.append_assoc ..)

def toEffect (a : LTS X V) : Effect (toComp a) (Grade V) :=
  ⟨.idle, Grade.seq, Grade.idle_seq, Grade.seq_idle, fun f => total f.val,
    fun f g => total_append f.val g.val⟩

/-- Relabelling states of a transition system functorially relabels paths. -/
def toLeg (f : X → Y) (map : ∀ x b y, a x b y → d (f x) b (f y)) :
    Leg (toComp a) (toComp d) where
  at_ := f
  run p := ⟨p.val, by
    have lift : ∀ {x y bs}, Path a x bs y → Path d (f x) bs (f y) := by
      intro x y bs h
      induction h with
      | nil => exact .nil _
      | cons r _ ih => exact .cons (map _ _ _ r) ih
    exact lift p.property⟩
  run_stay _ := rfl
  run_seq _ _ := rfl

theorem toLeg_id (a : LTS X V) :
    toLeg (a := a) (d := a) id (fun _ _ _ p => p) = (Sinter.Towers.identity (toComp a)).up := rfl

def thenLeg {A B C : Comp} (l : Leg A B) (m : Leg B C) : Leg A C where
  at_ := m.at_ ∘ l.at_
  run p := m.run (l.run p)
  run_stay x := by rw [l.run_stay, m.run_stay]; rfl
  run_seq p q := by rw [l.run_seq, m.run_seq]

theorem toLeg_comp {Z : Type} {e : LTS Z V} (f : X → Y) (g : Y → Z)
    (hf : ∀ x b y, a x b y → d (f x) b (f y)) (hg : ∀ x b y, d x b y → e (g x) b (g y)) :
    toLeg (a := a) (d := e) (g ∘ f) (fun x b y h => hg _ _ _ (hf x b y h)) =
      thenLeg (toLeg f hf) (toLeg g hg) := rfl

theorem toLeg_effect (f : X → Y) (hf : ∀ x b y, a x b y → d (f x) b (f y))
    {x y} (p : (toComp a).Run x y) :
    (toEffect d).of ((toLeg f hf).run p) = (toEffect a).of p := rfl

def micro (h : Handler E S) : LTS (OmniTree E R × S) Event
  | (.ret _, _), _, _ => False
  | (.tau t, s), g, y => g = .idle ∧ y = (t, s)
  | (.vis e k, s), g, y => ∃ a, h e s a y.2 g ∧ y.1 = k a

theorem Exec.path {r u g} (p : Exec h t s r u g) :
    ∃ bs, Path (micro h) (t, s) bs (.ret r, u) ∧ total bs = g := by
  induction p with
  | ret => exact ⟨[], .nil _, rfl⟩
  | tau _ ih =>
    obtain ⟨bs, run, rfl⟩ := ih
    exact ⟨.idle :: bs, .cons ⟨rfl, rfl⟩ run, Grade.idle_seq _⟩
  | vis step _ ih =>
    obtain ⟨bs, run, rfl⟩ := ih
    exact ⟨_ :: bs, .cons ⟨_, step, rfl⟩ run, rfl⟩

theorem path_exec {r u bs} (p : Path (micro h) (t, s) bs (.ret r, u)) :
    Exec h t s r u (total bs) := by
  induction t generalizing s bs with
  | ret =>
    cases p with
    | nil => exact .ret ..
    | cons step _ => exact False.elim step
  | tau t ih =>
    cases p with
    | cons step rest =>
      obtain ⟨rfl, rfl⟩ := step
      rw [total, Grade.idle_seq]; exact .tau (ih rest)
  | vis e k ih =>
    cases p with
    | cons step rest =>
      rename_i g y gs
      rcases y with ⟨t, v⟩
      obtain ⟨a, ha, eq⟩ := step
      change t = k a at eq
      subst t
      exact .vis ha (ih a rest)

/-- A tick ends when a turn returns its next control state. Nothing forces
the coalgebra to stop, and the environment may choose a different reply on each tick. -/
def reactor (h : Handler E S) (body : X → OmniTree E X) : LTS (X × S) Event :=
  fun x g y => Exec h (body x.1) x.2 y.1 y.2 g

def PrefixSim (a : LTS X V) (d : LTS Y V) (rel : X → Y → Prop) :=
  ∀ x y, rel x y → ∀ b y', d y b y' → ∃ g x', a x g x' ∧ rel x' y' ∧ g.covers b

/-- Safety for *every* target prefix at the same turn index, including a
bound on accumulated cost. Progress is a separate property. -/
theorem omni_prefix_trace_sim {rel : X → Y → Prop} (sim : PrefixSim a d rel)
    {x y z bs} (r : rel x y) (p : Path d y bs z) :
    ∃ gs w, Path a x gs w ∧ rel w z ∧ gs.length = bs.length ∧ (total gs).covers (total bs) := by
  induction p generalizing x with
  | nil => exact ⟨[], x, .nil _, r, rfl, rfl, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨g, u, one, matchState, cov⟩ := sim _ _ r _ _ step
    obtain ⟨gs, w, path, fin, len, rest⟩ := ih matchState
    exact ⟨g :: gs, w, .cons one path, fin, congrArg Nat.succ len, cov.seq rest⟩

/-- A total turn has a strongest attainable postcondition. -/
theorem OmniWP.strongest (p : OmniWP h t s Q) : OmniWP h t s (Exec h t s) := by
  induction p with
  | ret => exact .ret (.ret ..)
  | tau _ ih => exact .tau (ih.mono fun _ _ _ r => .tau r)
  | vis en _ ih =>
    exact .vis en fun a u b r => (ih a u b r).mono fun _ _ _ run => Exec.vis r run

/-- The safety conjunct excludes trees stuck before their return.
The postcondition is tested on precisely the terminating Towers runs. -/
theorem wp_iff_paths :
    OmniWP h t s Q ↔ OmniWP h t s (fun _ _ _ => True) ∧
      ∀ r u (p : (toComp (micro (R := R) h)).Run (t, s) (.ret r, u)),
        Q r u ((toEffect (micro h)).of p) := by
  constructor
  · intro wp
    exact ⟨wp.mono fun _ _ _ _ => trivial, fun _ _ p => wp.sound (path_exec p.property)⟩
  · rintro ⟨safe, check⟩
    apply safe.strongest.mono
    intro r u g run
    obtain ⟨bs, path, rfl⟩ := run.path
    exact check r u ⟨bs, path⟩

theorem reactor_sim {c : Lowering E F} {rel : S → T → Prop} (impl : Implements c h j rel)
    (body : X → OmniTree E X) (safe : ∀ x s, OmniWP h (body x) s (fun _ _ _ => True)) :
    PrefixSim (reactor h body) (reactor j (lower c ∘ body))
      (fun x y => x.1 = y.1 ∧ rel x.2 y.2) := by
  rintro ⟨x, s⟩ ⟨_, z⟩ ⟨rfl, rz⟩ b ⟨x', w⟩ run
  have p : OmniWP j (lower c (body x)) z (fun r v d =>
      ∃ u g, Exec h (body x) s r u g ∧ rel u v ∧ g.covers d) :=
    omni_forward_sim impl (safe x s).strongest rz fun _ _ _ _ _ k l q => ⟨_, _, q, k, l⟩
  obtain ⟨u, g, q, k, l⟩ := p.sound (x := x') (u := w) (b := b) run
  exact ⟨g, (x', u), q, ⟨rfl, k⟩, l⟩

/-! ## Open modules

The external caller chooses which side to enter. Each output can either
escape or be handed privately to the peer. The latter continues in the
updated world. A peer may also be entered directly on the next turn. -/

def Refines (h : Handler E S) (rel : R → U → Prop) (p : OmniTree E R) (q : OmniTree E U) :=
  ∀ s (P : Post R S) (Q : Post U S),
    (∀ x y u g b, rel x y → Grade.covers g b → P x u g → Q y u b) →
    OmniWP h p s P → OmniWP h q s Q

/-- Push source outcomes across a representation relation. The result,
    final state and cost bound must come from one common execution. -/
def Post.forward (rel : R → U → Prop) (P : Post R S) : Post U S :=
  fun y t d => ∃ x b, P x t b ∧ rel x y ∧ b.covers d

/-- Pull a client's requirement back over every permitted representation. -/
def Post.backward (rel : R → U → Prop) (Q : Post U S) : Post R S :=
  fun x t b => ∀ y d, rel x y → b.covers d → Q y t d

theorem Post.adjunction (rel : R → U → Prop) (P : Post R S) (Q : Post U S) :
    (∀ y t d, Post.forward rel P y t d → Q y t d) ↔
    (∀ x t b, P x t b → Post.backward rel Q x t b) := by
  constructor
  · exact fun f x t b p y d r cov => f y t d ⟨x,b,p,r,cov⟩
  · rintro f y t d ⟨x,b,p,r,cov⟩
    exact f x t b p y d r cov

/-- Two passes may change representation twice. The intermediate value
    can be hidden once both passes agree on it. -/
def Post.compose (a : R → U → Prop) (b : U → X → Prop) (x : R) (z : X) :=
  ∃ y, a x y ∧ b y z

theorem Post.forward_compose (a : R → U → Prop) (b : U → X → Prop) (P : Post R S) :
    Post.forward (Post.compose a b) P = Post.forward b (Post.forward a P) := by
  funext z s d
  apply propext
  constructor
  · rintro ⟨x,g,p,⟨y,xy,yz⟩,cov⟩
    exact ⟨y,g,⟨x,g,p,xy,rfl,Nat.le_refl _⟩,yz,cov⟩
  · rintro ⟨y,e,⟨x,g,p,xy,h₁,k₁⟩,yz,h₂,k₂⟩
    exact ⟨x,g,p,⟨y,xy,yz⟩,h₁.trans h₂,Nat.le_trans k₂ k₁⟩

theorem Post.backward_compose (a : R → U → Prop) (b : U → X → Prop) (Q : Post X S) :
    Post.backward (Post.compose a b) Q = Post.backward a (Post.backward b Q) := by
  funext x s g
  apply propext
  constructor
  · rintro f y e xy ⟨h₁,k₁⟩ z d yz ⟨h₂,k₂⟩
    exact f z d ⟨y,xy,yz⟩ ⟨h₁.trans h₂,Nat.le_trans k₂ k₁⟩
  · rintro f z d ⟨y,xy,yz⟩ cov
    exact f y g xy ⟨rfl,Nat.le_refl _⟩ z d yz cov

/-- One target postcondition suffices to discharge every related client
    observation. Source safety is essential for total weakest preconditions. -/
theorem refines_iff_post {rel : R → U → Prop} {p : OmniTree E R} {q : OmniTree E U} :
    Refines h rel p q ↔ ∀ s, OmniWP h p s (fun _ _ _ => True) →
      OmniWP h q s (Post.forward rel (Exec h p s)) := by
  constructor
  · intro impl s safe
    exact impl s _ _ (fun x y t b d r cov run => ⟨x,b,run,r,cov⟩) safe.strongest
  · intro post s P Q imp wp
    apply (post s (wp.mono (fun _ _ _ _ => trivial))).mono
    refine (Post.adjunction rel (Exec h p s) Q).mpr ?_
    intro x t b run y d r cov
    exact imp x y t b d r cov (wp.sound run)

theorem refines_iff_backward {rel : R → U → Prop} {p : OmniTree E R} {q : OmniTree E U} :
    Refines h rel p q ↔ ∀ s Q, OmniWP h p s (Post.backward rel Q) → OmniWP h q s Q := by
  constructor
  · intro impl s Q wp
    exact impl s _ Q (fun _ y _ _ d r cov k => k y d r cov) wp
  · intro pull s P Q imp wp
    exact pull s Q (wp.mono fun x t b hx y d r cov => imp x y t b d r cov hx)

theorem Refines.compose {a : R → U → Prop} {b : U → X → Prop}
    {p : OmniTree E R} {q : OmniTree E U} {u : OmniTree E X}
    (l : Refines h a p q) (r : Refines h b q u) : Refines h (Post.compose a b) p u := by
  refine refines_iff_backward.mpr ?_
  intro s Q wp
  rw [Post.backward_compose] at wp
  exact refines_iff_backward.mp r s Q (refines_iff_backward.mp l s _ wp)

theorem Refines.refl (h : Handler E S) (p : OmniTree E R) : Refines h Eq p p :=
  fun _ _ _ imp wp => wp.mono fun _ _ _ => imp _ _ _ _ _ rfl ⟨rfl, Nat.le_refl _⟩

theorem Refines.ret {rel : R → U → Prop} {x y} (r : rel x y) :
    Refines h rel (.ret x) (.ret y) := by
  intro s P Q imp wp
  cases wp with | ret ok => exact .ret (imp _ _ _ _ _ r ⟨rfl, Nat.le_refl _⟩ ok)

theorem Refines.bind {rel : R → U → Prop} {out : X → Y → Prop}
    {p : OmniTree E R} {q : OmniTree E U} {k : R → OmniTree E X} {l : U → OmniTree E Y}
    (pq : Refines h rel p q) (kl : ∀ x y, rel x y → Refines h out (k x) (l y)) :
    Refines h out (p.bind k) (q.bind l) := by
  intro s P Q imp wp
  rw [wp_bind] at wp ⊢
  exact pq s _ _ (fun x y u g b r cov =>
    kl x y r u _ _ (fun _ _ _ _ _ r' cov' => imp _ _ _ _ _ r' (cov.seq cov'))) wp

structure AgentMod (InEv OutEv : Type) (E : EffectSig := Menu) where
  State : Type
  start : State
  turn : State → InEv → OmniTree E (OutEv × State)

variable {I J O P : Type}

def OpenRefines (h : Handler E S) (M N : AgentMod I O E) :=
  ∃ rel : M.State → N.State → Prop, rel M.start N.start ∧
    ∀ x y, rel x y → ∀ i, Refines h (fun a b => a.1 = b.1 ∧ rel a.2 b.2) (M.turn x i) (N.turn y i)

theorem OpenRefines.refl (h : Handler E S) (M : AgentMod I O E) : OpenRefines h M M := by
  refine ⟨Eq, rfl, ?_⟩
  rintro x _ rfl i _ _ _ imp wp
  exact wp.mono fun _ _ _ => imp _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, Nat.le_refl _⟩

def wrapMod (enter : J → I) (leave : O → P) (M : AgentMod I O E) : AgentMod J P E :=
  ⟨M.State, M.start, fun s i => (M.turn s (enter i)).bind fun r => .ret (leave r.1, r.2)⟩

theorem wrapMod_refines (enter : J → I) (leave : O → P) {M N : AgentMod I O E}
    (r : OpenRefines h M N) : OpenRefines h (wrapMod enter leave M) (wrapMod enter leave N) := by
  obtain ⟨rel, init, sim⟩ := r
  exact ⟨rel, init, fun x y xy i => (sim x y xy (enter i)).bind fun _ _ e =>
    .ret ⟨congrArg leave e.1, e.2⟩⟩

/-- The environment can invoke either module. A left output tagged
`inr` is consumed internally by the right module before control returns. -/
def linkMod (M : AgentMod I (Sum O J) E) (K : AgentMod J O E) : AgentMod (Sum I J) O E where
  State := M.State × K.State
  start := (M.start, K.start)
  turn s input :=
    let right := fun x j => (K.turn s.2 j).bind fun r => .ret (r.1, x, r.2)
    match input with
    | .inl i => (M.turn s.1 i).bind fun r => match r.1 with
      | .inl o => .ret (o, r.2, s.2)
      | .inr j => right r.2 j
    | .inr j => right s.1 j

theorem linkMod_refines {M N : AgentMod I (Sum O J) E} {K L : AgentMod J O E}
    (left : OpenRefines h M N) (right : OpenRefines h K L) :
    OpenRefines h (linkMod M K) (linkMod N L) := by
  obtain ⟨r, r₀, f⟩ := left
  obtain ⟨q, q₀, g⟩ := right
  refine ⟨fun x y => r x.1 y.1 ∧ q x.2 y.2, ⟨r₀, q₀⟩, ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩ ⟨xy, ab⟩ (i|j)
  · apply (f x y xy i).bind
    rintro ⟨o, u⟩ ⟨p, v⟩ ⟨eq, uv⟩
    change o = p at eq
    subst p
    cases o with
    | inl _ => exact .ret ⟨rfl, uv, ab⟩
    | inr j => exact (g a b ab j).bind fun _ _ e => .ret ⟨e.1, uv, e.2⟩
  · exact (g a b ab j).bind fun _ _ e => .ret ⟨e.1, xy, e.2⟩

def compileMod (c : Lowering E F) (M : AgentMod I O E) : AgentMod I O F :=
  ⟨M.State, M.start, fun x i => lower c (M.turn x i)⟩

def injectLeft (E F : EffectSig) : Lowering E (E.sum F) :=
  fun e => .vis (.inl e) .ret

theorem wp_injectLeft (k : Handler F S) :
    OmniWP (Handler.sum h k) (lower (injectLeft E F) t) s Q ↔ OmniWP h t s Q := by
  induction t generalizing s Q with
  | ret => exact ⟨fun | .ret p => .ret p, fun | .ret p => .ret p⟩
  | tau t ih =>
    constructor
    · intro p; cases p with | tau p => exact .tau (ih.mp p)
    · intro p; cases p with | tau p => exact .tau (ih.mpr p)
  | vis e f ih =>
    change OmniWP (Handler.sum h k) (.vis (Sum.inl e) (fun a => lower (injectLeft E F) (f a))) _ _ ↔ _
    constructor
    · intro p
      cases p with | vis en all => exact .vis en fun a t b r => (ih a).mp (all a t b r)
    · intro p
      cases p with | vis en all => exact .vis en fun a t b r => (ih a).mpr (all a t b r)

/-- Source turns can mention only E. Both linked machines allow the
foreign module to use F and to change the shared state between calls. -/
theorem link_compiled {c : Lowering E (E.sum F)} {k : Handler F S}
    (impl : Implements c h (Handler.sum h k) Eq)
    (M : AgentMod I (Sum O J) E) (splice : AgentMod J O (E.sum F)) :
    OpenRefines (Handler.sum h k) (linkMod (compileMod (injectLeft E F) M) splice)
      (linkMod (compileMod c M) splice) := by
  apply linkMod_refines _ (.refl _ splice)
  refine ⟨Eq, rfl, ?_⟩
  rintro x _ rfl i s P Q imp wp
  apply omni_forward_sim impl ((wp_injectLeft k).mp wp) rfl
  rintro r u _ g b rfl cov
  exact imp r r u g b ⟨rfl, rfl⟩ cov

def AgentMod.steps (M : AgentMod I O E) (h : Handler E S) :
    LTS (M.State × S) (I × List Event × O) :=
  fun x b y => ∃ i o g, Exec h (M.turn x.1 i) x.2 (o, y.1) y.2 g ∧
    b = ⟨[(i, g.trace, o)], g.cost⟩

def AgentMod.comp (M : AgentMod I O E) (h : Handler E S) := toComp (M.steps h)
def AgentMod.effect (M : AgentMod I O E) (h : Handler E S) := toEffect (M.steps h)

theorem OpenRefines.prefixSim {M N : AgentMod I O E} (ref : OpenRefines h M N)
    (safe : ∀ x i s, OmniWP h (M.turn x i) s (fun _ _ _ => True)) :
    ∃ rel, rel (M.start, s) (N.start, s) ∧ PrefixSim (M.steps h) (N.steps h) rel := by
  obtain ⟨r, init, sim⟩ := ref
  refine ⟨fun x y => r x.1 y.1 ∧ x.2 = y.2, ⟨init, rfl⟩, ?_⟩
  rintro ⟨x, u⟩ ⟨y, v⟩ ⟨xy, eq⟩ _ ⟨y', v'⟩ ⟨i, o, g, step, rfl⟩
  change u = v at eq
  subst v
  have wp := sim x y xy i u _ (fun p w b =>
      ∃ x' d, Exec h (M.turn x i) u (p.1, x') w d ∧ r x' p.2 ∧ d.covers b)
    (fun _ _ _ _ _ e k q => ⟨_, _, by rw [← e.1]; exact q, e.2, k⟩)
    (safe x i u).strongest
  obtain ⟨x', d, exec, matchState, tr, cost⟩ :=
    wp.sound (x := (o, y')) (u := v') (b := g) step
  exact ⟨_, (x', v'), ⟨i, o, d, exec, rfl⟩, ⟨matchState, rfl⟩, by simp only [tr], cost⟩

/-! ## Both directions of interpretation between fixed public endpoints -/
variable {A B C : Comp}

def exchange (I : Skew A C) : Skew C A :=
  ⟨I.B, I.down, I.up, I.RealizePt, I.ObservePt, I.realizeAt, I.observeAt⟩

theorem exchange_exchange (I : Skew A C) : exchange (exchange I) = I := rfl

def WeakInterpretability (I : Skew A C) :=
  ∀ r o (g : C.Run (I.down.at_ (I.realizeAt r)) (I.down.at_ (I.observeAt o))),
    ∃ p : I.B.Run (I.realizeAt r) (I.observeAt o), I.down.run p = g

def MutualImplementation (I : Skew A C) :=
  WeakInterpretability I ∧ WeakInterpretability (exchange I)

def Behaviors (a : Effect A V) (x y : A.State) (v : V) :=
  ∃ f : A.Run x y, a.of f = v

def SameBehaviors (I : Skew A C) (a : Effect A V) (c : Effect C V) :=
  ∀ r o v, Behaviors a (I.up.at_ (I.realizeAt r)) (I.up.at_ (I.observeAt o)) v ↔
    Behaviors c (I.down.at_ (I.realizeAt r)) (I.down.at_ (I.observeAt o)) v

def SameEffects (I : Skew A C) (a : Effect A V) (c : Effect C V) :=
  ∀ r o (p : I.B.Run (I.realizeAt r) (I.observeAt o)), a.of (I.up.run p) = c.of (I.down.run p)

def TraceComplete (I : Skew A C) (a : Effect A V) (c : Effect C V) :=
  ∀ r o (f : A.Run (I.up.at_ (I.realizeAt r)) (I.up.at_ (I.observeAt o)))
    (g : C.Run (I.down.at_ (I.realizeAt r)) (I.down.at_ (I.observeAt o))),
    a.of f = c.of g → ∃ p : I.B.Run (I.realizeAt r) (I.observeAt o),
      I.up.run p = f ∧ I.down.run p = g

theorem mutual_sameBehaviors {I : Skew A C} {a : Effect A V} {c : Effect C V}
    (agree : SameEffects I a c) (m : MutualImplementation I) : SameBehaviors I a c := by
  intro r o v
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨p, hp⟩ := m.2 r o f
    exact ⟨I.down.run p, (agree r o p).symm.trans (congrArg a.of hp)⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨p, hp⟩ := m.1 r o g
    exact ⟨I.up.run p, (agree r o p).trans (congrArg c.of hp)⟩

theorem mutual_iff_sameBehaviors {I : Skew A C} {a : Effect A V} {c : Effect C V}
    (complete : TraceComplete I a c) (agree : SameEffects I a c) :
    MutualImplementation I ↔ SameBehaviors I a c := by
  refine ⟨mutual_sameBehaviors agree, fun same => ⟨?_, ?_⟩⟩
  · intro r o g
    obtain ⟨f, e⟩ := (same r o _).mpr ⟨g, rfl⟩
    obtain ⟨p, _, h⟩ := complete r o f g e
    exact ⟨p, h⟩
  · intro r o f
    obtain ⟨g, e⟩ := (same r o _).mp ⟨f, rfl⟩
    obtain ⟨p, h, _⟩ := complete r o f g e.symm
    exact ⟨p, h⟩

/-- All equal-trace pairs, with independent maps for starts and finishes.
The projections retain the entire list of grades on each side. -/
def paired (a : LTS X V) (d : LTS Y V) : Comp where
  State := X × Y
  Run x y := {p : (toComp a).Run x.1 y.1 × (toComp d).Run x.2 y.2 //
    (total p.1.val).trace = (total p.2.val).trace}
  stay x := ⟨((toComp a).stay x.1, (toComp d).stay x.2), rfl⟩
  seq f g := ⟨((toComp a).seq f.val.1 g.val.1, (toComp d).seq f.val.2 g.val.2), by
    change (total (f.val.1.val ++ g.val.1.val)).trace = (total (f.val.2.val ++ g.val.2.val)).trace
    rw [total_append, total_append]
    simp only [Grade.seq, f.property, g.property]⟩
  stay_seq _ := rfl
  seq_stay _ := Subtype.ext (Prod.ext ((toComp a).seq_stay _) ((toComp d).seq_stay _))
  assoc _ _ _ := Subtype.ext (Prod.ext ((toComp a).assoc ..) ((toComp d).assoc ..))

def traceEffect (a : LTS X V) : Effect (toComp a) (List V) where
  none := []
  add := (· ++ ·)
  none_add _ := rfl
  add_none := List.append_nil
  of f := (total f.val).trace
  of_seq f g := congrArg Grade.trace (total_append f.val g.val)

def traceBridge (a : LTS X V) (d : LTS Y V) (start : R → X × Y) (finish : U → X × Y) :
    Skew (toComp a) (toComp d) where
  B := paired a d
  up := ⟨Prod.fst, fun p => p.val.1, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨Prod.snd, fun p => p.val.2, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := R
  ObservePt := U
  realizeAt := start
  observeAt := finish

def SameTraces (a : LTS X V) (d : LTS Y V) (start : R → X × Y) (finish : U → X × Y) :=
  SameBehaviors (traceBridge a d start finish) (traceEffect a) (traceEffect d)

theorem mutual_iff_sameTraces (a : LTS X V) (d : LTS Y V) (start : R → X × Y)
    (finish : U → X × Y) :
    MutualImplementation (traceBridge a d start finish) ↔
    SameTraces a d start finish :=
  mutual_iff_sameBehaviors (I := traceBridge a d start finish) (a := traceEffect a) (c := traceEffect d) (fun _ _ f g e => ⟨⟨(f, g), e⟩, rfl, rfl⟩) (fun _ _ p => p.property)

/-! ## Lifting through a leg -/

def castEnd {x y z : A.State} (p : y = z) (f : A.Run x y) : A.Run x z :=
  p ▸ f

def Total (L : Leg B A) := ∀ a, ∃ x, L.at_ x = a
def LocallyTotal (L : Leg B A) :=
  ∀ x y (f : A.Run (L.at_ x) (L.at_ y)), ∃ p : B.Run x y, L.run p = f

def StrongRealizability (L : Leg B A) :=
  ∀ x a (f : A.Run (L.at_ x) a), ∃ (y : B.State) (p : B.Run x y) (e : L.at_ y = a), castEnd e (L.run p) = f

def Convertibility (L : Leg B A) :=
  ∀ x y (e : L.at_ x = L.at_ y), ∃ p : B.Run x y, L.run p = castEnd e (A.stay _)

theorem whisker {x y z : A.State} (f : A.Run x y) (p : y = z) :
    A.seq f (castEnd p (A.stay y)) = castEnd p f := by
  cases p; exact A.seq_stay _

/-- Totality is used only to pick a representative for a requested endpoint. -/
theorem decomposition (L : Leg B A) (surj : Total L) :
    LocallyTotal L ↔ StrongRealizability L ∧ Convertibility L := by
  constructor
  · intro lift
    refine ⟨?_, fun x y e => lift x y _⟩
    intro x a f
    obtain ⟨y, rfl⟩ := surj a
    obtain ⟨p, eq⟩ := lift x y f
    exact ⟨y, p, rfl, eq⟩
  · rintro ⟨lift, convert⟩ x y f
    obtain ⟨z, p, e, eq⟩ := lift x _ f
    obtain ⟨q, hq⟩ := convert z y e
    exact ⟨B.seq p q, by rw [L.run_seq, hq, whisker, eq]⟩

namespace Layout
open Sinter.Towers Perceus Perceus.CallArity
variable {α : Type}

abbrev Slots (α : Type) := RepIso α × List PureVal
def decode (x : Slots α) := x.1.unpack x.2
def encode (x : α × RepIso α) : Slots α := (x.2, x.2.pack x.1)
def repack (x : Slots α) (r : RepIso α) := (decode x).map r.pack

theorem repack_valid (a : α) (r t : RepIso α) :
    repack (encode (a, r)) t = some (t.pack a) := by simp [repack, decode, encode, r.cancel]

def values (α : Type) := thin α Eq Eq.refl Eq.trans
def layouts (α : Type) := thin (α × RepIso α) (fun x y => x.1 = y.1)
  (fun _ => rfl) (fun p q => p.trans q)
def slots (α : Type) := thin (Slots α) (fun x y => decode x = decode y)
  (fun _ => rfl) (fun p q => p.trans q)

def bridge (α : Type) : Skew (values α) (slots α) where
  B := layouts α
  up := ⟨Prod.fst, fun p => p, fun _ => rfl, fun _ _ => rfl⟩
  down := {
    at_ := encode
    run := fun {x y} p => ⟨by
      change x.2.unpack (x.2.pack x.1) = y.2.unpack (y.2.pack y.1)
      rw [x.2.cancel, y.2.cancel]; exact congrArg some p.down⟩
    run_stay _ := rfl
    run_seq _ _ := rfl }
  RealizePt := α × RepIso α
  ObservePt := α × RepIso α
  realizeAt := id
  observeAt := id

theorem change_rep (r : RepIso α) :
    StrongRealizability (bridge α).up ∧ Convertibility (bridge α).up :=
  (decomposition _ (fun a => ⟨(a, r), rfl⟩)).mp fun _ _ f => ⟨f, rfl⟩

end Layout
end Sinter.Core.Omni
