-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.OmniTower
import Sinter.Core.Transport

/-! Relate a source handler to a different target handler. The caller
specifies which worlds and bills match. A reply may refer to either
post-state, so a pointer can be interpreted in its own heap. -/
set_option autoImplicit false
namespace Sinter.Core.Omni

structure Boundary (S T : Type) where
  world : S → T → Prop
  bill : Bill → Bill → Prop
  idle : bill .idle .idle
  seq : ∀ {a b c d}, bill a b → bill c d → bill (a.seq c) (b.seq d)

namespace Boundary
variable {S T R U X Y : Type} {E F : EffectSig}
  {h : Handler E S} {j : Handler F T} {p : OmniTree E R} {q : OmniTree F U}
  {a : S → T → R → U → Prop} {b : S → T → X → Y → Prop}
  {B : Boundary S T} {s : S} {t : T}

abbrev Outcome (R S : Type) := R × S × Bill

def relates (B : Boundary S T) (a : S → T → R → U → Prop)
    (x : Outcome R S) (y : Outcome U T) :=
  B.world x.2.1 y.2.1 ∧ B.bill x.2.2 y.2.2 ∧ a x.2.1 y.2.1 x.1 y.1

def holds (P : Post R S) (x : Outcome R S) := P x.1 x.2.1 x.2.2

def forward (B : Boundary S T) (a : S → T → R → U → Prop) (P : Post R S) : Post U T :=
  fun y v d => Transport.forward (B.relates a) (holds P) (y,v,d)

def backward (B : Boundary S T) (a : S → T → R → U → Prop) (Q : Post U T) : Post R S :=
  fun x u g => Transport.backward (B.relates a) (holds Q) (x,u,g)

theorem adjunction (B : Boundary S T) (a : S → T → R → U → Prop) (P : Post R S) (Q : Post U T) :
    (∀ y v d, B.forward a P y v d → Q y v d) ↔
    (∀ x u g, P x u g → B.backward a Q x u g) := by
  have law := Transport.adjunction (B.relates a) (holds P) (holds Q)
  exact ⟨fun f x u g => law.mp (fun z => f z.1 z.2.1 z.2.2) (x,u,g),
    fun f y v d => law.mpr (fun z => f z.1 z.2.1 z.2.2) (y,v,d)⟩

/-- State-indexed total refinement. The calling context establishes
    the entry relation. The callee re-establishes it at return. -/
def At (B : Boundary S T) (h : Handler E S) (j : Handler F T) (a : S → T → R → U → Prop)
    (p : OmniTree E R) (q : OmniTree F U) (s : S) (t : T) :=
  ∀ Q, OmniWP h p s (B.backward a Q) → OmniWP j q t Q

theorem iff_post : B.At h j a p q s t ↔
    (OmniWP h p s (fun _ _ _ => True) → OmniWP j q t (B.forward a (Exec h p s))) := by
  constructor
  · intro run safe
    apply run
    exact safe.strongest.mono fun x u g ex y linked => ⟨(x,u,g),ex,linked⟩
  · intro spec Q wp
    apply (spec (wp.mono (fun _ _ _ _ => trivial))).mono
    exact (adjunction ..).mpr (fun _ _ _ ex => wp.sound ex)

theorem At.bind {k : R → OmniTree E X} {l : U → OmniTree F Y}
    (prefixOK : B.At h j a p q s t)
    (later : ∀ x y u v, B.world u v → a u v x y → B.At h j b (k x) (l y) u v) :
    B.At h j b (p.bind k) (q.bind l) s t := by
  intro Q wp
  rw [wp_bind] at wp ⊢
  apply prefixOK
  apply wp.mono
  rintro x u g hx ⟨y,v,d⟩ ⟨world,cost,ans⟩
  apply later x y u v world ans (after d Q)
  apply hx.mono
  rintro r u' g' hr ⟨w,v',d'⟩ ⟨world',cost',ans'⟩
  exact hr (w,v',d.seq d') ⟨world',B.seq cost cost',ans'⟩

/-- Compose two implementation changes. The intermediate result, world
    and bill must come from the same outcome. The caller can weaken the
    composite relation to an interface that hides that outcome. -/
theorem At.trans {V : Type} {G : EffectSig} {k : Handler G V} {r : OmniTree G X}
    {v : V} {C : Boundary T V} {D : Boundary S V}
    {c : T → V → U → X → Prop} {d : S → V → R → X → Prop}
    (left : B.At h j a p q s t) (right : C.At j k c q r t v)
    (join : ∀ x z, Transport.comp (B.relates a) (C.relates c) x z → D.relates d x z) :
    D.At h k d p r s v := by
  intro Q wp
  apply right
  apply left
  apply wp.mono
  intro x u g accepted
  exact (Transport.backward_comp (B.relates a) (C.relates c) (holds Q) (x,u,g)).mp
    (fun z path => accepted z (join (x,u,g) z path))

def exactTrace (world : S → T → Prop) : Boundary S T :=
  ⟨world,Grade.covers,⟨rfl,Nat.le_refl _⟩,fun a b => a.seq b⟩

theorem exact_iff {rel : R → U → Prop} {q : OmniTree E U} :
    Refines h rel p q ↔
      ∀ s, (exactTrace Eq).At h h (fun _ _ => rel) p q s s := by
  rw [refines_iff_backward]
  constructor
  · intro ref s Q wp
    apply ref s
    apply wp.mono
    intro x u g all y d xy cov
    exact all (y,u,d) ⟨rfl,cov,xy⟩
  · intro ref s Q wp
    apply ref s
    apply wp.mono
    rintro x u g all ⟨y,v,d⟩ ⟨rfl,cov,xy⟩
    exact all y d xy cov

/-- A client may hide private probes. It cannot suppress or change
    a syscall, its reply, the order of visible events or the cost bound. -/
def visible (see : Nat → Bool) : Event → Bool
  | .syscall .. => true
  | .observe i => see i

def project (see : Nat → Bool) (b : Bill) : Bill :=
  {b with trace := b.trace.filter (visible see)}

theorem project_seq (see : Nat → Bool) (b d : Bill) :
    project see (b.seq d) = (project see b).seq (project see d) := by
  simp [project, Grade.seq]

def observing (see : Nat → Bool) (world : S → T → Prop) : Boundary S T where
  world := world
  bill b d := (project see b).covers (project see d)
  idle := ⟨rfl,Nat.le_refl _⟩
  seq := by
    intro a b c d h k
    rw [project_seq,project_seq]
    exact h.seq k

end Boundary
end Sinter.Core.Omni
