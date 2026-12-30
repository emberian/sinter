/- SPDX-License-Identifier: AGPL-3.0-only -/
import Init

/-! Relations run from a specification to its representation. Composition never
    asks for an inverse, a canonical enumeration, or a runtime witness. -/
set_option autoImplicit false
namespace Sinter.Refine

universe u v w x y z
abbrev Rel (α : Type u) (β : Type v) := α → β → Prop
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x} {E : Type y} {F : Type z}

def Arrow (R : Rel A B) (S : Rel C D) : Rel (A → C) (B → D) :=
  fun f g => ∀ a b, R a b → S (f a) (g b)

infixr:25 " ⇒ᵣ " => Arrow

theorem Arrow.comp {R : Rel A B} {S : Rel C D} {T : Rel E F}
    {f : A → C} {g : B → D} {h : C → E} {k : D → F}
    (first : (R ⇒ᵣ S) f g) (second : (S ⇒ᵣ T) h k) :
    (R ⇒ᵣ T) (h ∘ f) (k ∘ g) :=
  fun a b ab => second _ _ (first a b ab)

theorem Arrow.of_eq {f g : A → B} (h : f = g) : (Eq ⇒ᵣ Eq) f g :=
  fun a b ab => h ▸ congrArg f ab

def ProdRel (R : Rel A B) (S : Rel C D) : Rel (A × C) (B × D) :=
  fun p q => R p.1 q.1 ∧ S p.2 q.2

def OptionRel (R : Rel A B) : Rel (Option A) (Option B)
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

def ExceptRel (R : Rel A B) (S : Rel C D) : Rel (Except A C) (Except B D)
  | .error a, .error b => R a b
  | .ok c, .ok d => S c d
  | _, _ => False

def ListArrayRel (R : Rel A B) : Rel (List A) (Array B) :=
  fun xs ys => ∀ i : Nat, OptionRel R xs[i]? ys[i]?

class Abstract (β : Type v) (α : outParam (Type u)) where
  view : β → α

scoped notation "⟦" b "⟧" => Abstract.view b

def Graph [Abstract B A] : Rel A B := fun a b => a = ⟦b⟧

end Sinter.Refine
