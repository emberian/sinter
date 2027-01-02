-- SPDX-License-Identifier: AGPL-3.0-only
/-! Predicate transport shared by static data flow and effect semantics. -/
set_option autoImplicit false
namespace Sinter.Core.Transport
variable {X Y Z : Type}

def forward (r : X → Y → Prop) (p : X → Prop) (y : Y) := ∃ x, p x ∧ r x y
def backward (r : X → Y → Prop) (q : Y → Prop) (x : X) := ∀ y, r x y → q y

theorem adjunction (r : X → Y → Prop) (p : X → Prop) (q : Y → Prop) :
    (∀ y, forward r p y → q y) ↔ (∀ x, p x → backward r q x) := by
  constructor
  · exact fun f x hx y h => f y ⟨x,hx,h⟩
  · rintro f y ⟨x,hx,h⟩
    exact f x hx y h

def comp (r : X → Y → Prop) (s : Y → Z → Prop) (x : X) (z : Z) :=
  ∃ y, r x y ∧ s y z

theorem backward_comp (r : X → Y → Prop) (s : Y → Z → Prop) (q : Z → Prop) (x : X) :
    backward (comp r s) q x ↔ backward r (backward s q) x := by
  constructor
  · exact fun f y hr z hs => f z ⟨y,hr,hs⟩
  · rintro f z ⟨y,hr,hs⟩
    exact f y hr z hs

end Sinter.Core.Transport
