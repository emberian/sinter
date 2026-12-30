/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std

/-! Typed herd-style relation algebra. The carrier is the set of events of one
candidate execution. In particular the identity never includes phantom events. -/

set_option autoImplicit false
namespace Sinter.Memory

def ESet (E : Type) := E → Prop
def Rel (E : Type) := E → E → Prop

variable {E : Type}
instance : Union (ESet E) := ⟨fun a b i => a i ∨ b i⟩
instance : Inter (ESet E) := ⟨fun a b i => a i ∧ b i⟩
instance : SDiff (ESet E) := ⟨fun a b i => a i ∧ ¬b i⟩
instance : Union (Rel E) := ⟨fun r s i j => r i j ∨ s i j⟩
instance : Inter (Rel E) := ⟨fun r s i j => r i j ∧ s i j⟩
instance : SDiff (Rel E) := ⟨fun r s i j => r i j ∧ ¬s i j⟩

namespace Rel
def empty : Rel E := fun _ _ => False
def id : Rel E := fun i j => i = j
def comp (r s : Rel E) : Rel E := fun i j => ∃ k, r i k ∧ s k j
def inv (r : Rel E) : Rel E := fun i j => r j i
def plus (r : Rel E) : Rel E := fun i j => Relation.TransGen r i j
def opt (r : Rel E) : Rel E := id ∪ r
def star (r : Rel E) : Rel E := opt (plus r)
def restrict (s : ESet E) : Rel E := fun i j => i = j ∧ s i
def cross (s t : ESet E) : Rel E := fun i j => s i ∧ t j
def Sub (r s : Rel E) : Prop := ∀ ⦃i j⦄, r i j → s i j
end Rel

scoped infixr:75 " ⨾ " => Rel.comp
scoped postfix:max " ⁻¹ʳ" => Rel.inv
scoped postfix:max " ⁺ʳ" => Rel.plus
scoped postfix:max " ＊ʳ" => Rel.star
scoped notation "⟦" s "⟧" => Rel.restrict s
scoped infix:72 " ×ˢ " => Rel.cross

def Irreflexive (r : Rel E) : Prop := ∀ i, ¬r i i
def Acyclic (r : Rel E) : Prop := Irreflexive (r ⁺ʳ)

variable {r s t : Rel E} {i j k : E}
namespace Rel
@[simp] theorem unionAt : (r ∪ s) i j ↔ r i j ∨ s i j := Iff.rfl
@[simp] theorem interAt : (r ∩ s) i j ↔ r i j ∧ s i j := Iff.rfl
@[simp] theorem diffAt : (r \ s) i j ↔ r i j ∧ ¬s i j := Iff.rfl
@[simp] theorem invAt : (r ⁻¹ʳ) i j ↔ r j i := Iff.rfl
@[simp] theorem optAt : r.opt i j ↔ i = j ∨ r i j := Iff.rfl
@[simp] theorem crossAt {a b : ESet E} : (a ×ˢ b) i j ↔ a i ∧ b j := Iff.rfl
@[simp] theorem restrictAt {a : ESet E} : ⟦a⟧ i j ↔ i = j ∧ a i := Iff.rfl
theorem compAt : (r ⨾ s) i j ↔ ∃ m, r i m ∧ s m j := Iff.rfl
@[simp] theorem restrict_left {a : ESet E} : (⟦a⟧ ⨾ r) i j ↔ a i ∧ r i j := by
  constructor
  · rintro ⟨k, ⟨rfl,h⟩, e⟩
    exact ⟨h,e⟩
  · rintro ⟨h,e⟩
    exact ⟨i, ⟨rfl,h⟩, e⟩
@[simp] theorem restrict_right {a : ESet E} : (r ⨾ ⟦a⟧) i j ↔ r i j ∧ a j := by
  constructor
  · rintro ⟨k, e, rfl, h⟩
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨j,e,rfl,h⟩
theorem assoc : ((r ⨾ s) ⨾ t) = (r ⨾ s ⨾ t) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨b, ⟨a, h, g⟩, l⟩
    exact ⟨a, h, b, g, l⟩
  · rintro ⟨a, h, b, g, l⟩
    exact ⟨b, ⟨a, h, g⟩, l⟩
@[simp] theorem inv_inv : (r ⁻¹ʳ ⁻¹ʳ) = r := rfl
theorem inv_comp : ((r ⨾ s) ⁻¹ʳ) = (s ⁻¹ʳ ⨾ r ⁻¹ʳ) := by
  funext x y
  simp [compAt, and_comm]
theorem lift (f : Sub r (s ⁺ʳ)) : Sub (r ⁺ʳ) (s ⁺ʳ) := by
  intro x y path
  induction path with
  | single e => exact f e
  | tail _ e ih => exact ih.trans (f e)
theorem mono (f : Sub r s) : Sub (r ⁺ʳ) (s ⁺ʳ) := lift fun _ _ e => .single (f e)
theorem ranked {rank : E → Nat} (h : ∀ ⦃x y⦄, r x y → rank x < rank y)
    (path : (r ⁺ʳ) i j) : rank i < rank j := by
  induction path with
  | single e => exact h e
  | tail _ e ih => exact Nat.lt_trans ih (h e)
end Rel

theorem acyclic_of_rank (rank : E → Nat) (h : ∀ ⦃x y⦄, r x y → rank x < rank y) :
    Acyclic r := fun _ p => Nat.lt_irrefl _ (Rel.ranked h p)
theorem Acyclic.pull (hs : Acyclic s) (h : r.Sub (s ⁺ʳ)) : Acyclic r :=
  fun _ p => hs _ (Rel.lift h p)
theorem Acyclic.mono (hs : Acyclic s) (h : r.Sub s) : Acyclic r :=
  fun _ p => hs _ (Rel.mono h p)
theorem Acyclic.one (h : Acyclic r) (e : r i i) : False := h i (.single e)
theorem Acyclic.two (h : Acyclic r) (e : r i j) (f : r j i) : False := h i (.tail (.single e) f)
theorem Acyclic.square (h : Acyclic r) {l : E} (a : r i j) (b : r j k)
    (c : r k l) (d : r l i) : False := h i (.tail (.tail (.tail (.single a) b) c) d)

end Sinter.Memory
