/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.LogicalRelation
import Sinter.Perceus.TaggedWord

/-! Ownership and observation at a unary tagged entry. All existing
owners stay with the caller, even if the untagged bits equal a pointer. -/
set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Perceus
variable {C : Language} {k : Nat} {W U : World} {x y : UInt64} {F : Frame}

theorem tagged_value {x : UInt64} {n W} (small : x.toNat < 2^63) :
    ValRel C n .tagged63 (.scalar x) (tagScalar x) W := by
  rw [ValRel]
  exact fun _ _ => ⟨⟨x,rfl,small,rfl⟩,fun _ _ => ⟨⟨x,rfl,small,rfl⟩,trivial⟩⟩

theorem tagged_ticket {W : World} (ok : HeapOK W) (x : UInt64) :
    ticket .tagged63 (tagScalar x) W = empty := by
  have outside : ¬ W.Local (tagScalar x) := by
    rintro ⟨b,h,_⟩
    have align := (ok.bounds _ _ h).2.1
    rw [tagged_nat] at align
    omega
  simp [ticket,outside]

def retained (W : World) : Frame := ⟨W.owners,empty,0⟩

theorem tagged_enter (ok : HeapOK W) (small : x.toNat < 2^63) :
    Enter (ValRel C k) [(.tagged63,.owned)] [.scalar x] [tagScalar x] (retained W) W := by
  refine ⟨ok,⟨fun _ => Nat.le_refl _,fun _ => Nat.zero_le _⟩,
    .cons (tagged_value small) .nil,?_,fun _ => Nat.zero_le _⟩
  simp only [charge,List.zip_cons_cons,List.zip_nil_left,List.foldr_cons,List.foldr_nil,
    tagged_ticket ok,↓reduceIte]
  rfl

theorem observe_tagged (h : TT (ValRel C k) .tagged63 F W U (.scalar x) y) :
    y = tagScalar x := by
  have test : ContRel C k .tagged63 F W (fun v => ∃ a, v = .scalar a ∧ tagScalar a = y)
      (fun _ r => r = y) := by
    intro V _ v r hr
    rw [ValRel] at hr
    obtain ⟨a,rfl,_,rfl⟩ := (hr V (future_refl V)).1
    simp
  obtain ⟨a,eq,out⟩ := (h _ _ test).mpr rfl
  cases eq
  exact out.symm

end Sinter.Cert.LogicalRelation
