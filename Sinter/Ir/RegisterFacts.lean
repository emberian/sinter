/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

set_option autoImplicit false
namespace Sinter.Ir.RegisterFacts
/-- O(1) kernel-WHNF `SinterSlot` equality test via proved injective slab and extension encoding
    (avoids unfolding the 441-branch auto-derived `DecidableEq SinterSlot` proof tree in kernel `whnf`!). -/
@[inline] def slotEq (a b : SinterSlot) : Bool :=
  let (a0, a1) := SinterSlot.encodeSlot a
  let (b0, b1) := SinterSlot.encodeSlot b
  a0 == b0 && a1 == b1 && a.encodeExt == b.encodeExt

theorem slotEq_iff (a b : SinterSlot) : slotEq a b = true ↔ a = b := by
  constructor
  · intro h
    unfold slotEq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ha := SinterSlot.decodeSlot_encodeSlot a
    have hb := SinterSlot.decodeSlot_encodeSlot b
    rw [h.1.1, h.1.2, h.2, hb] at ha
    injection ha with hba
    exact hba.symm
  · rintro rfl
    unfold slotEq; simp

abbrev Words := Array UInt64
abbrev Memory := Array ArenaView

abbrev rd := rdReg
abbrev wr := wrReg

def pad (n : Nat) (r : Words) : Words :=
  if r.size < n then r ++ Array.replicate (n - r.size) 0 else r

@[simp] theorem wr_size (r : Words) (i : VReg) (v : UInt64) :
    (wr r i v).size = r.size := wrReg_size ..

theorem rd_opt (r : Words) (i : VReg) : rd r i = r[i.toNat]?.getD 0 := by
  by_cases h : i.toNat < r.size
  · simp [rd,rdReg,h]
  · rw [Array.getElem?_eq_none (by omega)]; simp [rd,rdReg,h]

theorem rd_wr (r : Words) (d i : VReg) (v : UInt64) (hd : d.toNat < r.size) :
    rd (wr r d v) i = if d = i then v else rd r i := by
  simp only [rd_opt, wr, wrReg, hd, ↓reduceIte, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, UInt16.toNat_inj]
  split <;> rfl

theorem rd_pad (n : Nat) (r : Words) (i : VReg) : rd (pad n r) i = rd r i := by
  unfold pad
  split
  · simp only [rd_opt, Array.getElem?_append]
    by_cases h : i.toNat < r.size
    · simp [h]
    · rw [Array.getElem?_eq_none (xs := r) (i := i.toNat) (by omega)]
      simp [h, Array.getElem?_replicate]; split <;> rfl
  · rfl

theorem rd_high (n : Nat) (r : Words) (d i : VReg) (v : UInt64) (hd : d.toNat < n) :
    rd (wr (pad n r) d v) i = if d = i then v else rd r i := by
  rw [rd_wr, rd_pad]
  unfold pad; split
  · simp only [Array.size_append, Array.size_replicate]; omega
  · omega

theorem bind_size (r : Words) (ds : List VReg) (vs : List UInt64) :
    (bindParams r ds vs).size = r.size := by
  induction ds generalizing r vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons x xs => exact (ih (wr r d x) xs).trans (wr_size ..)

end Sinter.Ir.RegisterFacts
