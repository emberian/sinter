/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LeaseRefinement

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Sinter.Runtime Cert.HeapInjection
variable {H : RcHeap} {h w : ArenaView} {u a : Nat} {ρ : Injection}
  {t : UInt16} {fs : List RcVal}

def dead (H : RcHeap) (a : Nat) : RcHeap :=
  {H.setCell a .free with freeCount := H.freeCount + 1}

/-- Six reserved words precede the private drop stack. Arithmetic on a
well-formed head cannot wrap through the return area. -/
theorem space_iff (bounded : (depth h w).toNat < 2^32) :
    hasSpace h w = true ↔ ((depth h w).toNat + 7) * 8 ≤ w.byteLen.toNat := by
  have eq : hasSpace h w = true ↔ depth h w + (6 : UInt64) < (w.byteLen >>> 3 : UInt64) := by
    simp [hasSpace,evalCmp]
  rw [eq,UInt64.lt_iff_toNat_lt,UInt64.toNat_add,UInt64.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow]
  change ((depth h w).toNat + 6) % 2^64 < w.byteLen.toNat / 8 ↔ _
  omega

theorem lastChecks (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live 1 (.ctor t fs)) :
    skip (ρ a) = false ∧ eq32 (rd h (ρ a)) 0 = false ∧ eq32 (rd h (ρ a)) 1 = true := by
  refine ⟨(address_ok im sl (a := a) (by simp [live])).1,?_⟩
  rw [readHeader im sl live,eq32_iff,eq32_iff,header,lowRc]
  exact ⟨rfl,rfl⟩

theorem queue_full (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live 1 (.ctor t fs)) (bounded : (depth h w).toNat < 2^32)
    (full : w.byteLen.toNat < ((depth h w).toNat + 7) * 8) :
    invoke procDropLazyIdx [ρ a] h w = some (.trapped 12 #[h,w] []) := by
  obtain ⟨ptr,nz,one⟩ := lastChecks im sl live
  have no : hasSpace h w = false := Bool.eq_false_iff.mpr fun yes =>
    Nat.not_le_of_lt full ((space_iff bounded).mp yes)
  exact replay (fullTrace h w (ρ a)) ⟨ptr,nz,one,no,trivial⟩

def pendingHeap (h w : ArenaView) (x : UInt64) :=
  wr (wr h x (rd h x - 1)) (domainRow w) (depth h w + 1) offWorkHead

def pendingWork (h w : ArenaView) (x : UInt64) :=
  wr w (depth h w <<< 3) x ReturnABI.dropBase

theorem top_word (sl : Cert.HeapInjection.Slab w w.byteLen.toNat)
    (space : ((depth h w).toNat + 7) * 8 ≤ w.byteLen.toNat) (x : UInt64) :
    let q := pendingWork h w x
    baReadU64LE q.bytes ((depth h w).toNat * 8 + 48) = x ∧
    ∀ i, i < (depth h w).toNat →
      baReadU64LE q.bytes (i*8+48) = baReadU64LE w.bytes (i*8+48) := by
  have lim := w.byteLen.toNat_lt
  have shiftEq : (depth h w <<< 3).toNat = (depth h w).toNat * 8 := by
    rw [UInt64.toNat_shiftLeft,Nat.shiftLeft_eq]
    change ((depth h w).toNat * 8) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have addr : w.maskedOff (depth h w <<< 3) ReturnABI.dropBase = (depth h w).toNat * 8 + 48 := by
    rw [sl.address,shiftEq]; rfl
    rw [shiftEq]
    change (depth h w).toNat * 8 + 48 + 8 ≤ w.byteLen.toNat
    omega
  have wf := sl.wf
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  simp only [pendingWork,wr,ArenaView.writeMasked,addr]
  exact ⟨baReadU64LE_write_self _ _ _ (by omega),
    fun i hi => baReadU64LE_write_disjoint _ _ _ _ (by omega)⟩

/-- The parent disappears from the image immediately. Its pending edges
remain as owned roots until the queue drains. Applying their abstract
drops yields exactly the eager RcHeap result, including child faults. -/
theorem last_release (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live 1 (.ctor t fs)) (ws : Cert.HeapInjection.Slab w w.byteLen.toNat)
    (bounded : (depth h w).toNat < 2^32)
    (space : ((depth h w).toNat + 7) * 8 ≤ w.byteLen.toNat)
    (row : domainRow w = 0) (fuel : Nat) :
    let p := ρ a
    let v := pendingHeap h w p
    let q := pendingWork h w p
    invoke procDropLazyIdx [p] h w = some (.returned 1 #[v,q] []) ∧
    Image (dead H a) v.bytes u ρ ∧
    baReadU64LE v.bytes 16 = depth h w + 1 ∧
    baReadU64LE q.bytes ((depth h w).toNat * 8 + 48) = p ∧
    baReadU64LE v.bytes p.toNat = header 0 t fs.length ∧
    Fields ρ v.bytes p.toNat fs ∧
    releaseObj (fuel+1) H (.ptr a) = RcHeap.dropVals fuel (dead H a) fs := by
  obtain ⟨ptr,nz,one⟩ := lastChecks im sl live
  have busy : H.getCell a ≠ .free := by simp [live]
  have addr := (address_ok im sl busy).2.2.2
  have headOff : h.maskedOff (domainRow w) offWorkHead = 16 := by
    rw [row]
    exact sl.address (x := 0) (d := offWorkHead) (by have := im.lo; change 0+16+8 ≤ u; omega)
  have lo := (im.place a busy).1
  have fit := (im.place a busy).2.2
  rw [live,extent,ObjPayload.nfields] at fit
  have cap := im.capacity
  have pending : (pendingHeap h w (ρ a)).bytes =
      baWriteU64LE (baWriteU64LE h.bytes (ρ a).toNat (rd h (ρ a)-1)) 16 (depth h w + 1) := by
    change baWriteU64LE (baWriteU64LE h.bytes (h.maskedOff (ρ a) 0) _)
      (h.maskedOff (domainRow w) offWorkHead) _ = _
    rw [headOff,addr]
  have sub : rd h (ρ a) - 1 = header 0 t fs.length := by
    rw [readHeader im sl live,← header_inc (n := 0) (by decide) (im.ctor live).2.2.1,
      UInt64.add_sub_cancel]
  refine ⟨replay (lastTrace h w (ρ a)) ⟨ptr,nz,one,(space_iff bounded).mpr space,trivial⟩,
    ?_,?_,(top_word ws space (ρ a)).1,?_,?_,?_⟩
  · have freed : Image (dead H a) (wr h (ρ a) (rd h (ρ a)-1)).bytes u ρ := by
      apply im.update (g := dead H a) (a := a) busy (fun j ne => getCell_setCell_ne H ne .free)
      · rw [show (dead H a).getCell a = .free from
          getCell_setCell_self H (live_implies_lt_size H live) .free]
        exact Nat.zero_le _
      · exact baWriteU64LE_size _ _ _
      · intro r dis
        rw [live,extent,ObjPayload.nfields] at dis
        unfold Apart at dis
        simp only [wr,ArenaView.writeMasked,addr]
        exact baReadU64LE_write_disjoint _ _ _ _ (by omega)
      · rw [show (dead H a).getCell a = .free from
            getCell_setCell_self H (live_implies_lt_size H live) .free]; trivial
    refine metaWrite (h := wr h (ρ a) (rd h (ρ a)-1)) freed _ _ _ ?_
    change Outside _ _ (h.maskedOff (domainRow w) offWorkHead) _
    rw [headOff]
    exact ⟨by decide,fun j hj => .inl (Nat.le_trans (by decide : 16+8 ≤ 128) (freed.place j hj).1)⟩
  · rw [pending]
    apply baReadU64LE_write_self
    rw [baWriteU64LE_size]; omega
  · rw [pending,sub]
    rw [baReadU64LE_write_disjoint _ 16 _ _ (by omega)]
    exact baReadU64LE_write_self _ _ _ (by omega)
  · intro i v hi
    have f := (im.ctor live).2.2.2.2 i v hi
    refine ⟨f.1,?_⟩
    rw [pending]
    rw [baReadU64LE_write_disjoint _ 16 _ _ (by omega),
        baReadU64LE_write_disjoint _ _ _ _ (by omega)]
    exact f.2
  · simp [releaseObj,RcHeap.dropVal,live,RcHeap.dropVals,dead,ObjPayload.childVals]

end Sinter.Assurance.Allocator
