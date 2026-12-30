/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ResetReuse

/-! The unique reset loop with one scanned immediate, including its SATB
and lazy-drop calls. Raw words after the scanned slot are never visited. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Sinter.Runtime Cert.HeapInjection

def cleared (h : ArenaView) (p : UInt64) := wr h p (rd h p &&& 0xffffffff00000000)
def logging (h : ArenaView) := evalCmp .ult false (atomicRead h 0 offGcPhase - 1) 3 != 0
def second (hdr : UInt64) := evalCmp .ult false 1 ((hdr >>> 48) &&& 255) != 0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 4000000 in
theorem resetOneTrace (h w : ArenaView) (x : UInt64) :
    trace procResetIdx [x] h w [false,false,false,true,true,false,true,false] =
      (avoidReset x = false ∧ payDebt h w x = false ∧ shared (rd h x) = false ∧
       unique (rd h x) = true ∧ scanned (rd h x) = true ∧ logging (cleared h x) = false ∧
       skip (rd (cleared h x) (x+0) 8) = true ∧ second (rd h x) = false ∧ True,
       .ok x #[detach h w x,w]) := by path_refl

/-- Masking the count cannot affect either layout byte. -/
theorem cleared_high (x : UInt64) :
    (x &&& 0xffffffff00000000) >>> 48 = x >>> 48 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,UInt64.toNat_shiftRight,UInt64.toNat_and]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,Nat.testBit_and]
  change (x.toNat.testBit (48+i) && (0xffffffff00000000 : Nat).testBit (48+i)) =
    x.toNat.testBit (48+i)
  by_cases hi : 48+i < 64
  · have mask : (0xffffffff00000000 : Nat).testBit (48+i) = true := by
      rw [show (0xffffffff00000000 : Nat) = (2^32-1) <<< 32 by decide,
        Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      simp; omega
    rw [mask,Bool.and_true]
  · have lt := x.toNat_lt
    have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 64 ≤ 48+i by omega)))
    rw [zero,Bool.false_and]

variable {H : RcHeap} {h w : ArenaView} {u a : Nat} {ρ : Injection} {t : UInt16}

theorem layout_word (tag : UInt16) (k : Nat) (width : k < 256) :
    header 1 tag k >>> 48 = k.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,header_nat _ _ _ (by decide) width]
  have := tag.toNat_lt
  change (1 + tag.toNat * 2^32 + k * 2^48) / 2^48 = k % 2^64
  omega

theorem reset_scalar (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    {v : UInt64} (live : H.getCell a = .live 1 (.ctor t [.scalar v]))
    (row : domainRow w = 0) (idle : logging (cleared h (ρ a)) = false) :
    ∃ G z, resetObj H (.ptr a) 1 = .ok (.hole a 1,[.scalar v],G) ∧
      observe (invoke procResetIdx [ρ a] h w) = .ok (ρ a) #[z,w] ∧ Shell G z u ρ a 1 := by
  have busy : H.getCell a ≠ .free := by simp [live]
  obtain ⟨_,ptr,_,addr⟩ := address_ok im sl busy
  have load := readHeader im sl live
  have low : (rd h (ρ a)).toUInt32 = 1 := by rw [load,header,lowRc]; rfl
  have debt : payDebt h w (ρ a) = false := by simp [payDebt,evalCmp,low]
  have shr : shared (rd h (ρ a)) = false := by rw [shared,low32,low]; rfl
  have one : unique (rd h (ρ a)) = true := by rw [unique,low32,low]; rfl
  have layout : rd h (ρ a) >>> 48 = 1 := by rw [load]; exact layout_word t 1 (by decide)
  have scan : scanned (rd h (ρ a)) = true := by rw [scanned,layout]; rfl
  have stop : second (rd h (ρ a)) = false := by rw [second,layout]; rfl
  obtain ⟨lo,_,fit⟩ := im.place _ busy
  rw [live,extent,ObjPayload.nfields,List.length_cons,List.length_nil] at fit
  have cap := im.capacity
  have off : h.maskedOff (domainRow w) offReuseCount = 32 := by
    rw [row]
    exact sl.address (x := 0) (d := offReuseCount) (by change 0+32+8 ≤ u; omega)
  have child : rd (cleared h (ρ a)) (ρ a + 0) 8 = tagScalar v := by
    have pos := sl.address (x := ρ a) (d := 8) (by change (ρ a).toNat + 8 + 8 ≤ u; omega)
    rw [UInt64.add_zero]
    change baReadU64LE (baWriteU64LE h.bytes (h.maskedOff (ρ a) 0)
        (rd h (ρ a) &&& 0xffffffff00000000)) (h.maskedOff (ρ a) 8) = _
    rw [addr,pos,show (8 : UInt32).toNat = 8 from rfl,baReadU64LE_write_disjoint _ _ _ _ (.inl (Nat.le_refl _))]
    exact ((im.ctor live).2.2.2.2 0 (.scalar v) rfl).2
  have pass : skip (rd (cleared h (ρ a)) (ρ a + 0) 8) = true := by
    rw [child,skip,show tagScalar v &&& 1 = 1 from beq_iff_eq.mp (isTaggedScalar_tagScalar v)]
    simp only [evalCmp,Bool.false_eq_true,↓reduceIte]
    split <;> rfl
  let z := detach h w (ρ a)
  have addr' : z.maskedOff (ρ a) 0 = (ρ a).toNat := addr
  refine ⟨H.setCell a (.reuseHole 1),z,(im.reset_unique live).1,
    replayObs (resetOneTrace h w (ρ a)) ⟨ptr,debt,shr,one,scan,idle,pass,stop,trivial⟩,
    getCell_setCell_self H (live_implies_lt_size H live) _,?_,addr',?_⟩
  · unfold z
    rw [detach_bytes h w (ρ a) addr off]
    exact detach_image im live _ _
  · change rd z (ρ a) >>> 48 = 1
    rw [rd,ArenaView.readMasked,addr']
    unfold z
    rw [detach_bytes h w (ρ a) addr off,baReadU64LE_write_disjoint _ 32 _ _ (by omega),
      baReadU64LE_write_self _ _ _ (by omega),cleared_high,layout]

end Sinter.Assurance.Allocator
