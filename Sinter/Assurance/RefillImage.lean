/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Refill

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator.Refill
open Ir Sinter.Runtime Perceus Cert.HeapInjection IncineratorFastInline

/-- All control writes are outside the injection. Every bit advertised
as free must provide space for the entire request. -/
structure Bitmap (H : RcHeap) (ρ : Injection) (u : Nat) (h w : ArenaView) (l : UInt64)
    (k : Nat) : Prop where
  nonempty : rd h (segment h w l) offNonFullSummary ≠ 0
  freeBit : free h (segment h w l) ≠ 0
  allocWord : Outside H ρ (h.maskedOff (wordPtr h (segment h w l)) 0) 8
  owned : Outside H ρ (h.maskedOff (wordPtr h (segment h w l)) offOwned) 8
  summary : Outside H ρ (h.maskedOff (segment h w l) offSummary) 8
  nonFull : Outside H ρ (h.maskedOff (segment h w l) offNonFullSummary) 8
  cursor : Outside H ρ (h.maskedOff (segment h w l) offCursor) 8
  lease : Outside H ρ (h.maskedOff (segment h w l) offLease) 8
  head : Outside H ρ (h.maskedOff (headAddr h w l) 0) 8
  count : Outside H ρ (h.maskedOff (domainRow w) offAllocCount) 8
  slots : ∀ i : UInt64, i.toNat < 64 → testBit (free h (segment h w l)) i.toNat →
    let s := segment h w l
    let p := (s + rd (claim h s) s offPayload) +
      (((wordIndex h s <<< 6) ||| i) <<< (shift h l &&& 63))
    128 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 8*(k+1) ≤ u ∧ Outside H ρ p.toNat (8*(k+1))

variable {H : RcHeap} {ρ : Injection} {u : Nat} {h w : ArenaView} {l : UInt64} {k : Nat}

theorem wr_mask (v : ArenaView) (p x : UInt64) (d : UInt32) :
    (wr v p x d).maskPow2Minus1 = v.maskPow2Minus1 := rfl

theorem wr_addr (v : ArenaView) (p x q : UInt64) (d e : UInt32) :
    (wr v p x d).maskedOff q e = v.maskedOff q e := rfl

theorem wr_data (v : ArenaView) (p x : UInt64) (d : UInt32) :
    (wr v p x d).bytes = Ir.Slab.baWriteU64LE v.bytes (v.maskedOff p d) x := rfl

attribute [local irreducible] wr

theorem before_frame (im : Image H h.bytes u ρ) (c : Bitmap H ρ u h w l k) (last : Bool) :
    Image H (before h w l last).bytes u ρ := by
  have claimed : Image H (claim h (segment h w l)).bytes u ρ := by
    unfold claim
    refine metaWrite (metaWrite (metaWrite (metaWrite (metaWrite (metaWrite im _ _ _ c.allocWord)
      _ _ _ ?_) _ _ _ ?_) _ _ _ ?_) _ _ _ ?_) _ _ _ ?_
    all_goals simp only [wr_addr]
    · exact c.owned
    · exact c.summary
    · exact c.nonFull
    · exact c.cursor
    · exact c.lease
  unfold before
  cases last
  · refine metaWrite (h := claim h (segment h w l)) claimed _ _ _ ?_
    simpa only [claim,wr_addr] using c.count
  · refine metaWrite (metaWrite (h := claim h (segment h w l)) claimed _ _ _ ?_) _ _ _ ?_
    · simpa only [claim,wr_addr] using c.head
    · simpa only [claim,wr_addr] using c.count

theorem alloc_refines {last : Bool} (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (den : Denotes H) (tag : UInt16) (fs : List RcVal) (width : fs.length < 256)
    (smallFields : ∀ v ∈ fs, Small v) (c : Bitmap H ρ u h w fs.length.toUInt64 fs.length)
    (ok : available h w fs.length.toUInt64 last) :
    let l := fs.length.toUInt64
    let p := atSlot h (segment h w l) (shift h l)
    let σ := extend ρ H p.toNat
    let (a,G) := allocObj H (.ctor tag fs)
    ∃ v, σ a = p ∧ observe (invoke procAllocIdx [tag.toUInt64,l] h w) = .ok p #[v,w] ∧
      Image G (fillPayload v p σ fs) u σ := by
  let l := fs.length.toUInt64
  let p := atSlot h (segment h w l) (shift h l)
  let v := before h w l last
  have post := before_frame im c last
  have bit := pop_bit c.freeBit
  obtain ⟨lo,al,fit,freeSlot⟩ := c.slots _ bit.1 bit.2.1
  have bound : p.toNat + 8*(fs.length+1) ≤ u := fit
  have addr : v.maskedOff p 0 = p.toNat := by
    have m : v.maskPow2Minus1 = h.maskPow2Minus1 := by
      unfold v before
      cases last <;> simp only [claim,wr_mask,Bool.false_eq_true,↓reduceIte]
    rw [ArenaView.maskedOff,m]
    exact sl.address (x := p) (d := 0) (by change p.toNat + 0 + 8 ≤ u; omega)
  refine ⟨wr v p (installed tag.toUInt64 l),?_,run h w tag.toUInt64 l ok,?_⟩
  · change extend ρ H p.toNat H.cells.size = p
    simp [extend]
  · have hdr : installed tag.toUInt64 l = header 1 tag fs.length := installed_header _ width
    simp only [fillPayload,wr_data,addr,hdr]
    exact fill_slot post den lo al bound freeSlot width smallFields tag

end Sinter.Assurance.Allocator.Refill
