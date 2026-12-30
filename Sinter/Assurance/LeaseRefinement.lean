/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.RcRefinement
import Sinter.Assurance.Exhaustion

/-! A lease reserves a disjoint slot below the committed limit. The allocator
writes only its header. The caller owns initialization of the payload words. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Perceus.RcSound Sinter.Runtime Cert.HeapInjection
open Sinter.Runtime.IncineratorFastInline

variable {H : RcHeap} {h w : ArenaView} {u a : Nat} {ρ : Injection}

/-- The control word and all occupied ranges are outside this write. -/
def Outside (H : RcHeap) (ρ : Injection) (p size : Nat) :=
  8 ≤ p ∧ ∀ j, H.getCell j ≠ .free →
    p + size ≤ (ρ j).toNat ∨ (ρ j).toNat + extent (H.getCell j) ≤ p

theorem metaWrite (im : Image H h.bytes u ρ) (p v : UInt64) (d : UInt32)
    (sep : Outside H ρ (h.maskedOff p d) 8) :
    Image H (wr h p v d).bytes u ρ := by
  simp only [wr,ArenaView.writeMasked]
  refine ⟨im.lo,im.aligned,by rw [baWriteU64LE_size]; exact im.capacity,im.limit,
    (baReadU64LE_write_disjoint _ _ _ _ (.inr sep.1)).trans im.control,im.place,im.sep,?_⟩
  intro j
  by_cases free : H.getCell j = .free
  · rw [free]; trivial
  apply (im.stored j).frame
  intro r lo hi
  have := sep.2 j free
  exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

theorem installed_header (tag : UInt16) {k : Nat} (hk : k < 256) :
    installed tag.toUInt64 k.toUInt64 = header 1 tag k := by
  have mask : tag.toUInt64 &&& 65535 = tag.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,show (65535 : UInt64).toNat = 2^16-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,UInt16.toNat_toUInt64,Nat.mod_eq_of_lt tag.toNat_lt]
  have count : k.toUInt8.toUInt16.toUInt64 = k.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt16.toNat_toUInt64,UInt8.toNat_toUInt16]
    change k % 256 = k % 2^64
    omega
  rw [installed,mask,header,packSplitObjHdr_zero_raw,packObjHdr,count]
  rfl

/-- The SSA pop selects the first free bit of the lease, consumes exactly
that bit and leaves every other bit unchanged. -/
theorem pop_bit {m : UInt64} (nonempty : m ≠ 0) :
    let i := (evalBitCtz64 m).toNat
    i < 64 ∧ testBit m i ∧ testBit (rest m) i = false ∧
      (∀ j, j < i → testBit m j = false) ∧
      ∀ j, j ≠ i → j < 64 → testBit (rest m) j = testBit m j := by
  have eq : evalBitCtz64 m = (ctz64 m).toUInt64 :=
    Option.some.inj (IncineratorGc.evalAlu_ctz64 m m)
  have lt := ctz_bound nonempty
  rw [eq,show (ctz64 m).toUInt64.toNat = ctz64 m from
    Nat.mod_eq_of_lt (by change ctz64 m < 2^64; omega)]
  obtain ⟨hit,miss,keep⟩ := blsr_clears_ctz_and_preserves_others m nonempty
  exact ⟨lt,hit,miss,(IncineratorGc.tzcnt_first m lt).2,keep⟩

structure Credit (H : RcHeap) (ρ : Injection) (u : Nat) (h w : ArenaView)
    (l : UInt64) (k : Nat) : Prop where
  request : l.toNat ≤ 65535
  linked : segment h w l ≠ 0
  nonempty : lease h w l ≠ 0
  leaseWord : Outside H ρ (h.maskedOff (segment h w l) offLease) 8
  headWord : Outside H ρ (h.maskedOff (headAddr h w l) 0) 8
  countWord : Outside H ρ (h.maskedOff (domainRow w) offAllocCount) 8
  slots : ∀ i : UInt64, i.toNat < 64 → testBit (lease h w l) i.toNat →
    let s := segment h w l
    let p := (s + rd (popped h w l) s offPayload) +
      ((rd h s offCursor ||| i) <<< (shift h l &&& 63))
    128 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 8*(k+1) ≤ u ∧ Outside H ρ p.toNat (8*(k+1))

def beforeInstall (h w : ArenaView) (l : UInt64) :=
  let v := if retire h w l then unlink h w l else popped h w l
  wr v (domainRow w) (rd v (domainRow w) offAllocCount + 1) offAllocCount

theorem lease_run {l : UInt64} {k : Nat} (c : Credit H ρ u h w l k) (t : UInt64) :
    let p := address h w l
    let ans := Result.ok p #[wr (beforeInstall h w l) p (installed t l),w]
    observe (invoke procAllocIdx [t,l] h w) = ans ∧
    observe (invoke procReuseAllocIdx [0,t,l] h w) = ans := by
  have ok : active h w l (retire h w l) := by
    have le : l ≤ 65535 := c.request
    exact ⟨by simp [evalCmp,le],bne_iff_ne.mpr c.linked,bne_iff_ne.mpr c.nonempty,rfl,trivial⟩
  change _ = Result.ok _ #[afterPop h w t l (retire h w l),w] ∧
    _ = Result.ok _ #[afterPop h w t l (retire h w l),w]
  cases eq : retire h w l
  · rw [eq] at ok
    exact ⟨replayObs (popTrace h w t l) ok,replayObs (fallbackTrace h w t l) ⟨rfl,ok⟩⟩
  · rw [eq] at ok
    exact ⟨replayObs (unlinkTrace h w t l) ok,replayObs (fallbackUnlinkTrace h w t l) ⟨rfl,ok⟩⟩

theorem meta_preserved {l : UInt64} {k : Nat} (im : Image H h.bytes u ρ)
    (c : Credit H ρ u h w l k) : Image H (beforeInstall h w l).bytes u ρ := by
  have pop : Image H (popped h w l).bytes u ρ :=
    metaWrite im _ _ _ c.leaseWord
  have un : Image H (unlink h w l).bytes u ρ :=
    metaWrite (h := popped h w l) pop _ _ _ c.headWord
  unfold beforeInstall
  cases retire h w l
  · exact metaWrite (h := popped h w l) pop _ _ _ c.countWord
  · exact metaWrite (h := unlink h w l) un _ _ _ c.countWord

/-- Rebase the fresh logical index at a leased address, without moving
the bump pointer. Existing edges cannot designate a fresh logical index. -/
theorem fill_slot {b : ByteArray} {p : Nat} {fs : List RcVal} (im : Image H b u ρ)
    (den : Denotes H) (lo : 128 ≤ p) (al : p % 8 = 0) (fit : p + 8*(fs.length+1) ≤ u)
    (free : Outside H ρ p (8*(fs.length+1))) (width : fs.length < 256)
    (smallFields : ∀ v ∈ fs, Small v) (tag : UInt16) :
    let σ := extend ρ H p
    Image (H.allocFresh (.ctor tag fs)).2 (copyObj b p σ tag fs) u σ := by
  let pl := ObjPayload.ctor tag fs
  let G := (H.allocFresh pl).2
  let σ := extend ρ H p
  have fresh : G.getCell H.cells.size = .live 1 pl := getCell_allocFresh_self H pl
  have prior : ∀ j, j ≠ H.cells.size → G.getCell j = H.getCell j :=
    fun _ ne => getCell_allocFresh_ne H pl ne
  have keep : ∀ j, j ≠ H.cells.size → σ j = ρ j := fun _ ne => ite_eq_right ne
  have addr : (σ H.cells.size).toNat = p := by
    have := im.limit
    rw [show σ H.cells.size = p.toUInt64 from ite_eq_left rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have stored (j : Nat) : Stored σ b (ρ j).toNat (H.getCell j) := by
    have st := im.stored j
    cases e : H.getCell j with
    | free => trivial
    | reuseHole => rwa [e] at st
    | live n pl =>
      rw [e] at st
      cases pl with
      | pap | array => exact False.elim st
      | ctor t vs =>
        obtain ⟨ps,rs⟩ := den _ _ _ _ e
        obtain ⟨pos,lim,w,hd,f⟩ := st
        refine ⟨pos,lim,w,hd,?_⟩
        intro i v hv
        obtain ⟨q,r⟩ := field_denotes rs hv
        rw [show word σ v = word ρ v from word_extend r]
        exact f i v hv
  change Image G (copyObj b p σ tag fs) u σ
  refine ⟨im.lo,im.aligned,by rw [copyObj,storeWords_size]; exact im.capacity,im.limit,
    (storeWords_frame _ _ _ (.inl (by omega))).trans im.control,?_,?_,?_⟩
  · intro j hj
    by_cases e : j = H.cells.size
    · subst j; rw [fresh,addr]; exact ⟨lo,al,fit⟩
    rw [prior j e] at hj
    rw [prior j e,keep j e]; exact im.place _ hj
  · intro j q ne hj hq
    by_cases e : j = H.cells.size
    · subst j; rw [prior q ne.symm] at hq
      rw [fresh,addr,keep q ne.symm,prior q ne.symm]
      exact free.2 q hq
    rw [prior j e] at hj
    rw [keep j e,prior j e]
    by_cases f : q = H.cells.size
    · subst q; rw [fresh,addr]; exact (free.2 j hj).symm
    rw [prior q f] at hq
    rw [keep q f,prior q f]; exact im.sep _ _ ne hj hq
  · intro j
    by_cases e : j = H.cells.size
    · subst j; rw [fresh,addr]; exact copyObj_stored (Nat.le_trans fit im.capacity) width smallFields
    rw [prior j e,keep j e]
    by_cases fr : H.getCell j = .free
    · rw [fr]; trivial
    apply (stored j).frame
    intro r low hi
    have := free.2 j fr
    apply storeWords_frame
    simp only [List.length_cons,List.length_map]
    omega


/-- Payload stores are performed by the caller after the primitive returns. -/
def fillPayload (v : ArenaView) (p : UInt64) (σ : Injection) (fs : List RcVal) :=
  storeWords v.bytes (p.toNat + 8) (fs.map (word σ))

theorem alloc_refines (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (den : Denotes H) (tag : UInt16) (fs : List RcVal) (width : fs.length < 256)
    (smallFields : ∀ v ∈ fs, Small v) (c : Credit H ρ u h w fs.length.toUInt64 fs.length) :
    let p := address h w fs.length.toUInt64
    let σ := extend ρ H p.toNat
    let (a,G) := allocObj H (.ctor tag fs)
    ∃ v, σ a = p ∧ reuseOrAllocObj H .none tag fs = .ok (a,G) ∧
      observe (invoke procAllocIdx [tag.toUInt64,fs.length.toUInt64] h w) = .ok p #[v,w] ∧
      observe (invoke procReuseAllocIdx [0,tag.toUInt64,fs.length.toUInt64] h w) = .ok p #[v,w] ∧
      Image G (fillPayload v p σ fs) u σ := by
  let l := fs.length.toUInt64
  let p := address h w l
  let v := beforeInstall h w l
  have run := lease_run c tag.toUInt64
  have post := meta_preserved im c
  have bit := pop_bit c.nonempty
  obtain ⟨lo,al,fit,freeSlot⟩ := c.slots _ bit.1 bit.2.1
  have addr : v.maskedOff p 0 = p.toNat := by
    have m : v.maskPow2Minus1 = h.maskPow2Minus1 := by
      unfold v beforeInstall
      cases retire h w l <;> rfl
    rw [ArenaView.maskedOff,m]
    have bound : p.toNat + 8*(fs.length+1) ≤ u := fit
    exact sl.address (x := p) (d := 0) (by change p.toNat + 0 + 8 ≤ u; omega)
  refine ⟨wr v p (installed tag.toUInt64 l),?_,rfl,run.1,run.2,?_⟩
  · change extend ρ H p.toNat H.cells.size = p
    simp [extend]
  · have hdr : installed tag.toUInt64 l = header 1 tag fs.length := installed_header _ width
    simp only [fillPayload,wr,ArenaView.writeMasked,addr,hdr]
    exact fill_slot post den lo al fit freeSlot width smallFields tag

/-- Neither exhausted path writes an object, control byte, or work entry.
The quiescence premises reflect the two reclamation calls before trap 10. -/
theorem outOfMemory (im : Image H h.bytes u ρ) (t l : UInt64) {compact : Bool}
    (full : exhausted h w l compact) :
    observe (invoke procAllocIdx [t,l] h w) = .trap 10 #[h,w] ∧
    ∀ j, Stored ρ h.bytes (ρ j).toNat (H.getCell j) := by
  refine ⟨?_,im.stored⟩
  cases compact with
  | false => exact replayObs (regularOOMTrace h w t l) full
  | true => exact replayObs (compactOOMTrace h w t l) full

end Sinter.Assurance.Allocator
