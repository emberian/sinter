/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LeaseRefinement

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Sinter.Runtime Cert.HeapInjection

variable {H G : RcHeap} {h w : ArenaView} {u a n : Nat} {ρ : Injection}
  {t : UInt16} {fs : List RcVal}

theorem low32 (x : UInt64) : x &&& 0xffffffff = x.toUInt32.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt32.toNat_toUInt64,UInt64.toNat_toUInt32,
    show (0xffffffff : UInt64).toNat = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

theorem noDebt (h w : ArenaView) (x : UInt64) (empty : depth h w = 0) :
    payDebt h w x = false := by
  simp [payDebt,empty,evalCmp]

/-- Shared reset leaves the parent live. The caller retains projected
fields. This is the same extraction convention used by Image.reset_shared. -/
theorem shared_reset (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live (n+2) (.ctor t fs)) (empty : depth h w = 0)
    (room : Room H fs.length)
    (dups : (H.setCell a (.live (n+1) (.ctor t fs))).dupVals fs = .ok G) :
    ∃ v, observe (invoke procResetIdx [ρ a] h w) = .ok 0 #[v,w] ∧
      resetObj H (.ptr a) fs.length = .ok (.none,fs,G) ∧
      Image G ((fs.map (word ρ)).foldl incWord v.bytes) u ρ := by
  obtain ⟨_,ptr,_,addr⟩ := address_ok im sl (a := a) (by simp [live])
  have low := lowHeader (t := t) (k := fs.length) (im.ctor live).2.1
  have gt : shared (rd h (ρ a)) = true := by
    rw [shared,readHeader im sl live,low32]
    have more : (1 : UInt64) < (header (n+2) t fs.length).toUInt32.toUInt64 := by
      rw [UInt64.lt_iff_toNat_lt,UInt32.toNat_toUInt64,low]
      change 1 < n+2
      omega
    simp only [evalCmp,Bool.false_eq_true,↓reduceIte,more,decide_true]; rfl
  obtain ⟨reset,post⟩ := im.reset_shared live room dups
  refine ⟨_,replayObs (resetSharedTrace h w (ρ a))
    ⟨ptr,noDebt h w _ empty,gt,trivial⟩,reset,?_⟩
  simp only [wr,rd,ArenaView.writeMasked,ArenaView.readMasked,addr]
  exact post

/-- A physical detached shell retains the old tag. HeapInjection.Image
canonicalizes it to zero. Only this ghost view rewrites the old tag. -/
def normalize (b : ByteArray) (p : UInt64) (k : Nat) :=
  baWriteU64LE b p.toNat (header 0 0 k)

structure Shell (H : RcHeap) (v : ArenaView) (u : Nat) (ρ : Injection)
    (a k : Nat) : Prop where
  hole : H.getCell a = .reuseHole k
  image : Image H (normalize v.bytes (ρ a) k) u ρ
  addr : v.maskedOff (ρ a) 0 = (ρ a).toNat
  layout : rd v (ρ a) >>> 48 = k.toUInt64

theorem detach_bytes (h w : ArenaView) (p : UInt64)
    (addr : h.maskedOff p 0 = p.toNat) (off : h.maskedOff (domainRow w) offReuseCount = 32) :
    (detach h w p).bytes =
      baWriteU64LE (baWriteU64LE h.bytes p.toNat (rd h p &&& 0xffffffff00000000))
        32 (rd (wr h p (rd h p &&& 0xffffffff00000000)) (domainRow w) offReuseCount + 1) := by
  change baWriteU64LE (baWriteU64LE h.bytes (h.maskedOff p 0) _)
    (h.maskedOff (domainRow w) offReuseCount) _ = _
  rw [off,addr]

theorem low48 {x : UInt64} (bound : x.toNat < 2^48) : x >>> 48 = 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt bound

theorem detach_image {b : ByteArray} (im : Image H b u ρ)
    (live : H.getCell a = .live 1 (.ctor t fs)) (cleared counter : UInt64) :
    Image (H.setCell a (.reuseHole fs.length))
      (normalize (baWriteU64LE (baWriteU64LE b (ρ a).toNat cleared) 32 counter)
        (ρ a) fs.length) u ρ := by
  have busy : H.getCell a ≠ .free := by simp [live]
  obtain ⟨lo,_,fit⟩ := im.place _ busy
  rw [live,extent,ObjPayload.nfields] at fit
  have cap := im.capacity
  have prev := (im.reset_unique live).2
  refine ⟨im.lo,im.aligned,?_,im.limit,?_,prev.place,prev.sep,?_⟩
  · simp only [normalize,baWriteU64LE_size]; exact cap
  · rw [normalize,baReadU64LE_write_disjoint _ _ 0 _ (by omega),
      baReadU64LE_write_disjoint _ _ 0 _ (by omega),
      baReadU64LE_write_disjoint _ _ 0 _ (by omega)]
    exact im.control
  intro j
  by_cases eq : a = j
  · subst j; rw [getCell_setCell_self H (live_implies_lt_size H live)]
    refine ⟨(im.ctor live).2.2.1,baReadU64LE_write_self _ _ _ ?_⟩
    simp only [baWriteU64LE_size]; omega
  rw [getCell_setCell_ne H eq]
  by_cases fr : H.getCell j = .free
  · rw [fr]; trivial
  apply (im.stored j).frame
  intro r low high
  have dis := im.sep a j eq busy fr
  rw [live,extent,ObjPayload.nfields] at dis
  have := (im.place j fr).1
  rw [normalize,baReadU64LE_write_disjoint _ _ _ _ (by omega),
      baReadU64LE_write_disjoint _ _ _ _ (by omega),
      baReadU64LE_write_disjoint _ _ _ _ (by omega)]

theorem cleared_layout (b : ByteArray) (p : Nat) (lo : 128 ≤ p) (cap : p+8 ≤ b.size)
    (x count : UInt64) (small : x.toNat < 2^48) :
    baReadU64LE (baWriteU64LE (baWriteU64LE b p (x &&& 0xffffffff00000000)) 32 count) p >>> 48 = 0 := by
  rw [baReadU64LE_write_disjoint _ 32 _ _ (by omega),baReadU64LE_write_self _ _ _ cap]
  apply low48
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_left small

theorem leaf_facts (x : UInt64) (tag : UInt16) (eq : x = header 1 tag 0) :
    x.toUInt32 = 1 ∧ x.toNat < 2^48 := by
  rw [eq]
  constructor
  · rw [header,lowRc]; rfl
  · rw [header_nat _ _ _ (by decide) (by decide)]
    have := tag.toNat_lt
    omega

theorem reset_leaf (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live 1 (.ctor t [])) (row : domainRow w = 0) :
    ∃ G v, resetObj H (.ptr a) 0 = .ok (.hole a 0,[],G) ∧
      observe (invoke procResetIdx [ρ a] h w) = .ok (ρ a) #[v,w] ∧ Shell G v u ρ a 0 := by
  have busy : H.getCell a ≠ .free := by simp [live]
  obtain ⟨_,ptr,_,addr⟩ := address_ok im sl busy
  have load := readHeader im sl live
  obtain ⟨low,bound⟩ := leaf_facts _ t load
  have debt : payDebt h w (ρ a) = false := by simp [payDebt,evalCmp,low]
  have shr : shared (rd h (ρ a)) = false := by rw [shared,low32,low]; rfl
  have one : unique (rd h (ρ a)) = true := by rw [unique,low32,low]; rfl
  have hi := low48 bound
  have scan : scanned (rd h (ρ a)) = false := by rw [scanned,hi]; rfl
  let G := H.setCell a (.reuseHole 0)
  have hole : G.getCell a = .reuseHole 0 :=
    getCell_setCell_self H (live_implies_lt_size H live) _
  have lo := (im.place a busy).1
  have fit := (im.place a busy).2.2
  rw [live,extent,ObjPayload.nfields] at fit
  simp only [List.length_nil] at fit
  have cap := im.capacity
  have off : h.maskedOff (domainRow w) offReuseCount = 32 := by
    rw [row]
    exact sl.address (x := 0) (d := offReuseCount) (by change 0+32+8 ≤ u; omega)
  let v := detach h w (ρ a)
  have addr' : v.maskedOff (ρ a) 0 = (ρ a).toNat := addr
  refine ⟨G,v,(im.reset_unique live).1,replayObs (resetLeafTrace h w (ρ a))
    ⟨ptr,debt,shr,one,scan,trivial⟩,hole,?_,addr',?_⟩
  · unfold v
    rw [detach_bytes h w (ρ a) addr off]
    exact detach_image im live _ _
  · change rd v (ρ a) >>> 48 = 0
    rw [rd,ArenaView.readMasked,addr']
    unfold v
    rw [detach_bytes h w (ρ a) addr off]
    exact cleared_layout _ _ lo (by omega) _ _ bound

/-- Equal-width reuse overwrites the stale tag before the caller copies
the fields. The existing object slot and every other address stay fixed. -/
theorem reuse_refines (sh : Shell H h u ρ a fs.length) (w : ArenaView)
    (tag : UInt16) (smallFields : ∀ v ∈ fs, Small v) :
    ∃ G v, reuseOrAllocObj H (.hole a fs.length) tag fs = .ok (a,G) ∧
      G.freshAllocs = H.freshAllocs ∧ G.reuseHits = H.reuseHits + 1 ∧
      observe (invoke procReuseAllocIdx [ρ a,tag.toUInt64,fs.length.toUInt64] h w) =
        .ok (ρ a) #[v,w] ∧ Image G (fillPayload v (ρ a) ρ fs) u ρ := by
  have im := sh.image
  have busy : H.getCell a ≠ .free := by simp [sh.hole]
  obtain ⟨lo,al,hi⟩ := im.place _ busy
  rw [sh.hole,extent] at hi
  have cap := im.capacity
  rw [normalize,baWriteU64LE_size] at cap
  have st := im.stored a
  rw [sh.hole,Stored] at st
  have le : fs.length.toUInt64 ≤ 65535 := by
    rw [UInt64.le_iff_toNat_le]
    change fs.length % 2^64 ≤ 65535
    omega
  have hit : reuseTest (rd h (ρ a)) fs.length.toUInt64 = true := by
    rw [reuseTest,sh.layout]
    simp [evalCmp,le]
  have run := replayObs (reuseTrace h w (ρ a) tag.toUInt64 fs.length.toUInt64)
    ⟨(skip_of_ptr lo al).2.2,hit,trivial⟩
  rw [installed_header tag st.1] at run
  let d := HeapCell.live 1 (.ctor tag fs)
  let G := {H.setCell a d with reuseHits := H.reuseHits + 1}
  have lt := reuseHole_implies_lt_size H sh.hole
  have live : G.getCell a = d := getCell_setCell_self H lt d
  refine ⟨G,wr h (ρ a) (header 1 tag fs.length),?_,?_,rfl,run,?_⟩
  · simp [reuseOrAllocObj,RcHeap.reuseOrAllocCtor,sh.hole,G,d]
  · simp [G,RcHeap.setCell,lt]
  · simp only [fillPayload,wr,ArenaView.writeMasked,sh.addr]
    change Image G (copyObj h.bytes (ρ a).toNat ρ tag fs) u ρ
    apply im.update (g := G) busy (fun j ne => getCell_setCell_ne H ne d)
    · rw [live,sh.hole]; exact Nat.le_refl _
    · simp [copyObj,storeWords_size,normalize,baWriteU64LE_size]
    · intro r dis
      rw [sh.hole,extent] at dis
      unfold Apart at dis
      rw [copyObj,storeWords_frame _ _ _ (by simp; omega),normalize,
        baReadU64LE_write_disjoint _ _ _ _ (by omega)]
    · rw [live]
      exact copyObj_stored (by omega) st.1 smallFields

end Sinter.Assurance.Allocator
