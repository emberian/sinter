/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AllocatorPaths
import Sinter.Cert.HeapInjection

set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Allocator
open Ir Ir.Slab Perceus Sinter.Runtime Cert.HeapInjection

abbrev retainObj := RcHeap.dupVal
abbrev releaseObj := RcHeap.dropVal
abbrev resetObj := RcHeap.resetCtor
abbrev reuseOrAllocObj := RcHeap.reuseOrAllocCtor
abbrev allocObj := RcHeap.allocFresh

variable {H G : RcHeap} {h : ArenaView} {u a n : Nat} {ρ : Injection}
  {t : UInt16} {fs : List RcVal}

theorem eq32_iff (x y : UInt64) : eq32 x y = decide (x.toUInt32 = y.toUInt32) := by
  by_cases e : x.toUInt32 = y.toUInt32 <;> simp [eq32,evalCmp,e]

theorem lowRc (r : UInt32) (tag : UInt16) (scan raw : UInt8) :
    (packSplitHdr r tag scan raw).toUInt32 = r := by
  have eq := (unpack_packHdr r tag scan raw).1
  unfold unpackHdrRc unpackObjRc at eq
  refine Eq.trans ?_ eq
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32,UInt64.toNat_toUInt32,UInt64.toNat_and,
      show (0xffffffff : UInt64).toNat = 2^32-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem lowHeader {k : Nat} (lt : n < 2^32) :
    (header n t k).toUInt32.toNat = n := by
  rw [header,lowRc]
  exact Nat.mod_eq_of_lt lt

theorem skip_of_ptr {p : UInt64} (lo : 128 ≤ p.toNat) (al : p.toNat % 8 = 0) :
    skip p = false ∧ avoidReset p = false ∧ boxedTest p = true := by
  have low : p &&& 1 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    change p.toNat % 2 = 0
    omega
  have le : (128 : UInt64) ≤ p := lo
  have ge : ¬ p < 128 := by change ¬ p.toNat < 128; omega
  simp [skip,avoidReset,boxedTest,evalCmp,low,le,ge]

theorem address_ok (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (busy : H.getCell a ≠ .free) :
    skip (ρ a) = false ∧ avoidReset (ρ a) = false ∧ boxedTest (ρ a) = true ∧
    h.maskedOff (ρ a) 0 = (ρ a).toNat := by
  obtain ⟨lo,al,hi⟩ := im.place a busy
  obtain ⟨s,r,b⟩ := skip_of_ptr lo al
  refine ⟨s,r,b,sl.address ?_⟩
  have : 8 ≤ extent (H.getCell a) := by
    cases eq : H.getCell a with
    | free => contradiction
    | _ => simp [extent]; omega
  change (ρ a).toNat + 0 + 8 ≤ u
  omega

theorem readHeader (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live n (.ctor t fs)) :
    rd h (ρ a) = header n t fs.length := by
  have addr := (address_ok im sl (a := a) (by simp [live])).2.2.2
  simp only [rd,ArenaView.readMasked,addr]
  exact (im.ctor live).2.2.2.1

theorem retain_refines (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live n (.ctor t fs)) (room : n+1 < 2^32) (w : ArenaView) :
    ∃ G v, retainObj H (.ptr a) = .ok G ∧
      invoke procDupIdx [ρ a] h w = some (.returned (ρ a) #[v,w] []) ∧ Image G v.bytes u ρ := by
  obtain ⟨pos,lim,width,_⟩ := im.ctor live
  have ptr := (address_ok im sl (a := a) (by simp [live])).1
  have load := readHeader im sl live
  have low := lowHeader (t := t) (k := fs.length) lim
  refine ⟨H.setCell a (.live (n+1) (.ctor t fs)),
    wr h (ρ a) (header (n+1) t fs.length),?_,?_,im.store_rc sl live (by omega) room⟩
  · simp [retainObj,RcHeap.dupVal,live,Nat.ne_of_gt pos]
  · have run := retain_path h w (ρ a) ptr
    rw [load,eq32_iff,eq32_iff,header_inc room width] at run
    apply run
    · apply decide_eq_false
      rw [← UInt32.toNat_inj,low]
      exact Nat.ne_of_gt pos
    · apply decide_eq_false
      rw [← UInt32.toNat_inj,low]
      change n ≠ 4294967295
      omega

theorem release_refines (im : Image H h.bytes u ρ) (sl : Cert.HeapInjection.Slab h u)
    (live : H.getCell a = .live (n+2) (.ctor t fs)) (w : ArenaView) (fuel : Nat) :
    ∃ G v, releaseObj (fuel+1) H (.ptr a) = .ok G ∧
      invoke procDropLazyIdx [ρ a] h w = some (.returned 0 #[v,w] []) ∧ Image G v.bytes u ρ := by
  obtain ⟨_,lim,width,_⟩ := im.ctor live
  have ptr := (address_ok im sl (a := a) (by simp [live])).1
  have load := readHeader im sl live
  have low := lowHeader (t := t) (k := fs.length) lim
  refine ⟨H.setCell a (.live (n+1) (.ctor t fs)),
    wr h (ρ a) (header (n+1) t fs.length),?_,?_,im.store_rc sl live (by omega) (by omega)⟩
  · simp [releaseObj,RcHeap.dropVal,live]
  · have run := dropTrace h w (ρ a)
    rw [load,eq32_iff,eq32_iff] at run
    have sub : header (n+2) t fs.length - 1 = header (n+1) t fs.length := by
      rw [← header_inc lim width,UInt64.add_sub_cancel]
    rw [sub] at run
    refine replay run ⟨ptr,?_,?_,trivial⟩
    · apply decide_eq_false
      rw [← UInt32.toNat_inj,low]
      change n+2 ≠ 0
      omega
    · apply decide_eq_false
      rw [← UInt32.toNat_inj,low]
      change n+2 ≠ 1
      omega

/-- RC zero is an external immortal root or pending garbage. RcHeap faults
on a zero-count live cell, so this case stutters outside the local image. -/
theorem immortal (h w : ArenaView) (p : UInt64) (tag : UInt16) (scan raw : UInt8)
    (ptr : skip p = false) (load : rd h p = packSplitHdr 0 tag scan raw) :
    invoke procDupIdx [p] h w = some (.returned p #[h,w] []) ∧
    invoke procDropLazyIdx [p] h w = some (.returned 0 #[h,w] []) := by
  have e : eq32 (rd h p) 0 = true := by rw [load,eq32_iff,lowRc]; rfl
  exact ⟨replay (dupZero h w p) ⟨ptr,e,trivial⟩, replay (dropZero h w p) ⟨ptr,e,trivial⟩⟩

theorem scalar (H : RcHeap) (h w : ArenaView) (v : UInt64) :
    retainObj H (.scalar v) = .ok H ∧ releaseObj 1 H (.scalar v) = .ok H ∧
    invoke procDupIdx [tagScalar v] h w = some (.returned (tagScalar v) #[h,w] []) ∧
    invoke procDropLazyIdx [tagScalar v] h w = some (.returned 0 #[h,w] []) := by
  have odd : (tagScalar v &&& 1) = 1 := beq_iff_eq.mp (isTaggedScalar_tagScalar v)
  have s : skip (tagScalar v) = true := by
    simp only [skip,odd,evalCmp,Bool.false_eq_true,↓reduceIte]
    split <;> rfl
  exact ⟨rfl,rfl,replay (dupScalar h w _) ⟨s,trivial⟩,replay (dropScalar h w _) ⟨s,trivial⟩⟩

end Sinter.Assurance.Allocator
