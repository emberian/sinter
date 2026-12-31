/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalReserve

/-! A flat allocation reserves words, then the caller installs the stride
and restores the logical capacity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace Sinter.Assurance.HeapSim.Flat
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (wr rd segment domainRow installed)
open HeapInjection (Injection)
variable {w : World} {v u : ArenaView} {p cap : UInt64} {k : Nat}
  {h : RcHeap} {ρ : Injection}

def block (k : Nat) : LogicalRelation.Block :=
  {tag := rawArrayObjTag, scan := [], raw := [], stride := k.toUInt8}

theorem header (k : Nat) : hdr (block k) 1 = rawArrayHeader k := by
  have eq : (block k).headerRaw = k.toUInt8 := by
    simp [Block.headerRaw,block]
    exact Eq.symm
  rw [hdr,eq]
  rfl

theorem layout (k : Nat) :
    let x := rawArrayHeader k
    unpackObjTag x ≠ arrayObjTag ∧ unpackObjTag x ≠ byteArrayTag ∧
    unpackObjNumScanFields x = 0 ∧ unpackObjNumRawWords x = k.toUInt8 := by
  obtain ⟨_,tag,scan,raw,_⟩ := unpack_packSplitObjHdr 1 rawArrayObjTag 0 k.toUInt8
  dsimp only [rawArrayHeader]
  rw [tag,scan,raw]
  exact ⟨by decide,by decide,rfl,rfl⟩

def count (k : Nat) (cap : UInt64) := if k = 1 then cap else cap * k.toUInt64

def finish (k : Nat) (cap p : UInt64) (v : ArenaView) :=
  let b := wr v p (rawArrayHeader k)
  if k = 1 then b else wr b p cap 16

def span (k : Nat) (cap : UInt64) := 24 + cap.toNat * (k*8)

/-- The actual post-state of mach_array_alloc is overwritten by the
caller. No assumption about the contents of the new slot is needed. -/
theorem publish_empty (im : Physical h ρ w) (width : 1 ≤ k ∧ k ≤ 8)
    (slot : Slot w p (span k cap)) (fr : Fresh h ρ p)
    (head : Reserve.Header w p v arrayObjTag (count k cap)) :
    let t := publish w (finish k cap p v) p (block k)
    Physical (h.allocFresh (.array [])).2 (HeapInjection.extend ρ h p.toNat) t ∧
      Preserved w.views t.views := by
  let z := finish k cap p v
  let t := publish w z p (block k)
  have len : 24 ≤ span k cap := Nat.le_add_right ..
  obtain ⟨f,hdrRead,other⟩ :=
    Reserve.local_store im.valid slot len head.frame (rawArrayHeader k) 0 (by decide)
  have size := (other 8 (by decide)).trans head.empty
  have writes : Intact w z ∧ baReadU64LE z.bytes p.toNat = rawArrayHeader k ∧
      baReadU64LE z.bytes (p.toNat+8) = 0 ∧ baReadU64LE z.bytes (p.toNat+16) = cap := by
    by_cases hk : k = 1
    · subst k
      exact ⟨f,hdrRead,size,(other 16 (by decide)).trans head.space⟩
    · simp only [z,finish,hk,↓reduceIte]
      obtain ⟨g,capRead,keep⟩ := Reserve.local_store im.valid slot len f cap 16 (by decide)
      exact ⟨g,(keep 0 (by decide)).trans hdrRead,(keep 8 (by decide)).trans size,capRead⟩
  obtain ⟨intact,first,zero,space⟩ := writes
  have fit := slot.fit
  have edges : Edges w (block k) :=
    ⟨rfl,by change 0 < 256; decide,by change 0 < 256; decide,
      fun _ mem => False.elim (by change _ ∈ ([] : AbiWords) at mem; simp at mem),fun _ _ => Nat.zero_le _⟩
  have img : Stored z p ((block k).words 1) := by
    apply stored_of_reads
    · change p.toNat + 8*1 ≤ _
      rw [intact.1.size]
      have := capacity im.valid; omega
    intro i y eq
    cases i with
    | zero =>
      cases eq
      exact first.trans (header k).symm
    | succ i => change ([] : AbiWords)[i]? = some y at eq; simp at eq
  have buf : Buffer t p (block k) 0 (k*8) := by
    unfold Buffer
    rw [show t.heap = z from rfl,zero,space,intact.1.len]
    refine ⟨rfl,rfl,Nat.zero_le _,by unfold span at fit; omega,?_⟩
    intro q c hq lt
    rw [UInt64.lt_iff_toNat_lt] at lt
    rcases at_publish.mp hq with ⟨rfl,_⟩ | hq
    · omega
    · have dis := slot.apart _ _ hq _ (.inl rfl)
      unfold span at dis; omega
  refine slot.physical im (by change 8 ≤ _; omega) edges intact img (fr.insert _) ?_
  exact .inr (.inr ⟨rfl,k,rfl,rfl,width.1,width.2,by simp,buf,fun i y e => by simp at e⟩)

def pointer (v u : ArenaView) (k : Nat) (cap : UInt64) :=
  Reserve.pointer v u .array (count k cap)

def output (v u : ArenaView) (k : Nat) (cap : UInt64) :=
  let n := count k cap
  let p := pointer v u k cap
  finish k cap p (Reserve.init (Reserve.base v u .array n) p n)

theorem allocate (im : Physical h ρ w) (width : 1 ≤ k ∧ k ≤ 8)
    (bits : Control w (segment w.heap u (Reserve.request .array (count k cap))) offLease)
    (allocs : Control w (domainRow u) offAllocCount)
    (slot : Slot w (pointer w.heap u k cap) (span k cap))
    (fr : Fresh h ρ (pointer w.heap u k cap)) :
    let p := pointer w.heap u k cap
    let t := publish w (output w.heap u k cap) p (block k)
    Physical (h.allocFresh (.array [])).2 (HeapInjection.extend ρ h p.toNat) t ∧
      Preserved w.views t.views := by
  let n := count k cap
  let l := Reserve.request .array n
  have len : 24 ≤ span k cap := Nat.le_add_right ..
  have f : Intact w (Reserve.base w.heap u .array n) := by
    have pop : Intact w (Allocator.popped w.heap u l) := (Intact.refl w).write _ _ _ bits
    exact (Reserve.local_store im.valid slot len (pop.write _ _ _ allocs)
      (installed arrayObjTag.toUInt64 l) 0 (by decide)).1
  exact publish_empty im width slot fr (Reserve.initialized im.valid slot len f .array n)

end Sinter.Assurance.HeapSim.Flat
