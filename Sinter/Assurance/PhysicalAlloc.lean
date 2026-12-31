/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalSteps

/-! A free interval covers every byte of the new object. Publication moves
one root per scanned edge into the incoming count of the corresponding child.
The same rule applies to a fresh index and a detached reuse ticket. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open HeapInjection (Injection storeWords)
variable {h g : RcHeap} {ρ σ : Injection} {w t : World} {v u : ArenaView}
  {p q : UInt64} {b c : LogicalRelation.Block} {a n : Nat} {pl : ObjPayload}

structure Slot (w : World) (p : UInt64) (n : Nat) : Prop where
  lo : 128 ≤ p.toNat
  align : p.toNat % 8 = 0
  fit : p.toNat + n ≤ w.heap.byteLen.toNat
  apart : Disjoint w p.toNat n

theorem Slot.fresh (slot : Slot w p n) (ok : HeapOK w) (width : 8 ≤ n)
    (atQ : w.At q c) : p ≠ q := by
  intro eq
  subst q
  have d := slot.apart _ _ atQ _ (.inl rfl)
  have := (Covers.bounds (.inl rfl) ok atQ).1
  omega

def publish (w : World) (v : ArenaView) (p : UInt64) (b : LogicalRelation.Block) : World :=
  {update w v with
   cells := (p,b)::w.cells
   owners := fun q => if p = q then 1 else w.owners q - b.scan.count q}

theorem at_publish : (publish w v p b).At q c ↔ (q = p ∧ c = b) ∨ w.At q c := by
  simp [World.At,publish]

theorem incoming_publish :
    (publish w v p b).incoming q = b.scan.count q + w.incoming q := by
  simp only [World.incoming,publish,List.flatMap_cons,List.count_append]

structure Edges (w : World) (b : LogicalRelation.Block) : Prop where
  localBlock : b.slot = none
  scan : b.scan.length < 256
  raw : b.raw.length < 256
  targets : ∀ q, q ∈ b.scan → isTaggedScalar q = false → ∃ c, w.At q c
  paid : ∀ q, w.Local q → b.scan.count q ≤ w.owners q

theorem Slot.one (slot : Slot w p n) (ok : HeapOK w) (width : 8 ≤ n)
    (edges : Edges w b) : (publish w v p b).rc p b = 1 := by
  have even : isTaggedScalar p = false := by
    have bit : p &&& 1 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
      have := slot.align
      change p.toNat % 2 = 0
      omega
    rw [isTaggedScalar,bit]; rfl
  have noNew : b.scan.count p = 0 := by
    apply List.count_eq_zero.mpr
    intro mem
    obtain ⟨_,hit⟩ := edges.targets p mem even
    exact slot.fresh ok width hit rfl
  have noOld : w.incoming p = 0 := by
    apply List.count_eq_zero.mpr
    intro mem
    obtain ⟨⟨q,c⟩,atQ,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,hit,_⟩ := ok.edges q c p atQ mem even
    exact slot.fresh ok width hit rfl
  unfold World.rc
  rw [incoming_publish,noNew,noOld,edges.localBlock]
  simp [publish]

theorem Slot.old_rc (slot : Slot w p n) (ok : HeapOK w) (width : 8 ≤ n)
    (edges : Edges w b) (atQ : w.At q c) :
    (publish w v p b).rc q c = w.rc q c := by
  have ne := slot.fresh ok width atQ
  unfold World.rc
  rw [incoming_publish]
  cases loc : c.slot with
  | some => rfl
  | none =>
    have paid := edges.paid q ⟨c,atQ,loc⟩
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,publish,ne]
    omega

theorem Slot.heap (slot : Slot w p n) (ok : HeapOK w) (fits : b.bytes ≤ n)
    (edges : Edges w b) (f : Intact w v) (image : Stored v p (b.words 1)) :
    HeapOK (publish w v p b) ∧ Preserved w.views (publish w v p b).views := by
  have width : 8 ≤ n := by unfold Block.bytes at fits; omega
  have fresh := fun {q c} (atQ : w.At q c) => slot.fresh ok width atQ
  have frame := f.1.replace ok.spatial (by decide) ok.arena
  refine ⟨⟨arena_update ok v,?_,frame.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,frame⟩
  · change ∃ k, v.maskPow2Minus1.toNat = 2^k-1
    rw [f.1.mask]; exact ok.mask
  · intro q owned
    by_cases eq : p = q
    · subst q; exact ⟨b,at_publish.mpr (.inl ⟨rfl,rfl⟩),edges.localBlock⟩
    · simp only [publish,eq,↓reduceIte] at owned
      obtain ⟨c,hc,loc⟩ := ok.roots q (by omega)
      exact ⟨c,at_publish.mpr (.inr hc),loc⟩
  · intro x d e hd he
    rcases at_publish.mp hd with ⟨rfl,rfl⟩ | oldD <;>
      rcases at_publish.mp he with ⟨eq,rfl⟩ | he
    · rfl
    · exact False.elim (fresh he rfl)
    · exact False.elim (fresh oldD eq.symm)
    · exact ok.unique _ _ _ oldD he
  · apply List.nodup_cons.mpr
    refine ⟨?_,ok.nodup⟩
    intro mem
    obtain ⟨⟨q,c⟩,hit,e⟩ := List.mem_map.mp mem
    exact fresh (q := q) (c := c) hit e.symm
  · intro x d y e hx hy ne
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | oldX <;>
      rcases at_publish.mp hy with ⟨eq,rfl⟩ | hy
    · exact False.elim (ne eq.symm)
    · have := slot.apart _ _ hy _ (.inl rfl); omega
    · subst y; have := slot.apart _ _ oldX _ (.inl rfl); omega
    · exact ok.sep _ _ _ _ oldX hy ne
  · intro x d hx
    simp only [publish,update,f.1.len]
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · exact ⟨slot.lo,slot.align,Nat.le_trans (Nat.add_le_add_left fits _) slot.fit,edges.scan,edges.raw⟩
    · exact ok.bounds _ _ hx
  · intro x d hx loc
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · rw [slot.one ok width edges]; decide
    · rw [slot.old_rc ok width edges hx]; exact ok.count _ _ hx loc
  · intro x d hx
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · rw [slot.one ok width edges]; exact image
    · rw [slot.old_rc ok width edges hx]
      apply (f.2 _ _ hx _ (.inl rfl)).stored f.1 (Nat.le_refl _) _
        (Nat.le_trans (ok.bounds _ _ hx).2.2.1 (capacity ok)) (ok.image _ _ hx)
      simp [Block.bytes,Block.words,Nat.add_comm]
  · intro x d y hx mem even
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · obtain ⟨e,he⟩ := edges.targets _ mem even
      exact ⟨e,at_publish.mpr (.inr he),fun _ sl => by rw [edges.localBlock] at sl; contradiction⟩
    · obtain ⟨e,he,shared⟩ := ok.edges _ _ _ hx mem even
      exact ⟨e,at_publish.mpr (.inr he),shared⟩
  · intro x d i hx sl
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · rw [edges.localBlock] at sl; contradiction
    · exact ok.shared _ _ _ hx sl
  · intro x d y e i hx hy sx sy
    rcases at_publish.mp hx with ⟨rfl,rfl⟩ | hx
    · rw [edges.localBlock] at sx; contradiction
    rcases at_publish.mp hy with ⟨rfl,rfl⟩ | hy
    · rw [edges.localBlock] at sy; contradiction
    exact ok.slots _ _ _ _ _ hx hy sx sy

structure Insert (h g : RcHeap) (ρ σ : Injection) (a : Nat) (p : UInt64) (pl : ObjPayload) : Prop where
  new : g.getCell a = .live 1 pl
  atNew : σ a = p
  prior : ∀ i, a ≠ i → g.getCell i = h.getCell i
  addr : ∀ i, a ≠ i → σ i = ρ i
  unused : ∀ i, a ≠ i → h.getCell i ≠ .free → p ≠ ρ i
  edges : ∀ i k d, h.getCell i = .live k d → ∀ j, RcVal.ptr j ∈ d.childVals → σ j = ρ j

theorem Slot.physical (slot : Slot w p n) (im : Physical h ρ w) (fits : b.bytes ≤ n)
    (edges : Edges w b) (f : Intact w v) (image : Stored v p (b.words 1))
    (ins : Insert h g ρ σ a p pl) (pay : Payload (publish w v p b) p σ b pl) :
    Physical g σ (publish w v p b) ∧ Preserved w.views (publish w v p b).views := by
  obtain ⟨ok,frame⟩ := slot.heap im.valid fits edges f image
  have width : 8 ≤ n := by unfold Block.bytes at fits; omega
  refine ⟨⟨ok,?_,?_⟩,frame⟩
  · intro i j hi hj eq
    by_cases li : a = i
    · subst i
      by_cases lj : a = j
      · exact lj
      · rw [ins.prior _ lj] at hj
        rw [ins.atNew,ins.addr _ lj] at eq
        exact False.elim (ins.unused j lj hj eq)
    rw [ins.prior _ li] at hi
    rw [ins.addr _ li] at eq
    by_cases lj : a = j
    · subst j
      rw [ins.atNew] at eq
      exact False.elim (ins.unused i li hi eq.symm)
    rw [ins.prior _ lj] at hj
    rw [ins.addr _ lj] at eq
    exact im.distinct _ _ hi hj eq
  · intro i k d hd
    by_cases eq : a = i
    · subst i; rw [ins.new] at hd; cases hd
      rw [ins.atNew]
      exact ⟨b,at_publish.mpr (.inl ⟨rfl,rfl⟩),slot.one im.valid width edges,pay⟩
    rw [ins.prior _ eq] at hd
    rw [ins.addr _ eq]
    obtain ⟨c,hc,rc,old⟩ := im.cells _ _ _ hd
    refine ⟨c,at_publish.mpr (.inr hc),(slot.old_rc im.valid width edges hc).trans rc,?_⟩
    have body : BodyFrame w (publish w v p b) (ρ i) c := by
      refine ⟨f.1,fun _ _ hit _ _ _ => at_publish.mpr (.inr hit),
        fun hi cov j lo => f.2 _ _ hc hi cov j (by omega),?_⟩
      intro hi cov q e hq lt
      rcases at_publish.mp hq with ⟨rfl,rfl⟩ | hq
      · have := slot.apart _ _ hc hi cov
        rw [UInt64.lt_iff_toNat_lt] at lt
        omega
      · exact (cov.bounds im.valid hc).2.2 _ _ hq lt
    exact body.payload im.valid (ins.edges _ _ _ hd) old

/-- The fresh index must also avoid reuse tickets. Physical.distinct
counts holes even though they have no live block in the world. -/
structure Fresh (h : RcHeap) (ρ : Injection) (p : UInt64) : Prop where
  unused : ∀ i, h.getCell i ≠ .free → p ≠ ρ i
  closed : ∀ i k d, h.getCell i = .live k d → ∀ j, RcVal.ptr j ∈ d.childVals → j < h.cells.size

theorem Fresh.insert (fr : Fresh h ρ p) (pl : ObjPayload) :
    Insert h (h.allocFresh pl).2 ρ (HeapInjection.extend ρ h p.toNat) h.cells.size p pl := by
  refine ⟨getCell_allocFresh_self ..,by simp [HeapInjection.extend],
    fun _ ne => getCell_allocFresh_ne _ _ ne.symm,fun _ ne => ite_eq_right ne.symm,
    fun i _ => fr.unused i,?_⟩
  intro i k d hd j mem
  exact ite_eq_right (Nat.ne_of_lt (fr.closed _ _ _ hd j mem))

end Sinter.Assurance.HeapSim
