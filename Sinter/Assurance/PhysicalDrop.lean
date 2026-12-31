/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalLease

/-! Removing the last local reference leaves a queue entry and a detached
record. The record's fixed outgoing edges become pending roots. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open HeapInjection (Injection)
open Allocator (wr rd depth domainRow pendingHeap pendingWork dead)
open scoped Classical
variable {h : RcHeap} {ρ : Injection} {w : World} {v u : ArenaView}
  {p : UInt64} {b : LogicalRelation.Block} {a : Nat} {pl : ObjPayload}

/-- Transfer only local edges. A tagged immediate or a collector-owned
block has no entry in the local ownership ledger. -/
noncomputable def remove (w : World) (p : UInt64) (b : LogicalRelation.Block) : World :=
  {w with
    cells := w.cells.erase (p,b)
    owners := fun q => if q ≠ p ∧ w.Local q then w.owners q + b.scan.count q else 0}

theorem remove_cell (ok : HeapOK w) (atP : w.At p b) :
    ∀ q c, (remove w p b).At q c ↔ w.At q c ∧ q ≠ p := by
  have perm := List.perm_cons_erase (show (p,b) ∈ w.cells from atP)
  have nd := (perm.map Prod.fst).nodup_iff.mp ok.nodup
  intro q c
  constructor
  · intro mem
    refine ⟨perm.mem_iff.mpr (List.mem_cons_of_mem _ mem),?_⟩
    intro e; subst q
    exact (List.nodup_cons.mp nd).1 (List.mem_map.mpr ⟨(p,c),mem,rfl⟩)
  · rintro ⟨hit,ne⟩
    rcases List.mem_cons.mp (perm.mem_iff.mp hit) with eq | mem
    · exact False.elim (ne (congrArg Prod.fst eq))
    · exact mem

theorem incoming_perm {xs ys : List (UInt64 × LogicalRelation.Block)}
    (perm : xs.Perm ys) (q : UInt64) :
    (xs.flatMap fun x => x.2.scan).count q = (ys.flatMap fun x => x.2.scan).count q := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons,List.count_append,ih]
  | swap => simp only [List.flatMap_cons,List.count_append]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem remove_rc (ok : HeapOK w) (atP : w.At p b) {q c} (hit : (remove w p b).At q c) :
    (remove w p b).rc q c = w.rc q c := by
  obtain ⟨atQ,ne⟩ := (remove_cell ok atP _ _).mp hit
  have perm := List.perm_cons_erase (show (p,b) ∈ w.cells from atP)
  have sum : w.incoming q = b.scan.count q + (remove w p b).incoming q := by
    have eq := incoming_perm perm q
    rw [List.flatMap_cons,List.count_append] at eq
    exact eq
  unfold World.rc
  cases loc : c.slot with
  | some => rfl
  | none =>
    have hs : q ≠ p ∧ w.Local q := ⟨ne,c,atQ,loc⟩
    rw [sum]
    have owners : (remove w p b).owners q = w.owners q + b.scan.count q := ite_eq_left hs
    rw [owners,Nat.add_assoc]

theorem remove_heap (ok : HeapOK w) (atP : w.At p b) (zero : w.incoming p = 0) :
    HeapOK (remove w p b) := by
  have mem := remove_cell ok atP
  have perm := List.perm_cons_erase (show (p,b) ∈ w.cells from atP)
  have old {x d} (hx : (remove w p b).At x d) := ((mem _ _).mp hx).1
  refine ⟨ok.arena,ok.mask,ok.spatial,?_,fun _ _ _ hx hy => ok.unique _ _ _ (old hx) (old hy),
    (List.nodup_cons.mp ((perm.map Prod.fst).nodup_iff.mp ok.nodup)).2,
    fun _ _ _ _ hx hy => ok.sep _ _ _ _ (old hx) (old hy),
    fun _ _ hx => ok.bounds _ _ (old hx),?_,?_,?_,
    fun _ _ _ hx => ok.shared _ _ _ (old hx),
    fun _ _ _ _ _ hx hy => ok.slots _ _ _ _ _ (old hx) (old hy)⟩
  · intro q pos
    simp only [remove] at pos
    split at pos
    · rename_i yes
      obtain ⟨ne,c,hc,loc⟩ := yes
      exact ⟨c,(mem _ _).mpr ⟨hc,ne⟩,loc⟩
    · contradiction
  · intro q c hc loc
    rw [remove_rc ok atP hc]
    exact ok.count _ _ (old hc) loc
  · intro q c hc
    rw [remove_rc ok atP hc]
    exact ok.image _ _ (old hc)
  · intro q c x hc edge even
    obtain ⟨d,hd,shared⟩ := ok.edges _ _ _ (old hc) edge even
    refine ⟨d,(mem _ _).mpr ⟨hd,?_⟩,shared⟩
    intro e; subst x
    exact List.count_eq_zero.mp zero (List.mem_flatMap.mpr ⟨(q,c),old hc,edge⟩)

theorem remove_physical (im : Physical h ρ w) (live : h.getCell a = .live 1 pl)
    (atP : w.At (ρ a) b) (owned : 0 < w.owners (ρ a))
    (nonbox : b.scan = [] → ∀ x, b.raw ≠ [x]) :
    Physical (dead h a) ρ (remove w (ρ a) b) := by
  have ok := im.valid
  obtain ⟨c,hc,rc,_⟩ := im.cells _ _ _ live
  cases ok.unique _ _ _ atP hc
  have zero : w.incoming (ρ a) = 0 := by
    unfold World.rc at rc
    split at rc <;> omega
  have keep (i) (hi : (dead h a).getCell i ≠ .free) :
      a ≠ i ∧ (dead h a).getCell i = h.getCell i := by
    by_cases e : a = i
    · subst i; exact False.elim (hi (getCell_setCell_self h (live_implies_lt_size h live) _))
    exact ⟨e,getCell_setCell_ne h e _⟩
  have busy (i) (hi : (dead h a).getCell i ≠ .free) : h.getCell i ≠ .free :=
    fun free => hi ((keep i hi).2.trans free)
  refine ⟨remove_heap ok atP zero,fun i j hi hj => im.distinct _ _ (busy i hi) (busy j hj),?_⟩
  intro i k d hd
  have alive : (dead h a).getCell i ≠ .free := by simp [hd]
  have ne : ρ i ≠ ρ a := fun clash => (keep _ alive).1
    (im.distinct _ _ (by simp [live]) (busy _ alive) clash.symm)
  rw [(keep _ alive).2] at hd
  obtain ⟨e,he,count,pay⟩ := im.cells _ _ _ hd
  have hit := (remove_cell ok atP _ _).mpr ⟨he,ne⟩
  refine ⟨e,hit,(remove_rc ok atP hit).trans count,?_⟩
  have frame : BodyFrame w (remove w (ρ a) b) (ρ i) e := by
    refine ⟨.refl _,?_,fun _ _ _ _ _ => rfl,?_⟩
    · intro q c hq sc x raw
      apply (remove_cell ok atP _ _).mpr
      refine ⟨hq,?_⟩
      intro eq; subst q
      cases ok.unique _ _ _ atP hq
      exact nonbox sc x raw
    · intro hi cov q c hq
      exact (cov.bounds ok he).2.2 q c ((remove_cell ok atP _ _).mp hq).1
  exact frame.payload ok (fun _ _ => rfl) pay

def work (w : World) (u : ArenaView) : World := {w with views := w.views.set! 1 u}

theorem work_frame (im : Physical h ρ w) (atU : w.views[1]? = some u) (sh : Shape u v) :
    Physical h ρ (work w v) ∧ Preserved w.views (work w v).views := by
  have ok := im.valid
  have frame := sh.replace ok.spatial (by decide) atU
  refine ⟨⟨⟨?_,ok.mask,frame.1,ok.roots,ok.unique,ok.nodup,ok.sep,ok.bounds,ok.count,
    ok.image,ok.edges,ok.shared,ok.slots⟩,im.distinct,?_⟩,frame⟩
  · change (w.views.setIfInBounds 1 v)[0]? = _
    rw [Array.getElem?_setIfInBounds_ne (by decide : 1 ≠ 0)]; exact ok.arena
  · intro i k d hd
    obtain ⟨c,hc,rc,pay⟩ := im.cells _ _ _ hd
    have body : BodyFrame w (work w v) (ρ i) c :=
      ⟨.refl _,fun _ _ hit _ _ _ => hit,fun _ _ _ _ _ => rfl,
       fun _ cov => (cov.bounds ok hc).2.2⟩
    exact ⟨c,hc,rc,body.payload ok (fun _ _ => rfl) pay⟩

theorem enqueue (im : Physical h ρ w) (live : h.getCell a = .live 1 pl)
    (atP : w.At (ρ a) b) (owned : 0 < w.owners (ρ a))
    (nonbox : b.scan = [] → ∀ x, b.raw ≠ [x])
    (buffers : ∀ q c s, w.At q c → Dynamic c s → c.fields = [] → ∃ n, Buffer w q c n s)
    (atU : w.views[1]? = some u) (sl : HeapInjection.Slab u u.byteLen.toNat)
    (bounded : (depth w.heap u).toNat < 2^32)
    (space : ((depth w.heap u).toNat + 7)*8 ≤ u.byteLen.toNat) (row : domainRow u = 0) :
    let p := ρ a
    let v := pendingHeap w.heap u p
    let z := pendingWork w.heap u p
    let t := work (update (remove w p b) v) z
    Allocator.invoke procDropLazyIdx [p] w.heap u = some (.returned 1 #[v,z] []) ∧
    Physical (dead h a) ρ t ∧ Preserved w.views t.views ∧
    baReadU64LE v.bytes 16 = depth w.heap u + 1 ∧
    baReadU64LE z.bytes ((depth w.heap u).toNat*8+48) = p ∧
    ∀ fuel, RcHeap.dropVal (fuel+1) h (.ptr a) = RcHeap.dropVals fuel (dead h a) pl.childVals := by
  have ok := im.valid
  obtain ⟨c,hc,rc,_⟩ := im.cells _ _ _ live
  cases ok.unique _ _ _ atP hc
  obtain ⟨lo,al,fit,_⟩ := ok.bounds _ _ atP
  have read := header_read ok atP
  rw [rc] at read
  have off := unmasked ok (p := ρ a) (by unfold Block.bytes at fit; omega)
  have head : w.heap.maskedOff (domainRow u) offWorkHead = 16 := by
    rw [row]
    have slab : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
      ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
    exact slab.address (x := 0) (d := offWorkHead) (by change 0+16+8 ≤ _; omega)
  have parent := remove_physical im live atP owned nonbox
  have f : Intact (remove w (ρ a) b) (pendingHeap w.heap u (ρ a)) := by
    unfold pendingHeap
    refine ((Intact.refl _).write _ _ _ ?_).write _ _ _ ?_
    · intro q d hq hi cov
      obtain ⟨atQ,ne⟩ := (remove_cell ok atP _ _).mp hq
      change w.heap.maskedOff (ρ a) 0 + 8 ≤ _ ∨ _ ≤ w.heap.maskedOff (ρ a) 0
      rw [off]
      rcases Nat.lt_or_gt_of_ne (mt UInt64.toNat_inj.mp ne) with lt | lt
      · right
        rcases cov with rfl | ⟨n,s,dyn,buf,rfl⟩
        · exact (Covers.bounds (.inl rfl) ok atQ).2.2 _ _ atP lt
        · obtain ⟨_,original⟩ := buffers q d s atQ dyn buf.1
          exact original.2.2.2.2 _ _ atP lt
      · left; have := (Covers.bounds (.inl rfl) ok atP).2.2 _ _ atQ lt
        unfold Block.bytes at this; omega
    · intro q d hq hi cov
      change w.heap.maskedOff (domainRow u) offWorkHead + 8 ≤ _ ∨ _ ≤ w.heap.maskedOff (domainRow u) offWorkHead
      rw [head]; left; have := (parent.valid.bounds _ _ hq).1; omega
  obtain ⟨post,frame⟩ := f.physical parent
  have workAt : (update (remove w (ρ a) b) (pendingHeap w.heap u (ρ a))).views[1]? = some u := by
    change (w.views.setIfInBounds 0 _)[1]? = _
    rw [Array.getElem?_setIfInBounds_ne (by decide : 0 ≠ 1)]; exact atU
  obtain ⟨done,pres⟩ := work_frame post workAt (v := pendingWork w.heap u (ρ a)) (.write ..)
  refine ⟨Allocator.replay (Allocator.lastTrace ..) ⟨(Allocator.skip_of_ptr lo al).1,?_,?_,
    (Allocator.space_iff bounded).mpr space,trivial⟩,done,frame.trans pres,?_,
    (Allocator.top_word sl space _).1,?_⟩
  · rw [read,Allocator.eq32_iff,hdr,Allocator.lowRc]; rfl
  · rw [read,Allocator.eq32_iff,hdr,Allocator.lowRc]; rfl
  · have cap := capacity ok
    change baReadU64LE (baWriteU64LE _ (w.heap.maskedOff (domainRow u) offWorkHead) _) 16 = _
    rw [head,baReadU64LE_write_self]
    simp only [wr,ArenaView.writeMasked,baWriteU64LE_size]; omega
  · intro fuel; simp [RcHeap.dropVal,RcHeap.dropVals,live,dead]

end Sinter.Assurance.HeapSim
