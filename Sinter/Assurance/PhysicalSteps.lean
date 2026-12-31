/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalHeap

/-! Ownership changes on live records. A counted write changes one header.
On the last release the worklist takes ownership of the scanned children. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open HeapInjection (Injection)
open Allocator (wr rd)
variable {h g : RcHeap} {ρ : Injection} {w t : World} {v u : ArenaView}
  {p q : UInt64} {b c : LogicalRelation.Block} {a n : Nat} {pl : ObjPayload}

def hdr (b : LogicalRelation.Block) (n : Nat) :=
  packSplitObjHdr n.toUInt32 b.tag b.scan.length.toUInt8 b.raw.length.toUInt8

theorem header_read (ok : HeapOK w) (atP : w.At p b) :
    rd w.heap p = hdr b (w.rc p b) := by
  have bound := (ok.bounds _ _ atP).2.2.1
  unfold Block.bytes at bound
  simp only [rd,ArenaView.readMasked,unmasked ok (p := p) (by omega)]
  exact (ok.image _ _ atP 0 _ rfl).1

theorem header_add (b : LogicalRelation.Block) (room : n+1 < 2^32) :
    hdr b n + 1 = hdr b (n+1) := by
  have form (k : Nat) (hk : k < 2^32) :
      (hdr b k).toNat = k + b.tag.toNat * 2^32 +
        (packCounts b.scan.length.toUInt8 b.raw.length.toUInt8).toNat * 2^48 := by
    let layout := packCounts b.scan.length.toUInt8 b.raw.length.toUInt8
    have lim := layout.toNat_lt
    have tag := b.tag.toNat_lt
    change (packObjHdr k.toUInt32 b.tag layout).toNat = k + _ + layout.toNat * _
    unfold packObjHdr
    simp only [UInt64.toNat_or,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,
      UInt32.toNat_toUInt64,UInt16.toNat_toUInt64]
    rw [show (32 : UInt64).toNat % 64 = 32 from rfl,show (48 : UInt64).toNat % 64 = 48 from rfl,
      show k.toUInt32.toNat = k from Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (by omega : b.tag.toNat * 2^32 < 2^64),
      Nat.mod_eq_of_lt (by omega : layout.toNat * 2^48 < 2^64)]
    rw [Nat.or_comm k,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt hk,
      Nat.shiftLeft_eq,Nat.or_comm,← Nat.shiftLeft_eq layout.toNat,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
    omega
  have eq := form (n+1) room
  have lim := (hdr b (n+1)).toNat_lt
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,form n (by omega),show (1 : UInt64).toNat = 1 from rfl]
  omega

theorem separate (ok : HeapOK w) (atP : w.At p b) (atQ : w.At q c)
    (ne : p ≠ q) {hi} (cov : Covers w q c hi) :
    p.toNat + b.bytes ≤ q.toNat ∨ hi ≤ p.toNat := by
  have diff := mt UInt64.toNat_inj.mp ne
  rcases Nat.lt_or_gt_of_ne diff with lt | lt
  · exact .inl (((Covers.bounds (.inl rfl) ok atP).2.2 _ _ atQ lt))
  · exact .inr ((cov.bounds ok atQ).2.2 _ _ atP lt)

theorem reframe (ok : HeapOK w) (sh : Shape w.heap v) {owners : Shares}
    (roots : ∀ x, 0 < owners x → w.Local x)
    (counts : ∀ x d, w.At x d → d.slot = none →
      0 < owners x + w.incoming x ∧ owners x + w.incoming x < 2^32)
    (img : ∀ x d, w.At x d → Stored v x (d.words (({w with owners}).rc x d))) :
    HeapOK {update w v with owners} ∧ Preserved w.views (update w v).views := by
  have frame := sh.replace ok.spatial (by decide) ok.arena
  refine ⟨⟨arena_update ok v,by rw [show (update w v).heap = v from rfl,sh.mask]; exact ok.mask,
    frame.1,roots,ok.unique,ok.nodup,ok.sep,?_,?_,img,ok.edges,ok.shared,ok.slots⟩,frame⟩
  · intro x d hd
    simpa only [update,sh.len] using ok.bounds _ _ hd
  · intro x d hd loc
    simp only [World.rc,loc,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    exact counts x d hd loc

def Disjoint (w : World) (off size : Nat) :=
  ∀ q c, w.At q c → ∀ hi, Covers w q c hi → off+size ≤ q.toNat ∨ hi ≤ off

def Intact (w : World) (v : ArenaView) :=
  Shape w.heap v ∧ ∀ q c, w.At q c → ∀ hi, Covers w q c hi → Same w.heap v q.toNat hi

theorem Intact.refl (w : World) : Intact w w.heap := ⟨.refl _,fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Intact.write (f : Intact w v) (x y : UInt64) (d : UInt32)
    (apart : Disjoint w (w.heap.maskedOff x d) 8) : Intact w (wr v x y d) := by
  refine ⟨f.1.trans (.write ..),?_⟩
  intro q c atQ hi cov
  apply (f.2 q c atQ hi cov).trans
  intro i lo lt
  have dis := apart q c atQ hi cov
  apply baWriteU64LE_get!_out
  rw [ArenaView.maskedOff,f.1.mask]
  unfold ArenaView.maskedOff at dis
  omega

theorem Intact.physical (f : Intact w v) (im : Physical h ρ w) :
    Physical h ρ (update w v) ∧ Preserved w.views (update w v).views := by
  have ok := im.valid
  have counts (x d) (hd : w.At x d) (loc : d.slot = none) :
      0 < w.owners x + w.incoming x ∧ w.owners x + w.incoming x < 2^32 := by
    simpa [World.rc,loc] using ok.count _ _ hd loc
  have image (x d) (hd : w.At x d) : Stored v x (d.words (w.rc x d)) := by
    have fit := (ok.bounds _ _ hd).2.2.1
    apply (f.2 _ _ hd _ (.inl rfl)).stored f.1 (Nat.le_refl _) _
      (Nat.le_trans fit (capacity ok)) (ok.image _ _ hd)
    simp [Block.bytes,Block.words,Nat.add_comm]
  obtain ⟨post,frame⟩ := reframe ok f.1 ok.roots counts image
  refine ⟨⟨post,im.distinct,?_⟩,frame⟩
  intro i k d live
  obtain ⟨c,hc,rc,pl⟩ := im.cells _ _ _ live
  have body : BodyFrame w (update w v) (ρ i) c :=
    ⟨f.1,fun _ _ a _ _ _ => a,fun hi cov j lo => f.2 _ _ hc hi cov j (by omega),
     fun _ cov => (cov.bounds ok hc).2.2⟩
  exact ⟨c,hc,rc,body.payload ok (fun _ _ => rfl) pl⟩

def recount (w : World) (p : UInt64) (b : LogicalRelation.Block) (m : Nat) : World :=
  {update w (wr w.heap p (hdr b m)) with
   owners := fun q => if p = q then m - w.incoming q else w.owners q}

/-- The ledger can only release a root, never an incoming edge. -/
theorem recount_physical (im : Physical h ρ w) (live : h.getCell a = .live n pl)
    (atP : w.At (ρ a) b) (loc : b.slot = none) {m : Nat}
    (pos : 0 < m) (room : m < 2^32) (paid : w.incoming (ρ a) ≤ m) :
    Physical (h.setCell a (.live m pl)) ρ (recount w (ρ a) b m) ∧
    Preserved w.views (recount w (ρ a) b m).views := by
  let x := ρ a
  let v := wr w.heap x (hdr b m)
  let t := recount w x b m
  have sh : Shape w.heap v := .write ..
  have ok := im.valid
  have roots (q) (hq : 0 < t.owners q) : w.Local q := by
    by_cases e : x = q
    · subst q; exact ⟨b,atP,loc⟩
    · exact ok.roots q (by simpa [t,recount,e] using hq)
  have now : t.rc x b = m := by
    change (if b.slot.isSome then 0 else (if x = x then m - w.incoming x else _) + w.incoming x) = _
    simp [loc,Nat.sub_add_cancel (show w.incoming x ≤ m from paid)]
  have other (q c) (ne : x ≠ q) : t.rc q c = w.rc q c := by
    simp [t,recount,World.rc,World.incoming,update,ne]
  have lim := (ok.bounds _ _ atP).2.2.1
  have size : x.toNat+b.bytes ≤ w.heap.bytes.size := Nat.le_trans lim (capacity ok)
  have off : w.heap.maskedOff x 0 = x.toNat :=
    unmasked ok (by unfold Block.bytes at lim; unfold x; omega)
  have intact (q c) (hq : w.At q c) (hi) (cov : Covers w q c hi) :
      Same w.heap v (q.toNat+8) hi := by
    intro i lo lt
    apply baWriteU64LE_get!_out
    rw [off]
    by_cases e : x = q
    · subst q; omega
    · have dis := separate ok atP hq e cov
      change x.toNat + b.bytes ≤ _ ∨ _ ≤ x.toNat at dis
      unfold Block.bytes at dis
      omega
  have counts (q c) (hq : w.At q c) (localC : c.slot = none) :
      0 < t.owners q + w.incoming q ∧ t.owners q + w.incoming q < 2^32 := by
    change 0 < t.owners q + t.incoming q ∧ t.owners q + t.incoming q < 2^32
    rw [← show t.rc q c = t.owners q + t.incoming q by simp [World.rc,localC]]
    by_cases e : x = q
    · subst q; cases ok.unique _ _ _ atP hq; rw [now]; exact ⟨pos,room⟩
    · rw [other q c e]; exact ok.count _ _ hq localC
  have img (q c) (hq : w.At q c) : Stored v q (c.words (t.rc q c)) := by
    have fit := Nat.le_trans (ok.bounds _ _ hq).2.2.1 (capacity ok)
    apply stored_of_reads
    · rw [sh.size]; simpa [Block.words,Block.bytes,Nat.add_comm] using fit
    intro i y hy
    by_cases e : x = q
    · subst q; cases ok.unique _ _ _ atP hq
      rw [now] at hy
      cases i with
      | zero =>
        cases hy
        simp only [v,wr,ArenaView.writeMasked,off,Nat.mul_zero,Nat.add_zero]
        exact baReadU64LE_write_self _ _ _ (by unfold Block.bytes at size; omega)
      | succ i =>
        have hi := (List.getElem?_eq_some_iff.mp hy).choose
        simp only [Block.words,List.length_cons] at hi
        rw [(intact x b atP _ (.inl rfl)).read sh (by omega) (by unfold Block.bytes; omega)]
        exact (ok.image _ _ atP (i+1) y hy).1
    · rw [other q c e] at hy
      have hi := (List.getElem?_eq_some_iff.mp hy).choose
      simp only [Block.words,List.length_cons] at hi
      have dis := separate ok atP hq e (.inl rfl)
      change x.toNat+b.bytes ≤ _ ∨ _ ≤ x.toNat at dis
      unfold Block.bytes at dis
      simp only [v,wr,ArenaView.writeMasked,off]
      rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]
      exact (ok.image _ _ hq i y hy).1
  obtain ⟨post,frame⟩ := reframe ok sh roots counts img
  have busy (i) (hi : (h.setCell a (.live m pl)).getCell i ≠ .free) : h.getCell i ≠ .free := by
    by_cases eq : a = i
    · subst i; simp [live]
    · rwa [getCell_setCell_ne _ eq] at hi
  refine ⟨⟨post,fun i j s r => im.distinct i j (busy i s) (busy j r),?_⟩,frame⟩
  have body (q c) (hq : w.At q c) : BodyFrame w t q c :=
    ⟨sh,fun _ _ s _ _ _ => s,intact q c hq,fun _ cov => (cov.bounds ok hq).2.2⟩
  intro i k d e
  by_cases eq : a = i
  · subst i
    rw [getCell_setCell_self h (live_implies_lt_size h live)] at e
    cases e
    obtain ⟨c,hc,_,pay⟩ := im.cells _ _ _ live
    cases ok.unique _ _ _ atP hc
    exact ⟨_,atP,now,(body _ _ atP).payload ok (fun _ _ => rfl) pay⟩
  · rw [getCell_setCell_ne _ eq] at e
    obtain ⟨c,hc,rc,pay⟩ := im.cells _ _ _ e
    have ne : x ≠ ρ i := fun bad =>
      eq (im.distinct _ _ (by simp [live]) (by simp [e]) bad)
    exact ⟨_,hc,(other _ _ ne).trans rc,(body _ _ hc).payload ok (fun _ _ => rfl) pay⟩

theorem retain (im : Physical h ρ w) (live : h.getCell a = .live n pl)
    (pos : 0 < n) (room : n+1 < 2^32) (u : ArenaView) :
    ∃ (g : RcHeap) (t : World), h.dupVal (.ptr a) = .ok g ∧
      Allocator.invoke procDupIdx [ρ a] w.heap u = some (.returned (ρ a) #[t.heap,u] []) ∧
      Physical g ρ t ∧ Preserved w.views t.views := by
  obtain ⟨b,atP,rc,_⟩ := im.cells _ _ _ live
  have loc : b.slot = none := by
    cases e : b.slot <;> first | rfl | simp [World.rc,e] at rc; omega
  have sum : w.owners (ρ a) + w.incoming (ρ a) = n := by simpa [World.rc,loc] using rc
  obtain ⟨lo,al,_⟩ := im.valid.bounds _ _ atP
  have read := header_read im.valid atP
  rw [rc] at read
  have call := Allocator.retain_path w.heap u (ρ a) (Allocator.skip_of_ptr lo al).1
  rw [read,header_add b room] at call
  have low : (hdr b n).toUInt32.toNat = n := by
    rw [hdr,Allocator.lowRc]; exact Nat.mod_eq_of_lt (by omega : n < 2^32)
  refine ⟨_,_,by simp [RcHeap.dupVal,live,Nat.ne_of_gt pos],?_,
    recount_physical im live atP loc (by omega) room (by omega)⟩
  apply call <;> rw [Allocator.eq32_iff] <;> apply decide_eq_false <;>
    rw [← UInt32.toNat_inj,low]
  · exact Nat.ne_of_gt pos
  · change n ≠ 4294967295; omega

theorem release (im : Physical h ρ w) (live : h.getCell a = .live (n+2) pl)
    (owned : 0 < w.owners (ρ a)) (u : ArenaView) (fuel : Nat) :
    ∃ (g : RcHeap) (t : World), RcHeap.dropVal (fuel+1) h (.ptr a) = .ok g ∧
      Allocator.invoke procDropLazyIdx [ρ a] w.heap u = some (.returned 0 #[t.heap,u] []) ∧
      Physical g ρ t ∧ Preserved w.views t.views := by
  obtain ⟨b,atP,rc,_⟩ := im.cells _ _ _ live
  have loc : b.slot = none := by
    cases e : b.slot <;> first | rfl | simp [World.rc,e] at rc
  have sum : w.owners (ρ a) + w.incoming (ρ a) = n+2 := by simpa [World.rc,loc] using rc
  have lim := (im.valid.count _ _ atP loc).2
  rw [rc] at lim
  obtain ⟨lo,al,_⟩ := im.valid.bounds _ _ atP
  have read := header_read im.valid atP
  rw [rc] at read
  have call := Allocator.dropTrace w.heap u (ρ a)
  have sub : hdr b (n+2) - 1 = hdr b (n+1) := by
    rw [← header_add b lim,UInt64.add_sub_cancel]
  rw [read,sub] at call
  have low : (hdr b (n+2)).toUInt32.toNat = n+2 := by
    rw [hdr,Allocator.lowRc]; exact Nat.mod_eq_of_lt lim
  refine ⟨_,_,by simp [RcHeap.dropVal,live],?_,
    recount_physical im live atP loc (m := n+1) (by omega) (by omega) (by omega)⟩
  apply Allocator.replay call
  refine ⟨(Allocator.skip_of_ptr lo al).1,?_,?_,trivial⟩ <;> rw [Allocator.eq32_iff] <;>
    apply decide_eq_false <;> rw [← UInt32.toNat_inj,low]
  · change n+2 ≠ 0; omega
  · change n+2 ≠ 1; omega

end Sinter.Assurance.HeapSim
