/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FlatExecution
import Sinter.Assurance.PhysicalCow

/-! A literal writes the length last. Recover the rectangular slab in
the actual post-store view, including the existing worklist head. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.HeapSim.Projection
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (rd wr segment depth domainRow)
open HeapInjection (storeWords)

variable {w : World} {v u : ArenaView} {p : UInt64}

/-- The allocator and drop queue use different control words. The
pre-existing stack can be nonempty and must have space for one entry. -/
structure Queue (v u : ArenaView) : Prop where
  domain : domainRow u = 0
  separate : 24 ≤ v.maskedOff (segment v u (Reserve.request .array 4)) offLease
  bounded : (depth v u).toNat < 2^32
  room : ((depth v u).toNat + 7)*8 ≤ u.byteLen.toNat

private def head (v : ArenaView) := baReadU64LE v.bytes 16

private structure Frame (a b : ArenaView) : Prop where
  shape : Shape a b
  keep : head b = head a

private theorem Frame.store (f : Frame w.heap v) (x y : UInt64) (d : UInt32)
    (away : 24 ≤ w.heap.maskedOff x d) : Frame w.heap (wr v x y d) := by
  refine ⟨f.shape.trans (.write ..),?_⟩
  unfold head
  rw [wr,ArenaView.writeMasked,baReadU64LE_write_disjoint _ _ _ _ (by
    rw [ArenaView.maskedOff,f.shape.mask]; exact .inr away)]
  exact f.keep

private theorem store (f : Frame w.heap v) (ok : HeapOK w) (lo : 128 ≤ p.toNat)
    (fit : p.toNat+56 ≤ w.heap.byteLen.toNat)
    (x : UInt64) (d : UInt32) (small : d.toNat ≤ 48) :
    Frame w.heap (wr v p x d) ∧
    baReadU64LE (wr v p x d).bytes (p.toNat+d.toNat) = x ∧
    ∀ i, i+8 ≤ d.toNat ∨ d.toNat+8 ≤ i →
      baReadU64LE (wr v p x d).bytes (p.toNat+i) = baReadU64LE v.bytes (p.toNat+i) := by
  have bound : p.toNat+d.toNat+8 ≤ w.heap.byteLen.toNat := by omega
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have addr : v.maskedOff p d = p.toNat+d.toNat := by
    rw [ArenaView.maskedOff,f.shape.mask]; exact sl.address bound
  refine ⟨f.store _ _ _ (by rw [sl.address bound]; omega),?_,?_⟩
  · simp only [wr,ArenaView.writeMasked,addr]
    exact baReadU64LE_write_self _ _ _ (by rw [f.shape.size]; exact Nat.le_trans bound (capacity ok))
  · intro i dis
    simp only [wr,ArenaView.writeMasked,addr]
    exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

private theorem base (ok : HeapOK w) (ready : Flat.Ready w.heap u 2 2)
    (q : Queue w.heap u) :
    Frame w.heap (Reserve.init (Reserve.base w.heap u .array 4) (ptr w.heap u) 4) := by
  let l := Reserve.request .array 4
  have init : Frame w.heap w.heap := ⟨.refl _,rfl⟩
  have pop : Frame w.heap (Allocator.popped w.heap u l) := init.store _ _ _ q.separate
  have lo : 128 ≤ (ptr w.heap u).toNat := ready.lo
  have fit : (ptr w.heap u).toNat+56 ≤ w.heap.byteLen.toNat := ready.fit
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have cnt : 24 ≤ w.heap.maskedOff (domainRow u) offAllocCount := by
    rw [q.domain,sl.address (by change 0+24+8 ≤ _; omega)]
    exact Nat.le_refl _
  have first : Frame w.heap (Reserve.base w.heap u .array 4) :=
    (store (pop.store _ _ _ cnt) ok lo fit
      (Allocator.installed arrayObjTag.toUInt64 l) 0 (by decide)).1
  exact (store (store (store first ok lo fit (packObjHdr 1 arrayObjTag 0) 0 (by decide)).1
    ok lo fit 0 8 (by decide)).1 ok lo fit 4 16 (by decide)).1

private theorem filled (ok : HeapOK w) (ready : Flat.Ready w.heap u 2 2)
    (q : Queue w.heap u) (s : Table) :
    let z := slab w.heap u s
    let p := ptr w.heap u
    Frame w.heap z ∧ baReadU64LE z.bytes p.toNat = rawArrayHeader 2 ∧
      writeWords z p.toNat (Flat.contents 2 2 s.rows) = z := by
  let p := ptr w.heap u
  have lo : 128 ≤ p.toNat := ready.lo
  have fit : p.toNat+56 ≤ w.heap.byteLen.toNat := ready.fit
  obtain ⟨f0,h0,_⟩ := store (base ok ready q) ok lo fit (rawArrayHeader 2) 0 (by decide)
  obtain ⟨f1,h1,g1⟩ := store f0 ok lo fit 2 16 (by decide)
  obtain ⟨f2,h2,g2⟩ := store f1 ok lo fit s.a 24 (by decide)
  obtain ⟨f3,h3,g3⟩ := store f2 ok lo fit s.b 32 (by decide)
  obtain ⟨f4,h4,g4⟩ := store f3 ok lo fit s.c 40 (by decide)
  obtain ⟨f5,h5,g5⟩ := store f4 ok lo fit s.d 48 (by decide)
  obtain ⟨f6,h6,g6⟩ := store f5 ok lo fit 2 8 (by decide)
  let z := slab w.heap u s
  have headEq : baReadU64LE z.bytes (p.toNat+0) = rawArrayHeader 2 := by
    exact (g6 0 (by decide)).trans ((g5 0 (by decide)).trans ((g4 0 (by decide)).trans
      ((g3 0 (by decide)).trans ((g2 0 (by decide)).trans ((g1 0 (by decide)).trans h0)))))
  have cap : baReadU64LE z.bytes (p.toNat+16) = 2 := by
    exact (g6 16 (by decide)).trans ((g5 16 (by decide)).trans ((g4 16 (by decide)).trans
      ((g3 16 (by decide)).trans ((g2 16 (by decide)).trans h1))))
  have a : baReadU64LE z.bytes (p.toNat+24) = s.a :=
    (g6 24 (by decide)).trans ((g5 24 (by decide)).trans ((g4 24 (by decide)).trans
      ((g3 24 (by decide)).trans h2)))
  have b : baReadU64LE z.bytes (p.toNat+32) = s.b :=
    (g6 32 (by decide)).trans ((g5 32 (by decide)).trans ((g4 32 (by decide)).trans h3))
  have c : baReadU64LE z.bytes (p.toNat+40) = s.c :=
    (g6 40 (by decide)).trans ((g5 40 (by decide)).trans h4)
  have d : baReadU64LE z.bytes (p.toNat+48) = s.d := (g6 48 (by decide)).trans h5
  have len : baReadU64LE z.bytes (p.toNat+8) = 2 := h6
  have sh : Shape w.heap z := f6.shape
  have room : p.toNat+56 ≤ z.bytes.size := by rw [sh.size]; exact Nat.le_trans fit (capacity ok)
  refine ⟨f6,headEq,?_⟩
  change writeWords z p.toNat [rawArrayHeader 2,2,2,s.a,s.b,s.c,s.d] = z
  simp only [writeWords,storeWords]
  change baReadU64LE z.bytes p.toNat = _ at headEq
  rw [Cow.write_back (by omega) headEq,Cow.write_back (by omega) len]
  simp only [Nat.add_assoc]
  rw [Cow.write_back (by omega) cap,Cow.write_back (by omega) a,Cow.write_back (by omega) b,
    Cow.write_back (by omega) c,Cow.write_back (by omega) d]

/-- The RC interpreter receives one scalar, so it starts with no
allocated cells. The ABI may carry that scalar in a box. -/
private def bare (w : World) : World := {w with cells := [], owners := empty}

private theorem bare_ok (ok : HeapOK w) : HeapOK (bare w) := by
  refine ⟨ok.arena,ok.mask,ok.spatial,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [bare,World.At,empty]

private theorem balanced :
    RcSound.Balanced {} (fun _ => 0) (fun _ _ => 0) := by
  have free (a) : ({} : RcHeap).getCell a = .free := getCell_out_of_bounds _ (by simp)
  constructor
  · intro a; rw [free]; rfl
  · intro a n pl e; rw [free] at e; contradiction
  · intro a k; rw [free]; rfl
  · intro _ _ a n pl e; rw [free] at e; contradiction

def published (w : World) (u : ArenaView) (s : Table) :=
  publish (bare w) (slab w.heap u s) (ptr w.heap u) (Flat.block 2)

/-- Exhibit the constructor addresses allocated by the RC evaluator
and the corresponding inline words written by the SSA caller. -/
theorem materialized (ok : HeapOK w) (ready : Flat.Ready w.heap u 2 2)
    (q : Queue w.heap u) (s : Table) :
    ∃ plan a g, ({} : RcHeap).flatPlan 2 .literal (s.rows.flatten.map RcVal.scalar) = some plan ∧
      ({} : RcHeap).retainFlat plan = .ok (.ptr a,g) ∧
      Flat.Rows g a (published w u s) (ptr w.heap u) 2 s.rows := by
  obtain ⟨f,_,same⟩ := filled ok ready q s
  have slot : Slot (bare w) (ptr w.heap u) (Flat.span 2 2) :=
    ⟨ready.lo,ready.align,ready.fit,by simp [Disjoint,World.At,bare]⟩
  have frame : Intact (bare w) (slab w.heap u s) := ⟨f.shape,by simp [World.At,bare]⟩
  have shape : ∀ row ∈ s.rows, row.length = 2 := by
    simp [Table.rows]
  obtain ⟨plan,a,g,hp,hg,_,_,image,_⟩ :=
    Flat.literal_read (bare_ok ok) slot frame ready.width shape (Nat.le_refl _) balanced
  rw [same] at image
  exact ⟨plan,a,g,hp,hg,image⟩

private theorem released (ok : HeapOK w) (ready : Flat.Ready w.heap u 2 2)
    (q : Queue w.heap u) (s : Table) :
    let z := slab w.heap u s
    let p := ptr w.heap u
    Shape w.heap z ∧ depth z u = depth w.heap u ∧ release z u p := by
  intro z p
  obtain ⟨f,header,_⟩ := filled ok ready q s
  have fit : p.toNat+56 ≤ w.heap.byteLen.toNat := ready.fit
  have lo : 128 ≤ p.toNat := ready.lo
  have aligned : p.toNat%8 = 0 := ready.align
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have sz : Shape w.heap z := f.shape
  have eqDepth : depth z u = depth w.heap u := by
    have off : w.heap.maskedOff 0 offWorkHead = 16 := sl.address (x := 0) (d := offWorkHead)
      (by change 0+16+8 ≤ _; omega)
    have off' : z.maskedOff 0 offWorkHead = 16 := by
      rw [ArenaView.maskedOff,sz.mask]; exact off
    simp only [depth,q.domain,rd,ArenaView.readMasked,off',off]
    exact f.keep
  have read : rd z p = rawArrayHeader 2 := by
    have off : z.maskedOff p 0 = p.toNat := by
      rw [ArenaView.maskedOff,sz.mask]; exact unmasked ok (p := p) (by omega)
    simp only [rd,ArenaView.readMasked,off]
    exact header
  have space : Allocator.hasSpace z u = true := by
    apply (Allocator.space_iff (by rw [eqDepth]; exact q.bounded)).mpr
    rw [eqDepth]; exact q.room
  have low : p &&& 1 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    change p.toNat % 2 = 0
    omega
  have ge : ¬ p < 128 := by change ¬ p.toNat < 128; omega
  refine ⟨sz,eqDepth,?_⟩
  unfold release
  rw [read,low]
  exact ⟨rfl,by simp [evalCmp,ge],rfl,rfl,(Allocator.skip_of_ptr lo aligned).1,rfl,rfl,space,rfl,trivial⟩

def final (w : World) (u : ArenaView) (s : Table) :=
  Allocator.enqueue (slab w.heap u s) u (ptr w.heap u)

theorem after (ok : HeapOK w) (views : w.views = #[w.heap,u]) (ready : Flat.Ready w.heap u 2 2)
    (q : Queue w.heap u) (s : Table) :
    release (slab w.heap u s) u (ptr w.heap u) ∧ Preserved w.views (final w u s) ∧
    ∃ t : World, t.views = final w u s ∧ HeapOK t := by
  let z := slab w.heap u s
  let p := ptr w.heap u
  let v := Allocator.pendingHeap z u p
  let y := Allocator.pendingWork z u p
  obtain ⟨sh,_,drop⟩ := released ok ready q s
  have heapShape : Shape w.heap v := (sh.trans (.write ..)).trans (.write ..)
  have workShape : Shape u y := .write ..
  have first : Preserved w.views #[v,u] := by
    have keep := heapShape.replace ok.spatial (by decide) ok.arena
    rw [views] at keep ⊢
    exact keep
  have next : Preserved #[v,u] #[v,y] :=
    workShape.replace (i := 1) first.1 (by decide) rfl
  have pres : Preserved w.views (final w u s) := first.trans next
  refine ⟨drop,pres,{bare w with views := #[v,y],heap := v},rfl,
    rfl,by change ∃ n : Nat, v.maskPow2Minus1.toNat = 2^n-1; rw [heapShape.mask]; exact ok.mask,
    pres.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [World.At,bare,empty]

/-- Exactly one new pending root, with a zero physical count and unchanged
stride. The RC-only row constructors occupy no worklist entries. -/
theorem queued (ok : HeapOK w) (views : w.views = #[w.heap,u])
    (ready : Flat.Ready w.heap u 2 2) (q : Queue w.heap u)
    (mask : ∃ n : Nat, u.maskPow2Minus1.toNat = 2^n-1) (s : Table) :
    let n := (depth w.heap u).toNat
    let p := ptr w.heap u
    let out := final w u s
    baReadU64LE out[0]!.bytes 16 = depth w.heap u + 1 ∧
    baReadU64LE out[0]!.bytes p.toNat = packSplitObjHdr 0 rawArrayObjTag 0 2 ∧
    baReadU64LE out[1]!.bytes (n*8+48) = p ∧
    ∀ i, i < n → baReadU64LE out[1]!.bytes (i*8+48) = baReadU64LE u.bytes (i*8+48) := by
  let z := slab w.heap u s
  let p := ptr w.heap u
  have lo : 128 ≤ p.toNat := ready.lo
  have fit : p.toNat+56 ≤ w.heap.byteLen.toNat := ready.fit
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  have work : HeapInjection.Slab u u.byteLen.toNat :=
    ⟨(ok.spatial 1 _ (by rw [views]; rfl : w.views[1]? = some u)).1,mask,Nat.le_refl _⟩
  obtain ⟨sh,eqDepth,_⟩ := released ok ready q s
  have off : z.maskedOff p 0 = p.toNat := by
    rw [ArenaView.maskedOff,sh.mask]; exact unmasked ok (p := p) (by omega)
  have read : rd z p = rawArrayHeader 2 := by
    simp only [rd,ArenaView.readMasked,off]
    exact (filled ok ready q s).2.1
  have atHead : (wr z p (rd z p - 1)).maskedOff (domainRow u) offWorkHead = 16 := by
    rw [q.domain,ArenaView.maskedOff,(Shape.write ..).mask,sh.mask]
    exact sl.address (x := 0) (d := offWorkHead) (by change 0+16+8 ≤ _; omega)
  have room : p.toNat+56 ≤ z.bytes.size := by
    rw [sh.size]; exact Nat.le_trans fit (capacity ok)
  have top := Allocator.top_word (h := z) work (by rw [eqDepth]; exact q.room) p
  rw [show depth z u = depth w.heap u from eqDepth] at top
  refine ⟨?_,?_,top⟩
  · change baReadU64LE (Allocator.pendingHeap z u p).bytes 16 = _
    unfold Allocator.pendingHeap
    rw [wr,ArenaView.writeMasked,atHead,baReadU64LE_write_self,eqDepth]
    simp [wr,ArenaView.writeMasked]; omega
  · change baReadU64LE (Allocator.pendingHeap z u p).bytes p.toNat = _
    unfold Allocator.pendingHeap
    rw [wr,ArenaView.writeMasked,atHead,baReadU64LE_write_disjoint _ _ _ _ (by omega),
      wr,ArenaView.writeMasked,off,baReadU64LE_write_self _ _ _ (by omega),read]
    rfl

end Sinter.Assurance.HeapSim.Projection
