/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations
import Sinter.Assurance.AllocatorRefinement

/-! Local reasoning for the physical heap. The footprint of an array includes
its unused capacity. The count bytes in the header describe only fixed fields. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
namespace Sinter.Assurance
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation
open HeapInjection (Injection)

theorem Preserved.refl {vs : Arenas} (iso : Isolated vs) : Preserved vs vs :=
  ⟨iso,rfl,fun _ v hv => ⟨v,hv,rfl,rfl,rfl,fun _ => rfl⟩⟩

theorem Preserved.trans {a b c : Arenas} (f : Preserved a b) (g : Preserved b c) :
    Preserved a c := by
  refine ⟨g.1,f.2.1.trans g.2.1,?_⟩
  intro i v hv
  obtain ⟨u,hu,p,n,m,guest⟩ := f.2.2 _ _ hv
  obtain ⟨z,hz,q,l,k,same⟩ := g.2.2 _ _ hu
  exact ⟨z,hz,p.trans q,n.trans l,m.trans k,fun h => (same h).trans (guest h)⟩

namespace HeapSim
variable {v u z : ArenaView} {p q : UInt64} {b c : LogicalRelation.Block}
  {w t : World} {ρ σ : Injection} {h : RcHeap}

structure Shape (v u : ArenaView) : Prop where
  base : u.basePtr = v.basePtr
  len : u.byteLen = v.byteLen
  mask : u.maskPow2Minus1 = v.maskPow2Minus1
  size : u.bytes.size = v.bytes.size

theorem Shape.refl (v : ArenaView) : Shape v v := ⟨rfl,rfl,rfl,rfl⟩

theorem Shape.trans (f : Shape v u) (g : Shape u z) : Shape v z :=
  ⟨g.base.trans f.base,g.len.trans f.len,g.mask.trans f.mask,g.size.trans f.size⟩

theorem Shape.write (v : ArenaView) (x y : UInt64) (d : UInt32) :
    Shape v (Allocator.wr v x y d) := ⟨rfl,rfl,rfl,baWriteU64LE_size ..⟩

theorem Shape.replace {vs : Arenas} {i : Nat} (iso : Isolated vs)
    (small : i < 2) (old : vs[i]? = some v) (sh : Shape v u) :
    Preserved vs (vs.set! i u) := by
  have hi := (Array.getElem?_eq_some_iff.mp old).choose
  have lookup (j : Nat) :
      (vs.set! i u)[j]? = if i = j then some u else vs[j]? := by
    change (vs.setIfInBounds i u)[j]? = _
    simp only [Array.getElem?_setIfInBounds,hi,↓reduceIte]
  have back (j : Nat) (x : ArenaView) (hx : (vs.set! i u)[j]? = some x) :
      ∃ y, vs[j]? = some y ∧ Shape y x := by
    rw [lookup] at hx
    split at hx
    · subst j; cases hx; exact ⟨v,old,sh⟩
    · exact ⟨x,hx,.refl _⟩
  refine ⟨?_,(Array.size_set! ..).symm,?_⟩
  · intro j x hx
    obtain ⟨y,hy,a⟩ := back j x hx
    obtain ⟨wf,cap,sep⟩ := iso j y hy
    refine ⟨by simpa only [ArenaView.wf,a.len,a.mask,a.size] using wf,
      by rw [a.base,a.size]; exact cap,?_⟩
    intro k s hs ne
    obtain ⟨r,hr,d⟩ := back k s hs
    rw [a.base,a.size,d.base,d.size]
    exact sep _ _ hr ne
  · intro j x hx
    rw [lookup]
    split
    · subst j
      cases hx.symm.trans old
      exact ⟨u,rfl,sh.base.symm,sh.len.symm,sh.mask.symm,by omega⟩
    · exact ⟨x,hx,rfl,rfl,rfl,fun _ => rfl⟩

def update (w : World) (v : ArenaView) : World :=
  {w with heap := v, views := w.views.set! 0 v}

theorem arena_update (ok : HeapOK w) (v : ArenaView) :
    (update w v).views[0]? = some v := by
  have hi := (Array.getElem?_eq_some_iff.mp ok.arena).choose
  change (w.views.setIfInBounds 0 v)[0]? = _
  exact Array.getElem?_setIfInBounds_self_of_lt hi

theorem capacity (ok : HeapOK w) : w.heap.byteLen.toNat ≤ w.heap.bytes.size := by
  have wf := (ok.spatial 0 _ ok.arena).1
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  omega

theorem unmasked (ok : HeapOK w) (fit : p.toNat + 8 ≤ w.heap.byteLen.toNat) :
    w.heap.maskedOff p 0 = p.toNat := by
  have sl : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  exact sl.address fit

/-- Equal on a half-open byte interval, including unaligned word reads. -/
def Same (v u : ArenaView) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → u.bytes.get! i = v.bytes.get! i

theorem Same.trans {lo hi} (f : Same v u lo hi) (g : Same u z lo hi) : Same v z lo hi :=
  fun i a b => (g i a b).trans (f i a b)

theorem Same.read {lo hi i} (s : Same v u lo hi) (sh : Shape v u)
    (a : lo ≤ i) (d : i+8 ≤ hi) :
    baReadU64LE u.bytes i = baReadU64LE v.bytes i := by
  unfold baReadU64LE baReadU32LE
  rw [sh.size]
  repeat rw [s _ (by omega) (by omega)]

theorem byte_get (x : ByteArray) {i : Nat} (hi : i < x.size) :
    x[i]? = some (x.get! i) := by
  change x.data[i]? = some x.data[i]!
  have h : i < x.data.size := hi
  rw [getElem?_pos x.data i h,getElem!_pos x.data i h]

theorem Same.byte {lo hi i} (s : Same v u lo hi) (sh : Shape v u)
    (a : lo ≤ i) (d : i < hi) (bound : hi ≤ v.bytes.size) :
    u.bytes[i]? = v.bytes[i]? := by
  rw [byte_get _ (by rw [sh.size]; omega),byte_get _ (by omega),s _ a d]

theorem byteAt (b : ByteArray) (off i : Nat) (limit : off + 8 ≤ b.size)
    (small : i < 8) :
    ((baReadU64LE b off).toBitVec >>> (8*i)).setWidth 8 = (b.get! (off+i)).toBitVec := by
  simp only [baReadU64LE,baReadU32LE,limit,show off+4 ≤ b.size by omega,↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [UInt64.toBitVec_or,UInt64.toBitVec_shiftLeft,UInt32.toBitVec_toUInt64,
    UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,UInt8.toBitVec_toUInt32,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hj,decide_true,Bool.true_and]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (disch := omega) [Nat.add_assoc,
      Nat.sub_sub,decide_eq_true,decide_eq_false,hj]

theorem read_byte (x : ByteArray) (off : Nat) (j : Fin 8) (fit : off + 8 ≤ x.size) :
    x[off+j.val]? = some ((baReadU64LE x off >>> (8*j.val).toUInt64).toUInt8) := by
  rw [byte_get _ (by omega)]
  congr 1
  apply UInt8.eq_of_toBitVec_eq
  symm
  rw [UInt64.toBitVec_toUInt8,UInt64.toBitVec_shiftRight]
  have shift : (8*j.val).toUInt64.toNat % 64 = 8*j.val := by
    change 8*j.val % 2^64 % 64 = _
    omega
  change ((baReadU64LE x off).toBitVec >>> ((8*j.val).toUInt64.toNat % 64)).setWidth 8 = _
  rw [shift]
  exact byteAt x off j.val fit j.isLt

theorem stored_of_reads {ws : AbiWords} (fit : p.toNat + 8*ws.length ≤ v.bytes.size)
    (reads : ∀ i x, ws[i]? = some x → baReadU64LE v.bytes (p.toNat+8*i) = x) :
    Stored v p ws := by
  intro i x hx
  have hi := (List.getElem?_eq_some_iff.mp hx).choose
  have eq := reads _ _ hx
  exact ⟨eq,fun j => (read_byte _ _ j (by omega)).trans (by rw [eq])⟩

theorem Same.stored {ws : AbiWords} {lo hi} (s : Same v u lo hi) (sh : Shape v u)
    (a : lo ≤ p.toNat) (d : p.toNat + 8*ws.length ≤ hi) (fit : hi ≤ v.bytes.size)
    (st : Stored v p ws) : Stored u p ws := by
  apply stored_of_reads (by rw [sh.size]; omega)
  intro i x hx
  have := (List.getElem?_eq_some_iff.mp hx).choose
  rw [s.read sh (by omega) (by omega)]
  exact (st _ _ hx).1

def stop (w : World) (p : UInt64) (stride : Nat) :=
  p.toNat + 24 + (baReadU64LE w.heap.bytes (p.toNat+16)).toNat * stride

def Dynamic (b : LogicalRelation.Block) (stride : Nat) :=
  (stride = 8 ∧ (b.tag = arrayObjTag ∨ b.tag = bigNatObjTag ∨ b.tag = bigNegObjTag)) ∨
  (stride = 1 ∧ b.tag = byteArrayTag) ∨
  (∃ k : Nat, stride = k*8 ∧ b.tag = rawArrayObjTag ∧ b.stride = k.toUInt8 ∧ 1 ≤ k ∧ k ≤ 8)

def Covers (w : World) (p : UInt64) (b : LogicalRelation.Block) (hi : Nat) :=
  hi = p.toNat + b.bytes ∨
    ∃ n s, Dynamic b s ∧ Buffer w p b n s ∧ hi = stop w p s

theorem Covers.bounds {hi} (cover : Covers w p b hi) (ok : HeapOK w) (atP : w.At p b) :
    p.toNat + 8 ≤ hi ∧ hi ≤ w.heap.byteLen.toNat ∧
    ∀ q c, w.At q c → p < q → hi ≤ q.toNat := by
  rcases cover with rfl | ⟨n,s,_,buf,rfl⟩
  · refine ⟨by unfold Block.bytes; omega,(ok.bounds _ _ atP).2.2.1,?_⟩
    intro q c atQ lt
    have sep := ok.sep _ _ _ _ atP atQ (by intro e; subst q; exact (Nat.lt_irrefl _ lt))
    rw [UInt64.lt_iff_toNat_lt] at lt
    omega
  · exact ⟨by unfold stop; omega,buf.2.2.2⟩

def Boxes (w t : World) :=
  ∀ q c, w.At q c → c.scan = [] → ∀ x, c.raw = [x] → t.At q c

theorem encoded_frame {xs ys} (keep : Boxes w t)
    (ptr : ∀ a, RcVal.ptr a ∈ xs → σ a = ρ a) (enc : EncodedList w ρ xs ys) :
    EncodedList t σ xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact enc
  | cons v vs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨one,rest⟩ := enc
      refine ⟨?_,ih (fun a ha => ptr a (List.mem_cons_of_mem _ ha)) rest⟩
      cases v with
      | ptr a => exact one.trans (ptr a (by simp)).symm
      | scalar x =>
        rcases one with h | ⟨c,hc,sc,raw⟩
        · exact .inl h
        · exact .inr ⟨c,keep _ _ hc sc _ raw,sc,raw⟩

/-- A header can change independently of the variable-length body. -/
structure BodyFrame (w t : World) (p : UInt64) (b : LogicalRelation.Block) : Prop where
  shape : Shape w.heap t.heap
  boxes : Boxes w t
  data : ∀ hi, Covers w p b hi → Same w.heap t.heap (p.toNat+8) hi
  room : ∀ hi, Covers w p b hi → ∀ q c, t.At q c → p < q → hi ≤ q.toNat

theorem BodyFrame.buffer {n s} (f : BodyFrame w t p b) (d : Dynamic b s)
    (buf : Buffer w p b n s) : Buffer t p b n s := by
  have cov : Covers w p b (stop w p s) := .inr ⟨n,s,d,buf,rfl⟩
  have keep := f.data _ cov
  have hi : p.toNat + 24 ≤ stop w p s := Nat.le_add_right ..
  unfold Buffer
  rw [keep.read f.shape (Nat.le_refl _) (by omega),keep.read f.shape (by omega) (by omega),
    f.shape.len]
  exact ⟨buf.1,buf.2.1,buf.2.2.1,buf.2.2.2.1,f.room _ cov⟩

theorem BodyFrame.wordsWithin {n s xs} (ok : HeapOK w) (f : BodyFrame w t p b)
    (d : Dynamic b s) (buf : Buffer w p b n s) (len : 8*List.length xs ≤ n*s)
    (st : Stored w.heap (p+24) xs) : Stored t.heap (p+24) xs := by
  have fit := buf.2.2.2.1
  have le := Nat.mul_le_mul_right s buf.2.2.1
  have cap := capacity ok
  have lt := w.heap.byteLen.toNat_lt
  have add : (p+24).toNat = p.toNat+24 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change p.toNat + 24 < 2^64; omega)
  apply (f.data (stop w p s) (.inr ⟨n,s,d,buf,rfl⟩)).stored f.shape _ _ _ st
  · rw [add]; omega
  · rw [add]; unfold stop; omega
  · unfold stop; omega

theorem BodyFrame.words {n xs} (ok : HeapOK w) (f : BodyFrame w t p b)
    (d : Dynamic b 8) (buf : Buffer w p b n 8) (len : List.length xs = n)
    (st : Stored w.heap (p+24) xs) : Stored t.heap (p+24) xs :=
  f.wordsWithin ok d buf (by omega) st

theorem row_length {rows : List AbiWords} {k : Nat} (width : ∀ row ∈ rows, row.length = k) :
    rows.flatten.length = rows.length*k := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    rw [List.flatten_cons,List.length_append,width _ (List.mem_cons_self ..),
      ih (fun y hy => width y (List.mem_cons_of_mem _ hy)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem BodyFrame.raw {k rows} (ok : HeapOK w) (f : BodyFrame w t p b)
    (raw : RawBuffer w p b k rows) : RawBuffer t p b k rows := by
  obtain ⟨tag,stride,lo,hi,width,buf,st⟩ := raw
  have d : Dynamic b (k*8) := .inr (.inr ⟨k,rfl,tag,stride,lo,hi⟩)
  refine ⟨tag,stride,lo,hi,width,f.buffer d buf,f.wordsWithin ok d buf ?_ st⟩
  rw [row_length width,Nat.mul_comm 8,Nat.mul_assoc]; exact Nat.le_refl _

theorem encoded_length {xs ys} (enc : EncodedList w ρ xs ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons v vs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih enc.2)

theorem BodyFrame.payload {pl} (ok : HeapOK w) (f : BodyFrame w t p b)
    (ptr : ∀ a, RcVal.ptr a ∈ pl.childVals → σ a = ρ a)
    (old : Payload w p ρ b pl) : Payload t p σ b pl := by
  cases pl with
  | ctor tag fs =>
    obtain ⟨tagEq,rest⟩ := old
    refine ⟨tagEq,?_⟩
    by_cases num : tag = bigNatObjTag ∨ tag = bigNegObjTag
    · rw [ite_eq_left num] at rest ⊢
      obtain ⟨limbs,rfl,buf,st⟩ := rest
      have d : Dynamic b 8 := .inl ⟨rfl,.inr (tagEq.symm ▸ num)⟩
      exact ⟨limbs,rfl,f.buffer d buf,f.words ok d buf rfl st⟩
    · rw [ite_eq_right num] at rest ⊢
      exact encoded_frame f.boxes ptr rest
  | pap funId arity fs =>
    obtain ⟨a,g,k,l,ws,e,enc⟩ := old
    exact ⟨a,g,k,l,ws,e,encoded_frame f.boxes ptr enc⟩
  | array vs =>
    rcases old with ⟨tag,buf,ws,enc,st⟩ | ⟨tag,buf,bytes⟩ | ⟨empty,k,raw⟩
    · have d : Dynamic b 8 := .inl ⟨rfl,.inl tag⟩
      exact .inl ⟨tag,f.buffer d buf,ws,encoded_frame f.boxes ptr enc,
        f.words ok d buf (encoded_length enc) st⟩
    · have d : Dynamic b 1 := .inr (.inl ⟨rfl,tag⟩)
      refine .inr (.inl ⟨tag,f.buffer d buf,?_⟩)
      intro i v hv
      obtain ⟨x,rfl,byte⟩ := bytes i v hv
      have := (List.getElem?_eq_some_iff.mp hv).choose
      have le := buf.2.2.1
      have fit := buf.2.2.2.1
      have cap := capacity ok
      have keep := f.data (stop w p 1) (.inr ⟨_,_,d,buf,rfl⟩)
      exact ⟨x,rfl,(keep.byte f.shape (by omega) (by unfold stop; omega)
        (by unfold stop; omega)).trans byte⟩
    · exact .inr (.inr ⟨empty,k,f.raw ok raw⟩)

end HeapSim
end Sinter.Assurance
