/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.CheckPerceusSim

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-! A byte-level constructor heap. A detached shell reserves space just
like a live cell. Free cells have no footprint. The bump word is at zero.
The spatial part can be framed independently of pure denotation. -/

abbrev Injection := HeapAddr → UInt64

def word (ρ : Injection) : RcVal → UInt64
  | .ptr a => ρ a
  | .scalar x => tagScalar x

def Small : RcVal → Prop
  | .ptr _ => True
  | .scalar x => x.toNat < 2^63

def Related (h : RcHeap) (ρ : Injection) (p : PureVal) (v : RcVal) (w : UInt64) :=
  ValRel h v p ∧ Small v ∧ w = word ρ v

def extent : HeapCell → Nat
  | .free => 0
  | .live _ p => 8 * (p.nfields + 1)
  | .reuseHole k => 8 * (k + 1)

def header (n : Nat) (t : UInt16) (k : Nat) :=
  packSplitObjHdr n.toUInt32 t k.toUInt8 0

def Fields (ρ : Injection) (b : ByteArray) (base : Nat) (fs : List RcVal) :=
  ∀ i v, fs[i]? = some v →
    Small v ∧ baReadU64LE b (base + 8 * (i + 1)) = word ρ v

def Stored (ρ : Injection) (b : ByteArray) (base : Nat) : HeapCell → Prop
  | .free => True
  | .reuseHole k => k < 256 ∧ baReadU64LE b base = header 0 0 k
  | .live n (.ctor t fs) =>
    0 < n ∧ n < 2^32 ∧ fs.length < 256 ∧
    baReadU64LE b base = header n t fs.length ∧ Fields ρ b base fs
  | .live _ _ => False

structure Image (h : RcHeap) (b : ByteArray) (bump : Nat) (ρ : Injection) : Prop where
  lo : 128 ≤ bump
  aligned : bump % 8 = 0
  capacity : bump ≤ b.size
  limit : bump < 2^64
  control : baReadU64LE b 0 = bump.toUInt64
  place : ∀ a, h.getCell a ≠ .free →
    128 ≤ (ρ a).toNat ∧ (ρ a).toNat % 8 = 0 ∧
    (ρ a).toNat + extent (h.getCell a) ≤ bump
  sep : ∀ a q, a ≠ q → h.getCell a ≠ .free → h.getCell q ≠ .free →
    (ρ a).toNat + extent (h.getCell a) ≤ (ρ q).toNat ∨
    (ρ q).toNat + extent (h.getCell q) ≤ (ρ a).toNat
  stored : ∀ a, Stored ρ b (ρ a).toNat (h.getCell a)

def Denotes (h : RcHeap) :=
  ∀ a n t fs, h.getCell a = .live n (.ctor t fs) → ∃ ps, ValRelList h fs ps

def HeapRel (h : RcHeap) (arena0 : ByteArray) (bump : Nat)
    (valRel : PureVal → RcVal → UInt64 → Prop) :=
  ∃ ρ, Image h arena0 bump ρ ∧ Denotes h ∧ valRel = Related h ρ

variable {ρ σ : Injection} {b c : ByteArray} {u a q n k : Nat} {h g : RcHeap}
  {t : UInt16} {fs : List RcVal} {v : RcVal} {i : Nat}

theorem related_scalar {x w : UInt64} {p : PureVal} (r : Related h ρ p (.scalar x) w) :
    p = .scalar x ∧ (w &&& 1) = 1 ∧ untagScalar w = x := by
  obtain ⟨rel,hx,rfl⟩ := r
  cases rel
  exact ⟨rfl,beq_iff_eq.mp (isTaggedScalar_tagScalar x),untagScalar_tagScalar x hx⟩

#trjitt_verify_axioms related_scalar

theorem extent_pos {d : HeapCell} (hd : d ≠ .free) : 0 < extent d := by
  cases d <;> simp_all [extent]

#trjitt_verify_axioms extent_pos

theorem Image.injective (im : Image h b u ρ)
    (ha : h.getCell a ≠ .free) (hq : h.getCell q ≠ .free) (eq : ρ a = ρ q) :
    a = q := by
  apply Classical.byContradiction
  intro ne
  have sep := im.sep a q ne ha hq
  rw [eq] at sep
  have := extent_pos ha
  have := extent_pos hq
  omega

#trjitt_verify_axioms Image.injective

theorem Image.pointer (im : Image h b u ρ) (ha : h.getCell a ≠ .free) :
    128 ≤ (ρ a).toNat ∧ (ρ a &&& 7) = 0 ∧ (ρ a).toNat < u := by
  obtain ⟨lo,al,hi⟩ := im.place _ ha
  refine ⟨lo,?_,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (extent_pos ha)) hi⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 3).trans al

#trjitt_verify_axioms Image.pointer

theorem field_denotes {ps : List PureVal} (rel : ValRelList h fs ps)
    (atI : fs[i]? = some v) : ∃ p, ValRel h v p := by
  induction fs generalizing i ps with
  | nil => simp at atI
  | cons x xs ih =>
    cases rel with
    | cons r rs =>
      cases i with
      | zero => cases atI; exact ⟨_,r⟩
      | succ i => exact ih rs (i := i) atI

#trjitt_verify_axioms field_denotes

theorem HeapRel.project {R} (rel : HeapRel h b u R)
    (live : h.getCell a = .live n (.ctor t fs)) (atI : fs[i]? = some v) :
    ∃ ptr ps p, R (.ctor t ps) (.ptr a) ptr ∧
      baReadU64LE b ptr.toNat = header n t fs.length ∧
      R p v (baReadU64LE b (ptr.toNat + 8 * (i+1))) := by
  obtain ⟨ρ,im,den,rfl⟩ := rel
  obtain ⟨ps,rels⟩ := den _ _ _ _ live
  obtain ⟨p,r⟩ := field_denotes rels atI
  have st := im.stored a
  rw [live,Stored] at st
  obtain ⟨pos,_,_,hdr,f⟩ := st
  exact ⟨ρ a,ps,p,⟨.ctor pos live rels,trivial,rfl⟩,hdr,r,f i v atI⟩

#trjitt_verify_axioms HeapRel.project

theorem Image.empty (sz : 128 ≤ b.size) (control : baReadU64LE b 0 = 128) (ρ : Injection) :
    Image {} b 128 ρ := by
  refine ⟨by decide, rfl, sz, by decide, control, ?_, ?_, ?_⟩
  · intro a ha; exact (ha (by simp [RcHeap.getCell])).elim
  · intro a q _ ha; exact (ha (by simp [RcHeap.getCell])).elim
  · intro a; simp [RcHeap.getCell, Stored]

#trjitt_verify_axioms Image.empty

theorem heap_empty (sz : 128 ≤ b.size) (control : baReadU64LE b 0 = 128) :
    HeapRel {} b 128 (Related {} (fun _ => 0)) := by
  refine ⟨_,Image.empty sz control _,?_,rfl⟩
  intro a n t fs e
  simp [RcHeap.getCell] at e

#trjitt_verify_axioms heap_empty

theorem tooth_header_width {R} (live : h.getCell a = .live n (.ctor t fs))
    (bad : 256 ≤ fs.length ∨ 2^32 ≤ n) : ¬ HeapRel h b u R := by
  rintro ⟨ρ,im,_⟩
  have s := im.stored a
  rw [live,Stored] at s
  omega

#trjitt_verify_axioms tooth_header_width

/-- Store a consecutive run of words, in increasing address order. -/
def storeWords (b : ByteArray) (p : Nat) : List UInt64 → ByteArray
  | [] => b
  | w :: ws => storeWords (baWriteU64LE b p w) (p+8) ws

theorem storeWords_size (ws : List UInt64) (p : Nat) :
    (storeWords b p ws).size = b.size := by
  induction ws generalizing b p with
  | nil => rfl
  | cons _ _ ih => simp [storeWords,ih]

#trjitt_verify_axioms storeWords_size

theorem storeWords_frame (ws : List UInt64) (p r : Nat)
    (dis : r + 8 ≤ p ∨ p + 8 * ws.length ≤ r) :
    baReadU64LE (storeWords b p ws) r = baReadU64LE b r := by
  induction ws generalizing b p with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons] at dis
    rw [storeWords,ih _ (by omega)]
    exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

#trjitt_verify_axioms storeWords_frame

theorem storeWords_read {ws : List UInt64} {p : Nat} {w : UInt64}
    (cap : p + 8 * ws.length ≤ b.size) (atI : ws[i]? = some w) :
    baReadU64LE (storeWords b p ws) (p + 8*i) = w := by
  induction ws generalizing b p i with
  | nil => simp at atI
  | cons x xs ih =>
    rw [List.length_cons] at cap
    cases i with
    | zero =>
      cases atI
      rw [storeWords,storeWords_frame _ _ _ (.inl (by omega)),Nat.mul_zero,Nat.add_zero]
      exact baReadU64LE_write_self _ _ _ (by omega)
    | succ i =>
      rw [storeWords,show p + 8*(i+1) = p+8 + 8*i by omega]
      exact ih (by rw [baWriteU64LE_size]; omega) atI

#trjitt_verify_axioms storeWords_read

def copyObj (b : ByteArray) (p : Nat) (ρ : Injection) (t : UInt16) (fs : List RcVal) :=
  storeWords b p (header 1 t fs.length :: fs.map (word ρ))

theorem copyObj_stored (cap : a + 8 * (fs.length + 1) ≤ b.size)
    (width : fs.length < 256) (small : ∀ v ∈ fs, Small v) :
    Stored ρ (copyObj b a ρ t fs) a (.live 1 (.ctor t fs)) := by
  let ws := header 1 t fs.length :: fs.map (word ρ)
  have bound : a + 8 * ws.length ≤ b.size := by simpa [ws] using cap
  refine ⟨by decide,by decide,width,storeWords_read (i := 0) bound rfl,?_⟩
  intro j x hj
  refine ⟨small _ (List.mem_of_getElem? hj),storeWords_read bound ?_⟩
  simp [ws,hj]

#trjitt_verify_axioms copyObj_stored

theorem Stored.frame {d : HeapCell} (s : Stored ρ b a d)
    (eq : ∀ r, a ≤ r → r + 8 ≤ a + extent d → baReadU64LE c r = baReadU64LE b r) :
    Stored ρ c a d := by
  cases d with
  | free => trivial
  | reuseHole k =>
    exact ⟨s.1,(eq a (by omega) (by simp [extent]; omega)).trans s.2⟩
  | live n pl =>
    cases pl with
    | ctor t fs =>
      simp only [extent,ObjPayload.nfields] at eq
      obtain ⟨pos,lim,w,hd,f⟩ := s
      refine ⟨pos,lim,w,(eq a (by omega) (by omega)).trans hd,?_⟩
      intro j x hj
      have lt := List.getElem?_eq_some_iff.mp hj
      obtain ⟨_,_⟩ := lt
      exact ⟨(f j x hj).1,(eq _ (by omega) (by omega)).trans (f j x hj).2⟩
    | pap | array => exact False.elim s

#trjitt_verify_axioms Stored.frame

def Apart (p size r : Nat) := r+8 ≤ p ∨ p+size ≤ r

/-- Frame rule shared by RC writes, detachment, release and in-place reuse.
Only the touched object's own bytes and footprint need to be proved locally. -/
theorem Image.update (im : Image h b u ρ) (busy : h.getCell a ≠ .free)
    (others : ∀ j, a ≠ j → g.getCell j = h.getCell j)
    (fits : extent (g.getCell a) ≤ extent (h.getCell a))
    (sz : c.size = b.size)
    (frame : ∀ r, Apart (ρ a).toNat (extent (h.getCell a)) r →
      baReadU64LE c r = baReadU64LE b r)
    (new : Stored ρ c (ρ a).toNat (g.getCell a)) : Image g c u ρ := by
  have old : ∀ j, g.getCell j ≠ .free → h.getCell j ≠ .free := by
    intro j hj
    by_cases eq : a = j
    · subst j; exact busy
    · rwa [others j eq] at hj
  have sub : ∀ j, extent (g.getCell j) ≤ extent (h.getCell j) := by
    intro j
    by_cases eq : a = j
    · subst j; exact fits
    · rw [others j eq]; exact Nat.le_refl _
  have low := (im.place a busy).1
  refine ⟨im.lo,im.aligned,sz.symm ▸ im.capacity,im.limit,
    (frame 0 (.inl (by omega))).trans im.control,?_,?_,?_⟩
  · intro j hj
    obtain ⟨l,m,r⟩ := im.place j (old j hj)
    exact ⟨l,m, Nat.le_trans (Nat.add_le_add_left (sub j) _) r⟩
  · intro j l ne hj hl
    have := im.sep j l ne (old j hj) (old l hl)
    have := sub j
    have := sub l
    omega
  · intro j
    by_cases eq : a = j
    · subst j; exact new
    rw [others j eq]
    by_cases fr : h.getCell j = .free
    · rw [fr]; trivial
    apply (im.stored j).frame
    intro r lo hi
    apply frame
    have := im.sep a j eq busy fr
    unfold Apart
    omega

#trjitt_verify_axioms Image.update

theorem Image.ctor (im : Image h b u ρ) (live : h.getCell a = .live n (.ctor t fs)) :
    0 < n ∧ n < 2^32 ∧ fs.length < 256 ∧
    baReadU64LE b (ρ a).toNat = header n t fs.length ∧ Fields ρ b (ρ a).toNat fs := by
  have s := im.stored a
  rwa [live,Stored] at s

#trjitt_verify_axioms Image.ctor

theorem Image.changeRC (im : Image h b u ρ) (live : h.getCell a = .live n (.ctor t fs))
    (pos : 0 < k) (lim : k < 2^32) :
    Image (h.setCell a (.live k (.ctor t fs)))
      (baWriteU64LE b (ρ a).toNat (header k t fs.length)) u ρ := by
  have busy : h.getCell a ≠ .free := by simp [live]
  have eq := getCell_setCell_self h (live_implies_lt_size h live) (.live k (.ctor t fs))
  apply im.update busy (fun j ne => getCell_setCell_ne h ne _)
  · rw [eq,live]; exact Nat.le_refl _
  · rw [baWriteU64LE_size]
  · intro r dis
    rw [live,extent,ObjPayload.nfields] at dis
    unfold Apart at dis
    exact baReadU64LE_write_disjoint _ _ _ _ (by omega)
  · rw [eq]
    have cap := (im.place a busy).2.2
    rw [live,extent,ObjPayload.nfields] at cap
    obtain ⟨_,_,w,_,f⟩ := im.ctor live
    have := im.capacity
    refine ⟨pos,lim,w,baReadU64LE_write_self _ _ _ (by omega),?_⟩
    intro j x hj
    exact ⟨(f j x hj).1,(baReadU64LE_write_disjoint _ _ _ _ (by omega)).trans (f j x hj).2⟩

#trjitt_verify_axioms Image.changeRC

theorem Image.reset_unique (im : Image h b u ρ) (live : h.getCell a = .live 1 (.ctor t fs)) :
    let g := h.setCell a (.reuseHole fs.length)
    h.resetCtor (.ptr a) fs.length = .ok (.hole a fs.length,fs,g) ∧
    Image g (baWriteU64LE b (ρ a).toNat (header 0 0 fs.length)) u ρ := by
  refine ⟨by simp [RcHeap.resetCtor,live],?_⟩
  have busy : h.getCell a ≠ .free := by simp [live]
  have eq := getCell_setCell_self h (live_implies_lt_size h live) (.reuseHole fs.length)
  apply im.update busy (fun j ne => getCell_setCell_ne h ne _)
  · rw [eq,live]; exact Nat.le_refl _
  · rw [baWriteU64LE_size]
  · intro r dis
    rw [live,extent,ObjPayload.nfields] at dis
    unfold Apart at dis
    exact baReadU64LE_write_disjoint _ _ _ _ (by omega)
  · rw [eq]
    have cap := (im.place a busy).2.2
    rw [live,extent,ObjPayload.nfields] at cap
    have := im.capacity
    exact ⟨(im.ctor live).2.2.1,baReadU64LE_write_self _ _ _ (by omega)⟩

#trjitt_verify_axioms Image.reset_unique

theorem Image.reuse (im : Image h b u ρ) (hole : h.getCell a = .reuseHole fs.length)
    (small : ∀ v ∈ fs, Small v) (tag : UInt16) :
    ∃ g, h.reuseOrAllocCtor (.hole a fs.length) tag fs = .ok (a,g) ∧
      g.freshAllocs = h.freshAllocs ∧ g.reuseHits = h.reuseHits + 1 ∧
      Image g (copyObj b (ρ a).toNat ρ tag fs) u ρ := by
  let d := HeapCell.live 1 (.ctor tag fs)
  let g := { (h.setCell a d) with reuseHits := h.reuseHits + 1 }
  have lt := reuseHole_implies_lt_size h hole
  refine ⟨g,by simp [RcHeap.reuseOrAllocCtor,hole,g,d],by simp [g,RcHeap.setCell,lt],rfl,?_⟩
  have busy : h.getCell a ≠ .free := by simp [hole]
  have eq : g.getCell a = d := getCell_setCell_self h lt _
  apply im.update (g := g) busy (fun j ne => getCell_setCell_ne h ne d)
  · rw [eq,hole]; exact Nat.le_refl _
  · exact storeWords_size _ _
  · intro r dis
    rw [hole,extent] at dis
    apply storeWords_frame
    simpa [Apart] using dis
  · rw [eq]
    have cap := (im.place a busy).2.2
    rw [hole,extent] at cap
    have s := im.stored a
    rw [hole,Stored] at s
    exact copyObj_stored (Nat.le_trans cap im.capacity) s.1 small

#trjitt_verify_axioms Image.reuse

def extend (ρ : Injection) (h : RcHeap) (u : Nat) : Injection :=
  fun j => if j = h.cells.size then u.toUInt64 else ρ j

theorem word_extend {p : PureVal} (rel : ValRel h v p) :
    word (extend ρ h u) v = word ρ v := by
  cases rel with
  | scalar => rfl
  | ctor _ hc _ | pap _ hc _ | array _ hc _ =>
    simp [word,extend,Nat.ne_of_lt (live_implies_lt_size h hc)]

#trjitt_verify_axioms word_extend

theorem stored_extend (den : Denotes h) (im : Image h b u ρ) (j : Nat) :
    Stored (extend ρ h u) b (ρ j).toNat (h.getCell j) := by
  have s := im.stored j
  cases e : h.getCell j with
  | free => trivial
  | reuseHole => rwa [e] at s
  | live n pl =>
    rw [e] at s
    cases pl with
    | pap | array => exact False.elim s
    | ctor t fs =>
      obtain ⟨ps,rs⟩ := den _ _ _ _ e
      obtain ⟨pos,lim,w,hd,f⟩ := s
      refine ⟨pos,lim,w,hd,?_⟩
      intro i v hv
      obtain ⟨p,r⟩ := field_denotes rs hv
      rw [word_extend r]
      exact f i v hv

#trjitt_verify_axioms stored_extend

def bumpAlloc (b : ByteArray) (u : Nat) (ρ : Injection) (t : UInt16) (fs : List RcVal) :=
  copyObj (baWriteU64LE b 0 (u + 8 * (fs.length+1)).toUInt64) u ρ t fs

/-- Fresh allocation extends the injection only at the new RC address.
Source fields retain their old encodings, including all shared subtrees. -/
theorem alloc_fresh {ps : List PureVal} (im : Image h b u ρ) (den : Denotes h)
    (rels : ValRelList h fs ps) (small : ∀ v ∈ fs, Small v)
    (width : fs.length < 256) (cap : u + 8*(fs.length+1) ≤ b.size)
    (lim : u + 8*(fs.length+1) < 2^64) (tag : UInt16) :
    let next := u + 8*(fs.length+1)
    let (addr,g) := h.allocFresh (.ctor tag fs)
    let σ := extend ρ h u
    u < next ∧ HeapRel g (bumpAlloc b u ρ tag fs) next (Related g σ) ∧
      Related g σ (.ctor tag ps) (.ptr addr) u.toUInt64 := by
  let pl := ObjPayload.ctor tag fs
  let g := (h.allocFresh pl).2
  let σ := extend ρ h u
  let next := u + 8*(fs.length+1)
  let c := bumpAlloc b u ρ tag fs
  have fresh : g.getCell h.cells.size = .live 1 (.ctor tag fs) := getCell_allocFresh_self h pl
  have prior : ∀ j, j ≠ h.cells.size → g.getCell j = h.getCell j :=
    fun _ ne => getCell_allocFresh_ne h pl ne
  have keep : ∀ j, j ≠ h.cells.size → σ j = ρ j :=
    fun j ne => ite_eq_right ne
  have base : σ h.cells.size = u.toUInt64 := ite_eq_left rfl
  have addr : (σ h.cells.size).toNat = u := by
    rw [base]; exact Nat.mod_eq_of_lt im.limit
  have lifted : ValRelList g fs ps := rels.map_rel (ValRel.allocFresh_preserves h pl)
  have size : c.size = b.size := by simp [c,bumpAlloc,copyObj,storeWords_size]
  change u < next ∧ HeapRel g (bumpAlloc b u ρ tag fs) next (Related g σ) ∧
      Related g σ (.ctor tag ps) (.ptr h.cells.size) u.toUInt64
  refine ⟨by omega,⟨σ,?_,?_,rfl⟩,⟨.ctor (by decide) fresh lifted,trivial,base.symm⟩⟩
  · have lo := im.lo
    have al := im.aligned
    refine ⟨by omega,by omega,by rw [size]; exact cap,lim,?_,?_,?_,?_⟩
    · unfold bumpAlloc copyObj
      rw [storeWords_frame _ _ _ (.inl (by omega))]
      exact baReadU64LE_write_self _ _ _ (by omega)
    · intro j hj
      by_cases e : j = h.cells.size
      · subst j
        rw [fresh,addr,extent,ObjPayload.nfields]
        exact ⟨lo,al,Nat.le_refl _⟩
      rw [prior j e] at hj
      rw [prior j e,keep j e]
      obtain ⟨low,ali,hi⟩ := im.place j hj
      exact ⟨low,ali,by omega⟩
    · intro j l ne hj hl
      by_cases je : j = h.cells.size
      · subst j
        rw [prior l ne.symm] at hl
        rw [addr,keep l ne.symm,prior l ne.symm]
        exact .inr (im.place _ hl).2.2
      rw [prior j je] at hj
      rw [keep j je,prior j je]
      by_cases le : l = h.cells.size
      · subst l; rw [addr]; exact .inl (im.place _ hj).2.2
      rw [prior l le] at hl
      rw [keep l le,prior l le]
      exact im.sep _ _ ne hj hl
    · intro j
      by_cases e : j = h.cells.size
      · subst j
        rw [fresh,addr]
        have words : fs.map (word σ) = fs.map (word ρ) := by
          apply List.map_congr_left
          intro v hv
          obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
          obtain ⟨p,r⟩ := field_denotes rels hi
          exact word_extend r
        have st := copyObj_stored (ρ := σ) (t := tag) (a := u)
          (b := baWriteU64LE b 0 next.toUInt64) (by rw [baWriteU64LE_size]; exact cap) width small
        unfold copyObj at st
        rw [words] at st
        exact st
      rw [prior j e,keep j e]
      by_cases fr : h.getCell j = .free
      · rw [fr]; trivial
      apply (stored_extend den im j).frame
      intro r low hi
      obtain ⟨l,_,f⟩ := im.place _ fr
      unfold bumpAlloc copyObj
      rw [storeWords_frame _ _ _ (.inl (by omega))]
      exact baReadU64LE_write_disjoint _ _ _ _ (by omega)
  · intro j n t ys live
    by_cases eq : j = h.cells.size
    · subst j
      rw [fresh] at live
      cases live
      exact ⟨_,lifted⟩
    rw [prior j eq] at live
    obtain ⟨qs,rs⟩ := den _ _ _ _ live
    exact ⟨qs,rs.map_rel (ValRel.allocFresh_preserves h pl)⟩

#trjitt_verify_axioms alloc_fresh

/-- This is the numerical form needed for a single add/sub on a header. -/
theorem header_nat (n : Nat) (tag : UInt16) (k : Nat) (hn : n < 2^32) (hk : k < 256) :
    (header n tag k).toNat = n + tag.toNat * 2^32 + k * 2^48 := by
  have shift (x y : UInt64) : (x <<< y).toNat = x.toNat * 2^(y.toNat % 64) % 2^64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2^64) (Nat.shiftLeft_eq _ _))
  have ht := tag.toNat_lt
  rw [header,packSplitObjHdr_zero_raw]
  unfold packObjHdr
  simp only [UInt64.toNat_or,shift,UInt32.toNat_toUInt64,UInt16.toNat_toUInt64,UInt8.toNat_toUInt16]
  rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (48 : UInt64).toNat % 64 = 48 from rfl,
    show n.toUInt32.toNat = n from Nat.mod_eq_of_lt hn,
    show k.toUInt8.toNat = k from Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (by omega : tag.toNat * 2^32 < 2^64),
    Nat.mod_eq_of_lt (by omega : k * 2^48 < 2^64)]
  have first : n ||| tag.toNat * 2^32 = n + tag.toNat * 2^32 := by
    rw [Nat.or_comm,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt hn,Nat.shiftLeft_eq]; omega
  rw [first,Nat.or_comm,← Nat.shiftLeft_eq k,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq]
  omega

#trjitt_verify_axioms header_nat

theorem header_inc (hn : n+1 < 2^32) (hk : k < 256) :
    header n t k + 1 = header (n+1) t k := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,header_nat _ _ _ (by omega) hk,header_nat _ _ _ hn hk,
    show (1 : UInt64).toNat = 1 from rfl]
  have := t.toNat_lt
  omega

#trjitt_verify_axioms header_inc

def incWord (b : ByteArray) (x : UInt64) :=
  if isTaggedScalar x then b else baWriteU64LE b x.toNat (baReadU64LE b x.toNat + 1)

def Room (h : RcHeap) (k : Nat) :=
  ∀ a n pl, h.getCell a = .live n pl → n + k < 2^32

theorem Image.ptr_even (im : Image h b u ρ) (busy : h.getCell a ≠ .free) :
    isTaggedScalar (ρ a) = false := by
  have al := (im.place a busy).2.1
  apply beq_eq_false_iff_ne.mpr
  intro e
  have h1 := congrArg UInt64.toNat e
  rw [UInt64.toNat_and,show (1 : UInt64).toNat = 2^1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  omega

#trjitt_verify_axioms Image.ptr_even

theorem Image.dup (im : Image h b u ρ) (room : Room h (k+1))
    (ok : h.dupVal v = .ok g) : Image g (incWord b (word ρ v)) u ρ ∧ Room g k := by
  cases v with
  | scalar x =>
    cases ok
    simp only [incWord,word,isTaggedScalar_tagScalar,↓reduceIte]
    exact ⟨im,fun a n pl e => by have := room a n pl e; omega⟩
  | ptr j =>
    rw [RcHeap.dupVal] at ok
    cases e : h.getCell j with
    | free | reuseHole => simp [e] at ok
    | live n pl =>
      have s := im.stored j
      rw [e] at s
      cases pl with
      | pap | array => exact False.elim s
      | ctor tag xs =>
        obtain ⟨pos,_,w,hd,_⟩ := s
        have lim := room _ _ _ e
        have busy : h.getCell j ≠ .free := by simp [e]
        simp only [e,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos),Bool.false_eq_true,
          ↓reduceIte,Except.ok.injEq] at ok
        subst g
        simp only [incWord,word,im.ptr_even busy,Bool.false_eq_true,↓reduceIte,hd,
          header_inc (by omega : n+1 < 2^32) w]
        refine ⟨im.changeRC e (by omega) (by omega),?_⟩
        intro q m pl eq
        by_cases ne : j = q
        · subst q
          rw [getCell_setCell_self h (live_implies_lt_size h e)] at eq
          cases eq
          omega
        rw [getCell_setCell_ne h ne] at eq
        have := room _ _ _ eq
        omega

#trjitt_verify_axioms Image.dup

theorem Image.dupMany (im : Image h b u ρ) (room : Room h fs.length)
    (ok : h.dupVals fs = .ok g) :
    Image g ((fs.map (word ρ)).foldl incWord b) u ρ := by
  induction fs generalizing h b with
  | nil => cases ok; exact im
  | cons v vs ih =>
    cases e : h.dupVal v with
    | error => simp [RcHeap.dupVals,e,Bind.bind,Except.bind] at ok
    | ok h' =>
      obtain ⟨im',room'⟩ := im.dup (k := vs.length) room e
      apply ih im' room'
      rw [RcHeap.dupVals,e] at ok
      exact ok

#trjitt_verify_axioms Image.dupMany

/-- Shared reset consumes one parent reference and duplicates *each*
extracted child, including repeated pointers, in field order. -/
theorem Image.reset_shared (im : Image h b u ρ) (live : h.getCell a = .live (n+2) (.ctor t fs))
    (room : Room h fs.length)
    (dups : (h.setCell a (.live (n+1) (.ctor t fs))).dupVals fs = .ok g) :
    h.resetCtor (.ptr a) fs.length = .ok (.none,fs,g) ∧
    Image g ((fs.map (word ρ)).foldl incWord
      (baWriteU64LE b (ρ a).toNat (baReadU64LE b (ρ a).toNat - 1))) u ρ := by
  obtain ⟨_,lim,w,hd,_⟩ := im.ctor live
  refine ⟨by simp [RcHeap.resetCtor,live,dups],?_⟩
  rw [hd,← header_inc lim w,UInt64.add_sub_cancel]
  apply (im.changeRC (k := n+1) live (by omega) (by omega)).dupMany _ dups
  intro j m pl eq
  by_cases ne : a = j
  · subst j
    rw [getCell_setCell_self h (live_implies_lt_size h live)] at eq
    cases eq
    have := room _ _ _ live
    omega
  rw [getCell_setCell_ne h ne] at eq
  exact room _ _ _ eq

#trjitt_verify_axioms Image.reset_shared

theorem Image.release (im : Image h b u ρ) (busy : h.getCell a ≠ .free) :
    Image { (h.setCell a .free) with freeCount := h.freeCount + 1 } b u ρ := by
  have lt : a < h.cells.size := Nat.lt_of_not_ge fun bad =>
    busy (getCell_out_of_bounds h (a := a) (Nat.not_lt_of_ge bad))
  let g := { (h.setCell a .free) with freeCount := h.freeCount + 1 }
  have eq : g.getCell a = .free := getCell_setCell_self h lt _
  apply im.update (g := g) busy (fun _ ne => getCell_setCell_ne h ne .free)
  · rw [eq,extent]; exact Nat.zero_le _
  · rfl
  · intros; rfl
  · rw [eq]; trivial

#trjitt_verify_axioms Image.release

def fieldWords (b : ByteArray) (p : Nat) (hdr : UInt64) :=
  (List.range (unpackObjNumScanFields hdr).toNat).map fun j =>
    baReadU64LE b (p + 8*(j+1))

theorem Image.scan (im : Image h b u ρ) (live : h.getCell a = .live n (.ctor t fs)) :
    fieldWords b (ρ a).toNat (baReadU64LE b (ρ a).toNat) = fs.map (word ρ) := by
  obtain ⟨_,_,w,hd,f⟩ := im.ctor live
  rw [hd,fieldWords,header,(unpack_packSplitObjHdr ..).2.2.1,
    show fs.length.toUInt8.toNat = fs.length from Nat.mod_eq_of_lt w]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact (f i _ (List.getElem?_eq_getElem (by simpa using hj))).2

#trjitt_verify_axioms Image.scan

/-- Drop reads only physical words. A dead region is left untouched until
a later allocation. All data needed by the traversal comes from the slab. -/
def dropWord : Nat → ByteArray → UInt64 → ByteArray
  | 0, b, _ => b
  | k+1, b, x =>
    if isTaggedScalar x then b else
    let hdr := baReadU64LE b x.toNat
    if unpackObjRc hdr == 1 then
      (fieldWords b x.toNat hdr).foldl (dropWord k) b
    else baWriteU64LE b x.toNat (hdr - 1)

theorem fold_children (step : RcHeap → RcVal → Except RcFault RcHeap)
    (op : ByteArray → UInt64 → ByteArray)
    (sim : ∀ {h g b v}, Image h b u ρ → step h v = .ok g → Image g (op b (word ρ v)) u ρ)
    (im : Image h b u ρ) (ok : fs.foldlM step h = .ok g) :
    Image g ((fs.map (word ρ)).foldl op b) u ρ := by
  induction fs generalizing h b with
  | nil => cases ok; exact im
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases e : step h x with
    | error => rw [e] at ok; contradiction
    | ok j => rw [e] at ok; exact ih (sim im e) ok

#trjitt_verify_axioms fold_children

theorem Image.drop (im : Image h b u ρ) (ok : RcHeap.dropVal k h v = .ok g) :
    Image g (dropWord k b (word ρ v)) u ρ := by
  induction k generalizing h g v b with
  | zero =>
    cases v with
    | scalar => cases ok; exact im
    | ptr => contradiction
  | succ k ih =>
    cases v with
    | scalar x =>
      cases ok
      simpa only [dropWord,word,isTaggedScalar_tagScalar,↓reduceIte] using im
    | ptr j =>
      rw [RcHeap.dropVal] at ok
      cases e : h.getCell j with
      | free | reuseHole => simp [e] at ok
      | live n pl =>
        have s := im.stored j
        rw [e] at s
        cases pl with
        | pap | array => exact False.elim s
        | ctor tag xs =>
          obtain ⟨pos,lim,w,hd,_⟩ := s
          have busy : h.getCell j ≠ .free := by simp [e]
          simp only [e,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos),Bool.false_eq_true,
            ↓reduceIte,ObjPayload.childVals] at ok
          have rc : (unpackObjRc (baReadU64LE b (ρ j).toNat)).toNat = n := by
            rw [hd,header,(unpack_packSplitObjHdr ..).1]
            exact Nat.mod_eq_of_lt lim
          have test : (unpackObjRc (baReadU64LE b (ρ j).toNat) == 1) = (n == 1) := by
            apply Bool.eq_iff_iff.mpr
            rw [beq_iff_eq,beq_iff_eq,← UInt32.toNat_inj,rc]; rfl
          simp only [dropWord,word,im.ptr_even busy,Bool.false_eq_true,↓reduceIte,test]
          split at ok <;> rename_i one
          · rw [ite_eq_left one,im.scan e]
            exact fold_children (RcHeap.dropVal k) (dropWord k) (fun h eq => ih h eq)
              (im.release busy) ok
          · rw [ite_eq_right one,hd]
            cases ok
            have ne := mt beq_iff_eq.mpr one
            have pred : header n tag xs.length - 1 = header (n-1) tag xs.length := by
              have step := header_inc (t := tag) (n := n-1) (by omega) w
              rw [Nat.sub_add_cancel pos] at step
              rw [← step,UInt64.add_sub_cancel]
            rw [pred]
            exact im.changeRC e (by omega) (by omega)

#trjitt_verify_axioms Image.drop

/-- The logical limit excludes the masked guard bytes. -/
structure Slab (view : ArenaView) (u : Nat) : Prop where
  wf : view.wf = true
  power : ∃ k, view.maskPow2Minus1.toNat = 2^k - 1
  fits : u ≤ view.byteLen.toNat

theorem Slab.address {view : ArenaView} {x : UInt64} {d : UInt32} (s : Slab view u)
    (bound : x.toNat + d.toNat + 8 ≤ u) :
    view.maskedOff x d = x.toNat + d.toNat := by
  obtain ⟨wf,⟨k,pow⟩,fit⟩ := s
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  have := wf.2
  have := view.byteLen.toNat_lt
  rw [ArenaView.maskedOff,UInt64.toNat_and,UInt64.toNat_add,UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega),pow,Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]

#trjitt_verify_axioms Slab.address

theorem Image.load_field {view : ArenaView} (im : Image h view.bytes u ρ)
    (slab : Slab view u) (live : h.getCell a = .live n (.ctor t fs)) (atI : fs[i]? = some v) :
    view.readMasked .w64 true (ρ a) (8*(i+1)).toUInt32 = word ρ v := by
  obtain ⟨_,_,w,_,f⟩ := im.ctor live
  have fit := (im.place a (by simp [live])).2.2
  rw [live,extent,ObjPayload.nfields] at fit
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp atI
  have disp : (8*(i+1)).toUInt32.toNat = 8*(i+1) :=
    Nat.mod_eq_of_lt (by change 8*(i+1) < 2^32; omega)
  simp only [ArenaView.readMasked]
  rw [slab.address (by omega),disp]
  exact (f _ _ atI).2

#trjitt_verify_axioms Image.load_field

theorem Image.store_rc {view : ArenaView} (im : Image h view.bytes u ρ)
    (slab : Slab view u) (live : h.getCell a = .live n (.ctor t fs))
    (pos : 0 < k) (lim : k < 2^32) :
    Image (h.setCell a (.live k (.ctor t fs)))
      (view.writeMasked .w64 (ρ a) 0 (header k t fs.length)).bytes u ρ := by
  have fit := (im.place a (by simp [live])).2.2
  rw [live,extent,ObjPayload.nfields] at fit
  simp only [ArenaView.writeMasked]
  rw [slab.address (by change (ρ a).toNat + 0 + 8 ≤ u; omega)]
  exact im.changeRC live pos lim

#trjitt_verify_axioms Image.store_rc

end Sinter.Cert.UpfrontGeneralAnfSim
