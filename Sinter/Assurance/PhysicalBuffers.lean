/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalLease

/-! Dynamic storage has two size words and a variable-length initialized
prefix. Capacity is in bytes for ByteArray and in words for arrays and limbs.
A unique update may reuse its interval. A copy needs a fresh interval. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.HeapSim
open Ir Ir.Slab Perceus Cert Cert.LogicalRelation
open HeapInjection (Injection storeWords)
variable {w t : World} {v u : ArenaView} {ρ σ : Injection} {h : RcHeap}
  {p : UInt64} {a n cap : Nat} {pl : ObjPayload}

def putBytes (x : ByteArray) (i : Nat) : List UInt8 → ByteArray
  | [] => x
  | b::bs => putBytes (x.set! i b) (i+1) bs

theorem put_size (x : ByteArray) (i : Nat) (bs : List UInt8) :
    (putBytes x i bs).size = x.size := by
  induction bs generalizing x i with
  | nil => rfl
  | cons b bs ih => rw [putBytes,ih,ByteArray.size_set!]

theorem put_frame (x : ByteArray) (i j : Nat) (bs : List UInt8)
    (outside : j < i ∨ i+bs.length ≤ j) :
    (putBytes x i bs).get! j = x.get! j := by
  induction bs generalizing i x with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons] at outside
    rw [putBytes,ih _ _ (by omega)]
    change (x.data.setIfInBounds i b)[j]! = x.data[j]!
    by_cases hi : i < x.size
    · by_cases hj : j < x.size
      · simp [Array.setIfInBounds,hi,hj,show i ≠ j by omega]
      · have hj' : ¬ j < (x.data.setIfInBounds i b).size := by rw [Array.size_setIfInBounds]; exact hj
        rw [getElem!_neg _ j hj',getElem!_neg _ j hj]
    · simp [Array.setIfInBounds,hi]

theorem put_read (x : ByteArray) (i : Nat) {j : Nat} {y : UInt8} {bs : List UInt8}
    (fit : i+bs.length ≤ x.size) (hit : bs[j]? = some y) :
    (putBytes x i bs).get! (i+j) = y := by
  induction bs generalizing x i j with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.length_cons] at fit
    cases j with
    | zero =>
      cases hit
      rw [putBytes,Nat.add_zero,put_frame _ _ _ _ (.inl (by omega))]
      change (x.data.setIfInBounds i y)[i]! = y
      simp [Array.setIfInBounds,show i < x.size by omega]
    | succ j =>
      rw [putBytes,show i+(j+1) = i+1+j by omega]
      exact ih _ _ (by rw [ByteArray.size_set!]; omega) hit

inductive Data where
  | array (vs : List RcVal) (words : AbiWords)
  | bytes (xs : List UInt8)
  | magnitude (tag : UInt16) (limbs : AbiWords)

namespace Data
def tag : Data → UInt16
  | .array .. => arrayObjTag
  | .bytes .. => byteArrayTag
  | .magnitude t _ => t

def payload : Data → ObjPayload
  | .array vs _ => .array vs
  | .bytes xs => .array (xs.map fun x => .scalar x.toUInt64)
  | .magnitude t xs => .ctor t (xs.map RcVal.scalar)

def valid (w : World) (σ : Injection) : Data → Prop
  | .array vs words => EncodedList w σ vs words
  | .bytes _ => True
  | .magnitude t _ => t = bigNatObjTag ∨ t = bigNegObjTag

def len : Data → Nat
  | .array _ ws | .magnitude _ ws => ws.length
  | .bytes xs => xs.length

def stride : Data → Nat
  | .bytes _ => 1
  | _ => 8

def block (d : Data) : LogicalRelation.Block := {tag := d.tag, scan := [], raw := []}

def span (d : Data) (cap : Nat) := 24 + cap*d.stride

def store (d : Data) (x : ByteArray) (off : Nat) : ByteArray :=
  match d with
  | .array _ ws | .magnitude _ ws => storeWords x off ws
  | .bytes xs => putBytes x off xs

def init (d : Data) (v : ArenaView) (p : UInt64) (cap : Nat) : ArenaView :=
  let head := storeWords v.bytes p.toNat [hdr d.block 1,d.len.toUInt64,cap.toUInt64]
  {v with bytes := d.store head (p.toNat+24)}

theorem shape (d : Data) (v : ArenaView) (p : UInt64) (cap : Nat) :
    Shape v (d.init v p cap) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  cases d <;> simp only [init,store,put_size,HeapInjection.storeWords_size]

theorem store_away (d : Data) (x : ByteArray) (off i : Nat)
    (away : i < off ∨ off+d.len*d.stride ≤ i) : (d.store x off).get! i = x.get! i := by
  cases d with
  | bytes xs => exact put_frame _ _ _ _ (by simp [len,stride] at away; exact away)
  | array _ ws | magnitude _ ws =>
    exact words_away _ _ _ _ (by simp [len,stride] at away; omega)

variable {d : Data}

theorem away (le : d.len ≤ cap) (v : ArenaView) (i : Nat)
    (outside : i < p.toNat ∨ p.toNat+d.span cap ≤ i) :
    (d.init v p cap).bytes.get! i = v.bytes.get! i := by
  have size := Nat.mul_le_mul_right d.stride le
  unfold span at outside
  simp only [init]
  rw [store_away _ _ _ _ (by omega),words_away _ _ _ _ (by simp; omega)]

theorem prefix_read (fit : p.toNat+d.span cap ≤ v.bytes.size) :
    Stored (d.init v p cap) p [hdr d.block 1,d.len.toUInt64,cap.toUInt64] := by
  let ws := [hdr d.block 1,d.len.toUInt64,cap.toUInt64]
  let z := writeWords v p.toNat ws
  have sh : Shape z (d.init v p cap) :=
    ⟨rfl,rfl,rfl,by rw [(d.shape ..).size]; exact (HeapInjection.storeWords_size ..).symm⟩
  have same : Same z (d.init v p cap) p.toNat (p.toNat+24) :=
    fun i _ lt => d.store_away _ _ _ (.inl lt)
  have bound : p.toNat+8*ws.length ≤ v.bytes.size := by unfold span at fit; simp [ws]; omega
  apply same.stored sh (Nat.le_refl _) (by simp)
  · simp only [z,writeWords,HeapInjection.storeWords_size]; unfold span at fit; omega
  · exact stored_of_reads (by simp only [z,writeWords,HeapInjection.storeWords_size]; exact bound)
      (fun _ _ hx => HeapInjection.storeWords_read bound hx)

theorem image (fit : p.toNat+d.span cap ≤ v.bytes.size) :
    Stored (d.init v p cap) p (d.block.words 1) := by
  intro i y eq
  cases i with
  | zero => exact prefix_read fit 0 y eq
  | succ i => change ([] : AbiWords)[i]? = some y at eq; simp at eq

theorem word_data {xs : AbiWords} (size : d.len ≤ cap) (strideEq : d.stride = 8)
    (lenEq : d.len = xs.length)
    (words : ∀ x i, d.store x i = storeWords x i xs)
    (fit : p.toNat+d.span cap ≤ v.byteLen.toNat) (bound : v.byteLen.toNat ≤ v.bytes.size) :
    Stored (d.init v p cap) (p+24) xs := by
  rw [span,strideEq] at fit
  have lt := v.byteLen.toNat_lt
  have off : (p+24).toNat = p.toNat+24 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change p.toNat+24 < 2^64; omega)
  apply stored_of_reads
  · rw [(d.shape ..).size,off]; omega
  intro i y eq
  simp only [init,words,off]
  exact HeapInjection.storeWords_read (by rw [HeapInjection.storeWords_size]; omega) eq

theorem payload_init (good : d.valid w σ) (size : d.len ≤ cap) (sh : Shape w.heap v)
    (ok : HeapOK w) (atHeap : t.heap = d.init v p cap) (keep : Boxes w t)
    (fit : p.toNat+d.span cap ≤ w.heap.byteLen.toNat)
    (space : ∀ q c, t.At q c → p < q → p.toNat+d.span cap ≤ q.toNat) :
    Payload t p σ d.block d.payload := by
  have bound : v.byteLen.toNat ≤ v.bytes.size := by rw [sh.len,sh.size]; exact capacity ok
  have room : p.toNat+d.span cap ≤ v.byteLen.toNat := by rw [sh.len]; exact fit
  have pref := prefix_read (Nat.le_trans room bound)
  have pos : 1 ≤ d.stride := by cases d <;> simp [stride]
  have limit := w.heap.byteLen.toNat_lt
  have ge := Nat.mul_le_mul_left cap pos
  have l : cap < 2^64 := by unfold span at fit; omega
  have buf : Buffer t p d.block d.len d.stride := by
    have lenRead : baReadU64LE (d.init v p cap).bytes (p.toNat+8) = d.len.toUInt64 :=
      (pref 1 _ rfl).1
    have capRead : baReadU64LE (d.init v p cap).bytes (p.toNat+16) = cap.toUInt64 :=
      (pref 2 _ rfl).1
    unfold Buffer
    rw [atHeap,lenRead,capRead,(d.shape ..).len,sh.len,
      show cap.toUInt64.toNat = cap from Nat.mod_eq_of_lt l,
      show d.len.toUInt64.toNat = d.len from Nat.mod_eq_of_lt (by omega)]
    simp only [span,← Nat.add_assoc] at fit space
    exact ⟨rfl,rfl,size,fit,space⟩
  cases d with
  | array vs ws =>
    have len : ws.length = vs.length := encoded_length good
    refine .inl ⟨rfl,?_,ws,encoded_frame keep (fun _ _ => rfl) good,?_⟩
    · rw [← len]; exact buf
    · rw [atHeap]; exact word_data size rfl rfl (fun _ _ => rfl) room bound
  | magnitude tag ws =>
    refine ⟨rfl,?_⟩
    change tag = bigNatObjTag ∨ tag = bigNegObjTag at good
    rw [ite_eq_left good]
    exact ⟨ws,rfl,buf,by rw [atHeap]; exact word_data size rfl rfl (fun _ _ => rfl) room bound⟩
  | bytes xs =>
    refine .inr (.inl ⟨rfl,by rw [List.length_map]; exact buf,?_⟩)
    intro i x hx
    rw [List.getElem?_map] at hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    have hi := (List.getElem?_eq_some_iff.mp hy).choose
    simp only [span,stride,len] at room size
    refine ⟨y,rfl,?_⟩
    rw [atHeap,byte_get _ (by rw [(shape ..).size]; omega)]
    exact congrArg some (put_read _ _ (by rw [HeapInjection.storeWords_size]; omega) hy)

theorem allocate (im : Physical h ρ w) (slot : Slot w p (d.span cap))
    (fr : Fresh h ρ p) (f : Intact w v) (size : d.len ≤ cap)
    (good : d.valid w (HeapInjection.extend ρ h p.toNat)) :
    let t := publish w (d.init v p cap) p d.block
    Physical (h.allocFresh d.payload).2 (HeapInjection.extend ρ h p.toNat) t ∧
    Preserved w.views t.views := by
  have fits : d.block.bytes ≤ d.span cap := by change 8 ≤ 24 + _; omega
  have edges : Edges w d.block :=
    ⟨rfl,by change 0 < 256; decide,by change 0 < 256; decide,fun _ mem => False.elim (by
      change _ ∈ ([] : AbiWords) at mem; simp at mem),fun _ _ => Nat.zero_le _⟩
  have intact : Intact w (d.init v p cap) := by
    refine ⟨f.1.trans (shape ..),?_⟩
    intro q c hq hi cov
    apply (f.2 _ _ hq hi cov).trans
    intro i lo lt
    have := slot.apart _ _ hq hi cov
    exact away size v i (by omega)
  have limit : p.toNat+d.span cap ≤ v.bytes.size := by
    rw [f.1.size]; exact Nat.le_trans slot.fit (capacity im.valid)
  refine slot.physical im fits edges intact (image limit) (fr.insert d.payload)
    (payload_init good size f.1 im.valid rfl
      (fun _ _ hit _ _ _ => at_publish.mpr (.inr hit)) slot.fit ?_)
  intro q c hq lt
  rw [UInt64.lt_iff_toNat_lt] at lt
  rcases at_publish.mp hq with ⟨rfl,_⟩ | old
  · omega
  · have := slot.apart _ _ old _ (.inl rfl); omega

/-- An exclusive buffer update can change length and all initialized
elements. The capacity word reserves the same interval on both sides. -/
theorem unique (im : Physical h ρ w) (live : h.getCell a = .live 1 pl)
    (atP : w.At (ρ a) d.block) (buf : Buffer w (ρ a) d.block n d.stride)
    (capEq : (baReadU64LE w.heap.bytes ((ρ a).toNat+16)).toNat = cap)
    (good : d.valid w ρ) (size : d.len ≤ cap) :
    let t := update w (d.init w.heap (ρ a) cap)
    let g := {h.setCell a (.live 1 d.payload) with reuseHits := h.reuseHits+1}
    Physical g ρ t ∧ Preserved w.views t.views := by
  let x := ρ a
  let v := d.init w.heap x cap
  let t := update w v
  let g := {h.setCell a (.live 1 d.payload) with reuseHits := h.reuseHits+1}
  have ok := im.valid
  obtain ⟨c,hc,rc,_⟩ := im.cells _ _ _ live
  have eq := ok.unique _ _ _ atP hc
  rw [← eq] at rc
  have sh : Shape w.heap v := shape ..
  have fit : x.toNat+d.span cap ≤ w.heap.byteLen.toNat := by
    rw [span,← Nat.add_assoc,← capEq]; exact buf.2.2.2.1
  have sep : ∀ q c, w.At q c → x < q → x.toNat+d.span cap ≤ q.toNat := by
    rw [span,← Nat.add_assoc,← capEq]; exact buf.2.2.2.2
  have stable (q c) (hq : w.At q c) (ne : x ≠ q) (hi) (cov : Covers w q c hi) :
      Same w.heap v q.toNat hi := by
    intro i lo lt
    apply away size
    rcases Nat.lt_or_gt_of_ne (mt UInt64.toNat_inj.mp ne) with less | more
    · exact .inr (Nat.le_trans (sep _ _ hq less) lo)
    · exact .inl (Nat.lt_of_lt_of_le lt ((cov.bounds ok hq).2.2 _ _ atP more))
  have img (q c) (hq : w.At q c) : Stored v q (c.words (w.rc q c)) := by
    by_cases e : x = q
    · subst q
      rw [← ok.unique _ _ _ atP hq,show w.rc x d.block = 1 from rc]
      exact image (Nat.le_trans fit (capacity ok))
    · apply (stable _ _ hq e _ (.inl rfl)).stored sh (Nat.le_refl _) _
        (Nat.le_trans (ok.bounds _ _ hq).2.2.1 (capacity ok)) (ok.image _ _ hq)
      simp [Block.words,Block.bytes,Nat.add_comm]
  obtain ⟨post,frame⟩ := reframe ok sh ok.roots
    (fun q c hq loc => by simpa [World.rc,loc] using ok.count _ _ hq loc) img
  have busy (i) (hi : g.getCell i ≠ .free) : h.getCell i ≠ .free := by
    by_cases e : a = i
    · subst i; simp [live]
    · exact (show g.getCell i = h.getCell i from getCell_setCell_ne _ e _) ▸ hi
  refine ⟨⟨post,fun i j hi hj => im.distinct _ _ (busy _ hi) (busy _ hj),?_⟩,frame⟩
  intro i k d' hd
  by_cases e : a = i
  · subst i
    rw [show g.getCell a = .live 1 d.payload from getCell_setCell_self h (live_implies_lt_size h live) _] at hd
    cases hd
    exact ⟨_,atP,rc,payload_init good size (.refl _) ok rfl (fun _ _ hit _ _ _ => hit) fit sep⟩
  · rw [show g.getCell i = h.getCell i from getCell_setCell_ne _ e _] at hd
    obtain ⟨c,hit,count,pay⟩ := im.cells _ _ _ hd
    have ne : x ≠ ρ i := fun bad => e (im.distinct _ _ (by simp [live]) (by simp [hd]) bad)
    have body : BodyFrame w t (ρ i) c :=
      ⟨sh,fun _ _ y _ _ _ => y,fun hi cov j lo => stable _ _ hit ne hi cov j (by omega),
        fun _ cov => (cov.bounds ok hit).2.2⟩
    exact ⟨_,hit,count,body.payload ok (fun _ _ => rfl) pay⟩

/-- Shared COW consumes one owner and builds a separate initialized
record. The new data can name retained elements of the old record. -/
theorem copy (im : Physical h ρ w) (live : h.getCell a = .live (n+2) pl)
    (owned : 0 < w.owners (ρ a)) (u : ArenaView) (fuel : Nat) (d : Data) :
    ∃ (g : RcHeap) (t : World), RcHeap.dropVal (fuel+1) h (.ptr a) = .ok g ∧
      Allocator.invoke Runtime.procDropLazyIdx [ρ a] w.heap u = some (.returned 0 #[t.heap,u] []) ∧
      Physical g ρ t ∧ Preserved w.views t.views ∧
      ∀ p cap v, Slot t p (d.span cap) → Fresh g ρ p → Intact t v → d.len ≤ cap →
        d.valid t (HeapInjection.extend ρ g p.toNat) →
        let z := publish t (d.init v p cap) p d.block
        Physical (g.allocFresh d.payload).2 (HeapInjection.extend ρ g p.toNat) z ∧
        Preserved w.views z.views := by
  obtain ⟨g,t,drop,call,post,pres⟩ := release im live owned u fuel
  refine ⟨g,t,drop,call,post,pres,?_⟩
  intro q k z slot fr f le good
  obtain ⟨out,frame⟩ := allocate post slot fr f le good
  exact ⟨out,pres.trans frame⟩

end Data
end Sinter.Assurance.HeapSim
