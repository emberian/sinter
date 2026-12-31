/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.Relators
import Sinter.Refine.WordNative
import Sinter.Ir.VReg

set_option autoImplicit false
namespace Sinter.Refine
open Sinter.Ir

/-- Width in words. Equality compares the backing arrays. Padding bits
are ordinary bits. Clients initialize them to zero and insert valid names. -/
structure BitSet (numWords : Nat) where
  words : Array UInt64
  hSize : words.size = numWords
  deriving DecidableEq

namespace BitSet
open Word Word.Ops
variable {n : Nat}

def empty (n : Nat) : BitSet n := ⟨Array.replicate n 0, Array.size_replicate ..⟩
instance : Inhabited (BitSet n) := ⟨empty n⟩

@[inline] def word (a : BitSet n) (i : Nat) (h : i < n) := a.words[i]'(a.hSize.symm ▸ h)

@[inline] def put (a : BitSet n) (i : Nat) (h : i < n) (v : UInt64) : BitSet n :=
  ⟨a.words.set i v (a.hSize.symm ▸ h), (Array.size_set ..).trans a.hSize⟩

theorem word_put (a : BitSet n) {i j : Nat} (hi : i < n) (hj : j < n) (v : UInt64) :
    (a.put i hi v).word j hj = if i = j then v else a.word j hj :=
  Array.getElem_set (a.hSize.symm ▸ hi) _

@[inline] def lane (r : VReg) : Fin 64 := ⟨r.toNat % 64, Nat.mod_lt _ (by decide)⟩

@[inline] def test (x : UInt64) (i : Fin 64) : Bool :=
  decide (((x >>> UInt64.ofNatLT i.val (Nat.lt_trans i.isLt (by decide))) % 2).toNat = 1)

theorem test_eq (x : UInt64) (i : Fin 64) : test x i = bit x.toNat i.val := by
  rw [test,UInt64.toNat_mod,UInt64.toNat_shiftRight,UInt64.toNat_ofNatLT,
      Nat.mod_eq_of_lt i.isLt,Nat.shiftRight_eq_div_pow]; rfl

@[inline] def mem (a : BitSet n) (r : VReg) : Bool :=
  if h : r.toNat / 64 < n then test (a.word _ h) (lane r) else false

instance : Membership VReg (BitSet n) := ⟨fun a r => a.mem r = true⟩
instance : Abstract (BitSet n) (VReg → Prop) := ⟨fun a r => r ∈ a⟩

@[inline] private def change (f : UInt64 → UInt64 → UInt64) (a : BitSet n) (r : VReg) :=
  if h : r.toNat / 64 < n then a.put _ h (f (a.word _ h) (mask (lane r))) else a

private theorem lane_eq {r s : VReg} (h : r.toNat / 64 = s.toNat / 64) :
    (lane r).val = (lane s).val ↔ r = s := by
  constructor
  · intro e
    apply UInt16.toNat_inj.mp
    exact (Nat.mod_add_div r.toNat 64).symm.trans
      ((congr (congrArg Nat.add e) (congrArg (64 * ·) h)).trans (Nat.mod_add_div s.toNat 64))
  · exact fun e => congrArg (fun r => (lane r).val) e

@[simp] theorem mem_empty (n : Nat) (r : VReg) : r ∉ empty n := by
  change ¬mem _ _ = true
  unfold mem
  split
  · rw [test_eq,word,empty]; simp only [Array.getElem_replicate]
    rw [show (0 : UInt64).toNat = 0 by rfl,zero_bit]; exact Bool.false_ne_true
  · exact Bool.false_ne_true

variable [Ops]

@[inline] def insert (a : BitSet n) (r : VReg) := change bor a r
@[inline] def erase (a : BitSet n) (r : VReg) := change (fun x y => band x (inv y)) a r

theorem mem_insert (a : BitSet n) (r s : VReg) :
    s ∈ a.insert r ↔ s ∈ a ∨ (r = s ∧ r.toNat / 64 < n) := by
  change mem _ _ = true ↔ mem _ _ = true ∨ _
  unfold mem insert change
  by_cases hr : r.toNat / 64 < n
  · simp only [hr,dite_eq_left, and_true]
    by_cases eq : r.toNat / 64 = s.toNat / 64
    · have hs : s.toNat / 64 < n := eq ▸ hr
      rw [dite_eq_left hs,dite_eq_left hs,word_put,ite_eq_left eq,test_eq,test_eq,
          bit_bor _ _ (lane s).isLt,bit_mask,Bool.or_eq_true,decide_eq_true_eq,lane_eq eq]
      simp only [eq]
    · have ne : r ≠ s := fun h => eq (congrArg (fun r : VReg => r.toNat/64) h)
      split <;> simp only [word_put,ite_eq_right eq,ne,or_false]
  · rw [dite_eq_right hr]; simp only [hr,and_false,or_false]

theorem mem_erase (a : BitSet n) (r s : VReg) :
    s ∈ a.erase r ↔ s ∈ a ∧ r ≠ s := by
  change mem _ _ = true ↔ mem _ _ = true ∧ _
  unfold mem erase change
  by_cases hs : s.toNat / 64 < n
  · rw [dite_eq_left hs,dite_eq_left hs]
    by_cases eq : r.toNat / 64 = s.toNat / 64
    · have hr : r.toNat / 64 < n := eq.symm ▸ hs
      rw [dite_eq_left hr,word_put,ite_eq_left eq,test_eq,test_eq,bit_band _ _ (lane s).isLt,
          bit_inv _ (lane s).isLt,bit_mask,Bool.and_eq_true,Bool.not_eq_true',
          decide_eq_false_iff_not,lane_eq eq]
      simp only [eq]
    · have ne : r ≠ s := fun h => eq (congrArg (fun r : VReg => r.toNat/64) h)
      rw [and_iff_left ne]
      split
      · rw [word_put,ite_eq_right eq]
      · rfl
  · simp only [dite_eq_right hs,Bool.false_eq_true,false_and]

-- Reuse an unshared left buffer. Track changes in the same word loop.
private def merge (f : UInt64 → UInt64 → UInt64) (b : BitSet n) :
    (k : Nat) → k ≤ n → BitSet n → Bool → BitSet n × Bool
  | 0, _, a, d => (a,d)
  | k+1, h, a, d =>
    let old := a.word k h
    let v := f old (b.word k h)
    merge f b k (Nat.le_of_lt h) (a.put k h v) (d || decide (old ≠ v))

@[inline] def unionChanged (a b : BitSet n) := merge bor b n (Nat.le_refl _) a false
@[inline] def union (a b : BitSet n) := (a.unionChanged b).1
@[inline] def inter (a b : BitSet n) := (merge band b n (Nat.le_refl _) a false).1
@[inline] def sdiff (a b : BitSet n) := (merge (fun x y => band x (inv y)) b n (Nat.le_refl _) a false).1

omit [Ops] in
private theorem word_merge (f : UInt64 → UInt64 → UInt64) (a b : BitSet n)
    {i : Nat} (hi : i < n) (k : Nat) (h : k ≤ n) (d : Bool) :
    (merge f b k h a d).1.word i hi =
      if i < k then f (a.word i hi) (b.word i hi) else a.word i hi := by
  induction k generalizing a d with
  | zero => rw [merge,ite_eq_right (Nat.not_lt_zero _)]
  | succ k ih =>
    rw [merge,ih,word_put]
    by_cases e : k = i
    · subst i; rw [ite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl,ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right e]
      by_cases hi : i < k+1
      · rw [ite_eq_left hi, ite_eq_left ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).resolve_right (Ne.symm e))]
      · rw [ite_eq_right hi, ite_eq_right (fun lt => hi (Nat.lt_succ_of_lt lt))]

omit [Ops] in
private theorem merge_clean (f : UInt64 → UInt64 → UInt64) (a b : BitSet n)
    (k : Nat) (h : k ≤ n) (d : Bool) :
    (merge f b k h a d).2 = false ↔ d = false ∧
      ∀ i, ∀ hi : i < k, let bound := Nat.lt_of_lt_of_le hi h;
                          a.word i bound = f (a.word i bound) (b.word i bound) := by
  induction k generalizing a d with
  | zero =>
    exact ⟨fun e => ⟨e,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,fun h => h.1⟩
  | succ k ih =>
    rw [merge,ih,Bool.or_eq_false_iff,decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨hd,ok⟩,done⟩
      refine ⟨hd,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|e
      · specialize done i lt
        simp only [word_put,ite_eq_right (Ne.symm (Nat.ne_of_lt lt))] at done
        exact done
      · subst i; exact Decidable.of_not_not ok
    · rintro ⟨hd,ok⟩
      refine ⟨⟨hd,fun ne => ne (ok k (Nat.lt_succ_self _))⟩,fun i hi => ?_⟩
      simp only [word_put,ite_eq_right (Ne.symm (Nat.ne_of_lt hi))]
      exact ok i (Nat.lt_succ_of_lt hi)

theorem unionChanged_false (a b : BitSet n) :
    (a.unionChanged b).2 = false ↔ ∀ i, ∀ hi : i < n,
      a.word i hi = (a.union b).word i hi := by
  unfold union unionChanged
  simp only [merge_clean,true_and]
  constructor <;> intro h i hi
  · rw [word_merge,ite_eq_left hi]; exact h i hi
  · specialize h i hi
    rw [word_merge,ite_eq_left hi] at h
    exact h

theorem mem_union (a b : BitSet n) (r : VReg) : r ∈ a.union b ↔ r ∈ a ∨ r ∈ b := by
  change mem _ _ = true ↔ mem _ _ = true ∨ mem _ _ = true
  unfold mem union unionChanged
  split
  · rename_i h
    rw [word_merge,ite_eq_left h,test_eq,test_eq,test_eq,bit_bor _ _ (lane r).isLt,Bool.or_eq_true]
  · decide

theorem mem_inter (a b : BitSet n) (r : VReg) : r ∈ a.inter b ↔ r ∈ a ∧ r ∈ b := by
  change mem _ _ = true ↔ mem _ _ = true ∧ mem _ _ = true
  unfold mem inter
  split
  · rename_i h
    rw [word_merge,ite_eq_left h,test_eq,test_eq,test_eq,bit_band _ _ (lane r).isLt,Bool.and_eq_true]
  · decide

theorem mem_sdiff (a b : BitSet n) (r : VReg) : r ∈ a.sdiff b ↔ r ∈ a ∧ r ∉ b := by
  change mem _ _ = true ↔ mem _ _ = true ∧ ¬mem _ _ = true
  unfold mem sdiff
  split
  · rename_i h
    rw [word_merge,ite_eq_left h,test_eq,test_eq,test_eq,bit_band _ _ (lane r).isLt,
      bit_inv _ (lane r).isLt,Bool.and_eq_true,Bool.not_eq_true', Bool.not_eq_true]
  · decide

variable {α : Type}
private def foldWordSpec (f : α → Nat → α) : Nat → UInt64 → α → α
  | 0, _, z => z
  | k+1, w, z => if w = 0 then z else foldWordSpec f k (blsr w) (f z (ctz w))

-- Both offsets are residues in the register domain. Move the word
-- base out of the inner loop and perform the addition at that width.
@[specialize] private def foldWord (f : α → VReg → α) (base : VReg) : Nat → UInt64 → α → α
  | 0, _, z => z
  | k+1, w, z => if w = 0 then z else
    foldWord f base k (blsr w) (f z ((ctz w).toUInt16 + base))

private theorem foldWord_eq (f : α → VReg → α) (base k : Nat) (w : UInt64) (z : α) :
    foldWord f base.toUInt16 k w z =
      foldWordSpec (fun acc i => f acc (i + base).toUInt16) k w z := by
  induction k generalizing w z with
  | zero => rfl
  | succ k ih =>
    rw [foldWord,foldWordSpec]
    split
    · rfl
    rw [ih]
    simp only [Nat.toUInt16_eq,UInt16.ofNat_add]

@[inline] private def wordBase (j : Nat) : VReg := 64 * j.toUInt16

omit [Ops] in
private theorem wordBase_eq (j : Nat) : wordBase j = (64*j).toUInt16 := by
  exact (UInt16.ofNat_mul 64 j).symm

-- Pass ownership of the accumulator through both loops. Recursing
-- underneath foldWord keeps a borrowed reference to the initial value,
-- forcing a copy of a dense table on the first update in each row.
@[specialize] private def foldWords (a : BitSet n) (f : α → VReg → α) :
    (k : Nat) → k ≤ n → α → α
  | 0, _, z => z
  | k+1, h, z =>
    -- Derive the ascending index from the remaining length. Only the
    -- register base wraps, never the word index into the backing array.
    let j := n - 1 - k
    have hj : j < n := Nat.lt_of_le_of_lt (Nat.sub_le ..)
      (Nat.sub_lt (Nat.zero_lt_of_lt (show k < n from h)) (by decide))
    let next := foldWord f (wordBase j) 64 (a.word j hj) z
    foldWords a f k (Nat.le_of_lt h) next

/-- Ascending register order. One zero test per word and one CTZ/BLSR
pair per live register. The 16-bit register domain spans at most 1024 words. -/
@[inline] def foldSetBits (a : BitSet n) (f : α → VReg → α) (z : α) : α :=
  foldWords a f n (Nat.le_refl _) z

-- Visit high bits first for MIN tie breaking. Non-tail recursion is
-- confined to one word, so its depth is at most 64.
@[specialize] private def reverseWord (f : α → VReg → α) (base : VReg) :
    Nat → UInt64 → α → α
  | 0, _, z => z
  | k+1, w, z => if w = 0 then z else
    f (reverseWord f base k (blsr w) z) (base + (ctz w).toUInt16)

@[specialize] private def reverseWords (a : BitSet n) (f : α → VReg → α) :
    (k : Nat) → k ≤ n → α → α
  | 0, _, z => z
  | k+1, h, z => reverseWords a f k (Nat.le_of_lt h) (reverseWord f (wordBase k) 64 (a.word k h) z)

@[inline] def foldSetBitsDesc (a : BitSet n) (f : α → VReg → α) (z : α) : α :=
  reverseWords a f n (Nat.le_refl _) z

private theorem foldWord_iff (f : α → Nat → α) (P : α → Prop) (Q : Nat → Prop)
    (step : ∀ z i, P (f z i) ↔ P z ∨ Q i) (w : UInt64) (z : α) (k : Nat)
    (fuel : ∀ i < 64, bit w.toNat i = true → 64 ≤ i + k) :
    P (foldWordSpec f k w z) ↔ P z ∨ ∃ i < 64, bit w.toNat i = true ∧ Q i := by
  induction k generalizing w z with
  | zero =>
    exact ⟨Or.inl, fun h => h.elim id fun ⟨i,lt,b,_⟩ => (Nat.not_lt_of_le (fuel i lt b) lt).elim⟩
  | succ k ih =>
    rw [foldWordSpec]
    split
    · subst w
      simp only [show (0 : UInt64).toNat = 0 by rfl,zero_bit,Bool.false_eq_true,
        false_and,and_false,exists_false,or_false]
    · rename_i hw
      obtain ⟨lt,b,least⟩ := ctz_spec hw
      have enough (i : Nat) (hi : i < 64) (hb : bit (blsr w).toNat i = true) : 64 ≤ i+k := by
        have h := fuel _ lt b
        rw [Nat.add_succ, ← Nat.succ_add] at h
        exact Nat.le_trans h (Nat.add_le_add_right ((bit_blsr hw hi).mp hb).2 k)
      rw [ih _ _ enough,step]
      constructor
      · rintro ((p|q)|⟨i,hi,bi,q⟩)
        · exact .inl p
        · exact .inr ⟨_,lt,b,q⟩
        · exact .inr ⟨_,hi,((bit_blsr hw hi).mp bi).1,q⟩
      · rintro (p|⟨i,hi,bi,q⟩)
        · exact .inl (.inl p)
        rcases Nat.eq_or_lt_of_le (least i bi) with e|l
        · exact .inl (.inr (e.symm ▸ q))
        · exact .inr ⟨i,hi,(bit_blsr hw hi).mpr ⟨bi,l⟩,q⟩

private theorem foldWords_iff (a : BitSet n) (f : α → VReg → α) (z : α)
    (P : α → Prop) (Q : VReg → Prop) (step : ∀ z r, P (f z r) ↔ P z ∨ Q r)
    (k start : Nat) (h : start+k = n) (hk : k ≤ n) :
    P (foldWords a f k hk z) ↔ P z ∨ ∃ j, ∃ hj : j < n, start ≤ j ∧ ∃ i < 64,
      bit (a.word j hj).toNat i = true ∧ Q (i + 64*j).toUInt16 := by
  induction k generalizing start z with
  | zero =>
    exact ⟨Or.inl,fun p => p.elim id fun ⟨_,hj,ge,_⟩ => (Nat.not_lt_of_le (h ▸ ge) hj).elim⟩
  | succ k ih =>
    have hs : start < n := h ▸ Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)
    have pos : n - 1 - k = start := by
      rw [← h,Nat.add_succ,Nat.succ_sub_one,Nat.add_sub_cancel]
    simp only [foldWords,pos,wordBase_eq]
    rw [ih (start := start + 1) (h := (Nat.succ_add start k).trans h),foldWord_eq,foldWord_iff _ P (fun i => Q (i + 64*start).toUInt16)
      (fun z _ => step z _) _ _ _ (fun i _ _ => Nat.le_add_left _ i)]
    constructor
    · rintro ((p|q)|⟨j,hj,ge,q⟩)
      · exact .inl p
      · exact .inr ⟨start,hs,Nat.le_refl _,q⟩
      · exact .inr ⟨j,hj,Nat.le_of_lt ge,q⟩
    · rintro (p|⟨j,hj,ge,q⟩)
      · exact .inl (.inl p)
      rcases Nat.eq_or_lt_of_le ge with e|lt
      · subst j; exact .inl (.inr q)
      · exact .inr ⟨_,hj,lt,q⟩

theorem foldSetBits_iff (a : BitSet n) (width : n ≤ 1024) (f : α → VReg → α) (z : α)
    (P : α → Prop) (Q : VReg → Prop) (step : ∀ z r, P (f z r) ↔ P z ∨ Q r) :
    P (a.foldSetBits f z) ↔ P z ∨ ∃ r ∈ a, Q r := by
  rw [foldSetBits,foldWords_iff a f z P Q step n 0 (Nat.zero_add _)]
  simp only [Nat.zero_le,true_and]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨j,hj,i,hi,b,q⟩
    have lt : i + 64*j < 2^16 := by
      rw [Nat.add_comm]
      have h := Nat.mul_le_mul_left 64 (Nat.lt_of_lt_of_le hj width)
      rw [Nat.mul_succ] at h
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h
    have e : (i+64*j).toUInt16.toNat = i+64*j := Nat.mod_eq_of_lt lt
    refine ⟨_,?_,q⟩
    change mem _ _ = true
    simp only [mem,lane,e,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hi,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      dite_eq_left hj,test_eq,b]
  · rintro ⟨r,m,q⟩
    change mem _ _ = true at m
    unfold mem at m
    split at m
    · rename_i h
      rw [test_eq] at m
      refine ⟨_,h,_,(lane r).isLt,m,?_⟩
      rw [lane]; dsimp only
      rw [Nat.mod_add_div, show r.toNat.toUInt16 = r from UInt16.toNat_inj.mp (Nat.mod_eq_of_lt r.toNat_lt)]
      exact q
    · contradiction

theorem foldSetBits_mem (a : BitSet n) (width : n ≤ 1024) (r : VReg) :
    r ∈ a.foldSetBits (fun xs x => x :: xs) [] ↔ r ∈ a := by
  rw [foldSetBits_iff a width _ _ (fun xs => r ∈ xs) (r = ·)
    (fun _ _ => List.mem_cons.trans or_comm)]
  exact ⟨fun h => h.elim (fun h => (List.not_mem_nil h).elim) fun ⟨_,m,e⟩ => e.symm ▸ m,
    fun h => .inr ⟨r,h,rfl⟩⟩

end BitSet

def SetBitSetRel {n : Nat} : Rel (VReg → Prop) (BitSet n) :=
  fun s b => ∀ r, s r ↔ r ∈ b

def ListBitSetRel {n : Nat} : Rel (List VReg) (BitSet n) :=
  fun xs => SetBitSetRel (· ∈ xs)

abbrev U32Table := Array UInt32
namespace U32Table
def infinity : UInt32 := 0xffffffff
def empty (n : Nat) : U32Table := Array.replicate n infinity

@[inline] def lookup (t : U32Table) (i : Nat) : Option Nat :=
  if h : i < t.size then
    let d := t[i]
    if d = infinity then none else some d.toNat
  else none

instance : Abstract U32Table (Nat → Option Nat) := ⟨lookup⟩

theorem lookup_empty (n i : Nat) : lookup (empty n) i = none := by
  unfold lookup empty
  split
  · simp only [Array.getElem_replicate,↓reduceIte]
  · rfl

theorem lookup_set (t : U32Table) (i : Nat) (h : i < t.size) (v : UInt32) (j : Nat) :
    lookup (t.set i v h) j =
      if i = j then (if v = infinity then none else some v.toNat) else lookup t j := by
  by_cases e : i = j
  · subst j; simp only [lookup,Array.size_set,h,↓reduceDIte,Array.getElem_set_self,↓reduceIte]
  · simp only [lookup,Array.size_set,e,↓reduceIte,Array.getElem_set]
end U32Table

-- Use decidable equality directly. The default ordered BEq instance
-- for machine integers imports choice through the order hierarchy.
local instance : BEq VReg := ⟨fun x y => decide (x = y)⟩

/-- Lookup semantics, including missing keys, with no ordering constraint. -/
def MapFlatTableRel : Rel (List (VReg × Nat)) U32Table :=
  fun xs t => ∀ r : VReg, xs.lookup r = ⟦t⟧ r.toNat

theorem map_empty (n : Nat) : MapFlatTableRel [] (U32Table.empty n) :=
  fun _ => (U32Table.lookup_empty _ _).symm

theorem map_insert {xs : List (VReg × Nat)} {t : U32Table}
    (rel : MapFlatTableRel xs t) (r : VReg) (h : r.toNat < t.size) (v : UInt32)
    (ok : v ≠ U32Table.infinity) :
    MapFlatTableRel ((r,v.toNat) :: xs) (t.set r.toNat v h) := by
  intro s
  change _ = U32Table.lookup _ _
  rw [U32Table.lookup_set,ite_eq_right ok,List.lookup_cons]
  change (match decide (s = r) with | true => _ | false => _) = _
  by_cases e : s = r
  · subst s; rw [ite_eq_left rfl,decide_eq_true (Eq.refl r)]
  · rw [ite_eq_right (fun eq => e (UInt16.toNat_inj.mp eq.symm)),decide_eq_false e]
    exact rel s

end Sinter.Refine
