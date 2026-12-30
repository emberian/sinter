/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.Rows

/-! Dense rows track the declared width. A malformed slot can still name
any UInt16. Keep those names in a separate, normally absent row so that
refinement needs no well-formedness hypothesis. -/
set_option autoImplicit false
namespace Sinter.Ir.WfFast
open Sinter.Refine

structure RegMask (w : Nat) where
  row : BitSet (min w 1024)
  extra : Option (BitSet 1024) := none
  deriving DecidableEq

variable {w : Nat}

def empty (w : Nat) : RegMask w := ⟨.empty _, none⟩
instance : Inhabited (RegMask w) := ⟨empty w⟩

private abbrev Extra := Option (BitSet 1024)
private def unpack (e : Extra) := e.getD (.empty 1024)
private def wrap (b : BitSet 1024) : Extra := if b = .empty 1024 then none else some b

private theorem unpack_wrap (b : BitSet 1024) : unpack (wrap b) = b := by
  unfold wrap
  split <;> simp_all [unpack]

private theorem wrap_empty : wrap (.empty 1024) = none := by simp [wrap]

@[inline] def insert (s : RegMask w) (r : VReg) : RegMask w :=
  if r.toNat / 64 < min w 1024 then {s with row := s.row.insert r}
  else {s with extra := wrap ((unpack s.extra).insert r)}

@[inline] def has (s : RegMask w) (r : VReg) :=
  if r.toNat / 64 < min w 1024 then s.row.mem r else s.extra.any (·.mem r)

def bits (w : Nat) : List VReg → RegMask w
  | [] => empty w
  | x :: xs => insert (bits w xs) x

private def high (w : Nat) (xs : List VReg) :=
  BitSet.pack 1024 (xs.filter fun r => !(r.toNat / 64 < min w 1024))

private theorem bound (r : VReg) : r.toNat / 64 < 1024 :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr r.toNat_lt

private theorem bits_eq (xs : List VReg) :
    bits w xs = ⟨BitSet.pack _ xs, wrap (high w xs)⟩ := by
  induction xs with
  | nil => simp only [bits,empty,high,List.filter_nil,BitSet.pack,List.foldr_nil,wrap_empty]
  | cons x xs ih =>
    rw [bits,ih,insert]
    by_cases h : x.toNat / 64 < min w 1024
    · simp only [h,↓reduceIte,high,List.filter_cons,decide_true,Bool.not_true,
        Bool.false_eq_true,BitSet.pack,List.foldr_cons]
    · have skip : BitSet.pack (min w 1024) (x :: xs) = BitSet.pack _ xs := by
        apply BitSet.ext_mem (Nat.min_le_right ..)
        intro r
        rw [BitSet.mem_pack,BitSet.mem_pack,List.mem_cons]
        by_cases e : r = x
        · subst r; simp [h]
        · simp [e]
      rw [skip]
      simp only [h,↓reduceIte,unpack_wrap,high,List.filter_cons,decide_false,
        Bool.not_false,BitSet.pack,List.foldr_cons]

private theorem mem_high (w : Nat) (xs : List VReg) (r : VReg) :
    r ∈ high w xs ↔ r ∈ xs ∧ ¬r.toNat / 64 < min w 1024 := by
  simp [high,BitSet.mem_pack,bound]

private theorem extra_mem (s : Extra) (r : VReg) :
    s.any (·.mem r) = true ↔ r ∈ unpack s := by
  cases s with
  | none => simp [unpack]
  | some _ => rfl

theorem has_bits (w : Nat) (xs : List VReg) : has (bits w xs) = xs.contains := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [bits_eq,has,List.contains_iff_mem]
  split
  next h => exact (BitSet.mem_pack _ xs r).trans (and_iff_left h)
  next h => rw [extra_mem,unpack_wrap,mem_high,and_iff_left h]

def union (a b : RegMask w) : RegMask w :=
  ⟨a.row.union b.row, if a.extra.isNone && b.extra.isNone then none
    else wrap ((unpack a.extra).union (unpack b.extra))⟩

def inter (a b : RegMask w) : RegMask w :=
  ⟨a.row.inter b.row, if a.extra.isNone || b.extra.isNone then none
    else wrap ((unpack a.extra).inter (unpack b.extra))⟩

private theorem absent (a : Extra) (h : a.isNone = true) (r : VReg) : r ∉ unpack a := by
  cases a <;> simp_all [unpack]

theorem bits_append (w : Nat) (xs ys : List VReg) :
    bits w (xs ++ ys) = union (bits w xs) (bits w ys) := by
  simp only [bits_eq,union]
  congr 1
  · apply BitSet.ext_mem (Nat.min_le_right ..)
    intro r
    simp only [BitSet.mem_union,BitSet.mem_pack,List.mem_append]
    exact ⟨fun ⟨ab,c⟩ => ab.imp (fun x => ⟨x,c⟩) (fun x => ⟨x,c⟩), fun h => h.elim (fun ⟨a,c⟩ => ⟨.inl a,c⟩) (fun ⟨b,c⟩ => ⟨.inr b,c⟩)⟩
  · have eq : high w (xs ++ ys) = (unpack (wrap (high w xs))).union (unpack (wrap (high w ys))) := by
      apply BitSet.ext_mem (Nat.le_refl _)
      intro r
      simp only [unpack_wrap,BitSet.mem_union,mem_high,List.mem_append]
      exact ⟨fun ⟨ab,c⟩ => ab.imp (fun x => ⟨x,c⟩) (fun x => ⟨x,c⟩), fun h => h.elim (fun ⟨a,c⟩ => ⟨.inl a,c⟩) (fun ⟨b,c⟩ => ⟨.inr b,c⟩)⟩
    rw [eq]
    split
    next h =>
      rw [← wrap_empty]
      apply congrArg wrap
      apply BitSet.ext_mem (Nat.le_refl _)
      intro r
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      simp [BitSet.mem_union,absent _ a,absent _ b]
    · rfl

theorem bits_filter (w : Nat) (xs ys : List VReg) :
    bits w (xs.filter ys.contains) = inter (bits w xs) (bits w ys) := by
  simp only [bits_eq,inter]
  congr 1
  · apply BitSet.ext_mem (Nat.min_le_right ..)
    intro r
    simp only [BitSet.mem_inter,BitSet.mem_pack,List.mem_filter,List.contains_iff_mem]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b,c⟩, fun ⟨⟨a,c⟩,b,_⟩ => ⟨⟨a,b⟩,c⟩⟩
  · have eq : high w (xs.filter ys.contains) =
        (unpack (wrap (high w xs))).inter (unpack (wrap (high w ys))) := by
      apply BitSet.ext_mem (Nat.le_refl _)
      intro r
      simp only [unpack_wrap,BitSet.mem_inter,mem_high,List.mem_filter,List.contains_iff_mem]
      exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b,c⟩, fun ⟨⟨a,c⟩,b,_⟩ => ⟨⟨a,b⟩,c⟩⟩
    rw [eq]
    split
    next h =>
      rw [← wrap_empty]
      apply congrArg wrap
      apply BitSet.ext_mem (Nat.le_refl _)
      intro r
      rcases Bool.or_eq_true_iff.mp h with a|b
      · simp [BitSet.mem_inter,absent _ a]
      · simp [BitSet.mem_inter,absent _ b]
    · rfl

end Sinter.Ir.WfFast
