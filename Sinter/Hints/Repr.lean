/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

/-! Certified representations. Only the executable projections survive erasure.
The sentinel is reserved in the encoder's image. No assumption is made about
what the ordinary decoder does on malformed input. -/

set_option autoImplicit false
namespace Sinter.Hints
open Sinter.Ir

structure BitPackedRepr (α : Type) where
  pack : α → UInt64
  unpack : UInt64 → Option α
  unpack_pack : ∀ x, unpack (pack x) = some x
  sentinel : UInt64
  sentinel_uninhabited : ∀ x, pack x ≠ sentinel

namespace BitPackedRepr
variable {α : Type} (r : BitPackedRepr α)

/-- A raw non-scanned word. In particular the payload retains bit 63. -/
@[inline] def packOption : Option α → UInt64
  | none => r.sentinel
  | some x => r.pack x

/-- Outer failure distinguishes bad payloads from a valid absent value. -/
@[inline] def unpackOption (w : UInt64) : Option (Option α) :=
  if w = r.sentinel then some none else (r.unpack w).map some

theorem unpackOption_packOption (x : Option α) :
    r.unpackOption (r.packOption x) = some x := by
  cases x <;> simp [packOption, unpackOption, r.sentinel_uninhabited, r.unpack_pack]

theorem packOption_injective {x y : Option α} (h : r.packOption x = r.packOption y) :
    x = y := by
  have he := congrArg r.unpackOption h
  simpa only [r.unpackOption_packOption, Option.some.injEq] using he

#trjitt_verify_axioms unpackOption_packOption
#trjitt_verify_axioms packOption_injective

/-- A high-bit flag and an eight-bit payload share a word. -/
def flaggedByte : BitPackedRepr (Bool × UInt8) where
  pack p := UInt64.ofNat ((if p.1 then 2^63 else 0) + p.2.toNat)
  unpack w :=
    if w.toNat < 256 then some (false, w.toUInt8)
    else if 2^63 ≤ w.toNat ∧ w.toNat < 2^63 + 256 then some (true, w.toUInt8)
    else none
  unpack_pack := by
    rintro ⟨b,x⟩
    have hx := x.toNat_lt
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_ofNat'] <;>
      split <;> try omega
    · congr 2
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_ofNat']
      omega
    · rw [ite_eq_left (by omega)]
      congr 2
      apply UInt8.toNat_inj.mp
      rw [UInt64.toNat_toUInt8, UInt64.toNat_ofNat']
      omega
  sentinel := 256
  sentinel_uninhabited := by
    rintro ⟨b,x⟩ h
    have hx := x.toNat_lt
    have he := congrArg UInt64.toNat h
    rw [UInt64.toNat_ofNat', show (256 : UInt64).toNat = 256 from rfl] at he
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> omega

theorem flaggedByte_roundtrip :
    flaggedByte.packOption (some (true, 37)) = 0x8000000000000025 ∧
    flaggedByte.unpackOption 256 = some none ∧ flaggedByte.unpackOption 257 = none :=
  ⟨rfl, rfl, rfl⟩

/-- #tooth A purported zero sentinel would erase an inhabited record. -/
theorem tooth_sentinel_collision :
    ¬ (∀ x, flaggedByte.pack x ≠ 0) :=
  fun h => h (false, 0) rfl

#trjitt_verify_axioms flaggedByte_roundtrip
#trjitt_verify_axioms tooth_sentinel_collision
end BitPackedRepr

/-- Field codecs may use several adjacent byte columns for a wider field. -/
structure ColumnarSoARepr (Rec : Type) (n : Nat) where
  project : Rec → Fin n → UInt8
  assemble : (Fin n → UInt8) → Rec
  inverse : ∀ x, assemble (project x) = x
  base : Fin n → UInt64

structure Columns (n : Nat) where
  rows : Nat
  views : Vector ArenaView n

@[inline] def Columns.view {n : Nat} (a : Columns n) (k : Fin n) : ArenaView :=
  a.views[k.val]

namespace ColumnarSoARepr
variable {Rec : Type} {n : Nat} (c : ColumnarSoARepr Rec n)

private def capacity (rows : Nat) := 2 ^ (Nat.log2 (rows - 1) + 1)

private def column (xs : Array Rec) (k : Fin n) : ArenaView :=
  let cap := capacity xs.size
  { basePtr := c.base k
    byteLen := xs.size.toUInt64
    maskPow2Minus1 := (cap - 1).toUInt64
    bytes := ⟨xs.map (fun x => c.project x k) ++ Array.replicate (cap - xs.size + 16) 0⟩ }

def toSoA (xs : Array Rec) : Columns n := ⟨xs.size, Vector.ofFn (c.column xs)⟩

/-- Check the physical address limit before materializing padded views. -/
def lower (xs : Array Rec) : Except Nat (Columns n) :=
  if capacity xs.size > 2^31 then .error xs.size
  else
    let a := c.toSoA xs
    if (List.finRange n).all (fun k => (a.view k).wf) then .ok a else .error xs.size

def get (a : Columns n) (i : Nat) : Option Rec :=
  if i < a.rows then some (c.assemble fun k => ((a.view k).bytes.data[i]?).getD 0)
  else none

def set (a : Columns n) (i : Nat) (x : Rec) : Columns n :=
  if i < a.rows then
    ⟨a.rows, Vector.ofFn fun k => { a.view k with
      bytes := ⟨(a.view k).bytes.data.setIfInBounds i (c.project x k)⟩ }⟩
  else a

def fromSoA (a : Columns n) : Array Rec :=
  Array.ofFn fun i : Fin a.rows =>
    c.assemble fun k => ((a.view k).bytes.data[i.val]?).getD 0

private theorem row (xs : Array Rec) (i : Nat) (hi : i < xs.size) :
    c.assemble (fun k => ((c.column xs k).bytes.data[i]?).getD 0) = xs[i] := by
  simpa [column, Array.getElem?_append, hi] using c.inverse xs[i]

theorem get_toSoA_eq (xs : Array Rec) (i : Nat) :
    c.get (c.toSoA xs) i = xs[i]? := by
  by_cases hi : i < xs.size
  · simp [get, toSoA, Columns.view, hi, c.row xs i hi]
  · simp [get, toSoA, Columns.view, hi, Array.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem fromSoA_toSoA (xs : Array Rec) : c.fromSoA (c.toSoA xs) = xs := by
  apply Array.ext (by simp [fromSoA, toSoA])
  intro i _ hi
  simpa [fromSoA, toSoA, Columns.view] using c.row xs i hi

/-- The converse holds on the canonical image, including padding and bases. -/
theorem toSoA_fromSoA (a : Columns n) (valid : ∃ xs, c.toSoA xs = a) :
    c.toSoA (c.fromSoA a) = a := by
  obtain ⟨xs,rfl⟩ := valid
  rw [fromSoA_toSoA]

private theorem set_column (xs : Array Rec) (i : Nat) (x : Rec) (hi : i < xs.size)
    (k : Fin n) :
    { c.column xs k with
      bytes := ⟨(c.column xs k).bytes.data.setIfInBounds i (c.project x k)⟩ } =
      c.column (xs.setIfInBounds i x) k := by
  simp only [column, Array.size_setIfInBounds, ArenaView.mk.injEq, true_and]
  congr 1
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_append, Array.size_map,
    Array.size_setIfInBounds, Array.getElem?_map]
  by_cases h : i = j
  · subst j; simp [hi]; omega
  · simp [h]

theorem set_toSoA_eq (xs : Array Rec) (i : Nat) (x : Rec) :
    c.set (c.toSoA xs) i x = c.toSoA (xs.setIfInBounds i x) := by
  by_cases hi : i < xs.size
  · simp only [set, toSoA, hi, ↓reduceIte, Array.size_setIfInBounds]
    apply congrArg (Columns.mk xs.size)
    apply Vector.ext
    intro k hk
    simpa [Columns.view] using c.set_column xs i x hi ⟨k,hk⟩
  · simp [set, toSoA, hi, Array.setIfInBounds, Nat.le_of_not_gt hi]

#trjitt_verify_axioms get_toSoA_eq
#trjitt_verify_axioms set_toSoA_eq
#trjitt_verify_axioms fromSoA_toSoA
#trjitt_verify_axioms toSoA_fromSoA

private theorem offset (xs : Array Rec) (k : Fin n) (i : Nat) (hi : i < xs.size)
    (bound : capacity xs.size ≤ 2^31) : (c.column xs k).maskedOff i.toUInt64 0 = i := by
  have hc : i < capacity xs.size := Nat.lt_of_le_of_lt (by omega : i ≤ xs.size - 1)
    Nat.lt_log2_self
  simp only [ArenaView.maskedOff, column, show (0 : UInt32).toUInt64 = 0 from rfl,
    UInt64.add_zero, UInt64.toNat_and, Nat.toUInt64]
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hc

/-- With checked capacity, the actual masked byte load and store select
the same row as the source array. No wraparound is required of clients. -/
theorem lower_sound {xs : Array Rec} {a : Columns n} (ok : c.lower xs = .ok a)
    (k : Fin n) (i : Nat) (hi : i < xs.size) (x : Rec) :
    (a.view k).wf = true ∧
    (a.view k).readMasked .w8 true i.toUInt64 0 = (c.project xs[i] k).toUInt64 ∧
    (a.view k).writeMasked .w8 i.toUInt64 0 (c.project x k).toUInt64 =
      ((c.toSoA (xs.setIfInBounds i x)).view k) := by
  unfold lower at ok
  split at ok <;> try contradiction
  rename_i limit
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i good
  cases ok
  refine ⟨List.all_eq_true.mp good k (List.mem_finRange k),?_⟩
  have off := c.offset xs k i hi (by omega)
  have fit : i < (c.column xs k).bytes.data.size := by
    simp [column]
    omega
  simp only [toSoA, Columns.view, Vector.getElem_ofFn, ArenaView.readMasked,
    ArenaView.writeMasked, off, ↓reduceIte]
  constructor
  · change ((c.column xs k).bytes.data[i]!).toUInt64 = _
    rw [getElem!_pos (c.column xs k).bytes.data i fit]
    simp only [column]
    rw [Array.getElem_append_left (by simp [hi]), Array.getElem_map]
  · have sz : i < (c.column xs k).bytes.size := fit
    rw [ite_eq_left sz]
    simpa [ByteArray.set!, Array.set!_eq_setIfInBounds] using c.set_column xs i x hi k

#trjitt_verify_axioms lower_sound

def pair : ColumnarSoARepr (UInt8 × UInt8) 2 where
  project p k := if k.val = 0 then p.1 else p.2
  assemble f := (f 0, f 1)
  inverse _ := rfl
  base k := if k.val = 0 then 0x1000 else 0x2000

theorem streaming_pair :
    let xs : Array (UInt8 × UInt8) := #[(1,2), (3,4), (5,6)]
    pair.lower xs = .ok (pair.toSoA xs) ∧
    ((pair.set (pair.toSoA xs) 1 (8,9)).view 1).readMasked .w8 true 1 0 = 9 ∧
    pair.get (pair.toSoA xs) 3 = none :=
  by
    dsimp only
    refine ⟨?_, by decide +kernel, rfl⟩
    unfold lower
    rw [ite_eq_right (by decide +kernel)]
    dsimp only
    rw [ite_eq_left (by decide +kernel)]

/-- #tooth Swapping the field order only on read loses the record. -/
theorem tooth_reversed_columns :
    ¬ (∀ x, (pair.project x 1, pair.project x 0) = x) :=
  fun h => by have := h (1,2); exact (by decide : (2 : UInt8) ≠ 1) (congrArg Prod.fst this)

#trjitt_verify_axioms streaming_pair
#trjitt_verify_axioms tooth_reversed_columns
end ColumnarSoARepr
end Sinter.Hints
