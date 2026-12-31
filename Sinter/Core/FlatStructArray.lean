-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.RepIso
import Sinter.Perceus.ArrayLayout

/-!
The value semantics of Perceus's `RuntimeOp.flat`. The logical header size
counts rows. Only the initialized prefix of the slab is observable. Capacity,
allocator addresses and spare words do not participate in the isomorphism.
`words` models the contiguous payload, and `TupleK` describes a register
group at a read/write boundary. Neither stores a pointer to a row in the slab.
-/
set_option autoImplicit false
namespace Sinter.Core
open Perceus

abbrev TupleK (K : Nat) := Vector UInt64 K
abbrev rawArrayTag := rawArrayObjTag
abbrev FlatStride (K : Nat) := 1 ≤ K ∧ K ≤ 8

structure FlatStructArray (K : Nat) where
  size : Nat
  words : Array UInt64
  stride : FlatStride K
  exactSize : words.size = K * size

namespace FlatStructArray
variable {K : Nat}

theorem header (K : Nat) (h : FlatStride K) :
    let hdr := rawArrayHeader K
    unpackObjRc hdr = 1 ∧ unpackObjTag hdr = 0xfff8 ∧
    unpackObjNumScanFields hdr = 0 ∧ (unpackObjNumRawWords hdr).toNat = K := by
  obtain ⟨hr, ht, hs, hw, _⟩ := unpack_packSplitObjHdr 1 rawArrayTag 0 K.toUInt8
  refine ⟨hr, ht, hs, ?_⟩
  unfold rawArrayHeader
  rw [hw]
  change K % 256 = K
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.2 (by decide))

def empty (K : Nat) (h : FlatStride K := by decide) : FlatStructArray K :=
  ⟨0, #[], h, by simp⟩

def push (a : FlatStructArray K) (x : TupleK K) : FlatStructArray K :=
  ⟨a.size + 1, a.words ++ x.toArray, a.stride, by simp [a.exactSize, Nat.mul_succ]⟩

private theorem offset_lt {i j n : Nat} (hi : i < n) (hj : j < K) :
    K * i + j < K * n := by
  have h := Nat.mul_le_mul_left K hi
  rw [Nat.mul_succ] at h
  omega

/-- A projected read needs only the base of the slab and a word offset. -/
@[inline] def read (a : FlatStructArray K) (i : Fin a.size) (j : Fin K) : UInt64 :=
  a.words[K * i.val + j.val]'(by rw [a.exactSize]; exact offset_lt i.isLt j.isLt)

@[inline] def get (a : FlatStructArray K) (i : Fin a.size) : TupleK K :=
  Vector.ofFn (a.read i)

def get? (a : FlatStructArray K) (i : Nat) : Option (TupleK K) :=
  if hi : i < a.size then some (a.get ⟨i, hi⟩) else none

def get! (a : FlatStructArray K) (i : Nat) : TupleK K :=
  if hi : i < a.size then a.get ⟨i, hi⟩ else outOfBounds

/-- Exactly n consecutive scalar stores. Each store consumes its predecessor. -/
private def write (w : Array UInt64) (base : Nat) (x : TupleK K) :
    (n : Nat) → n ≤ K → Array UInt64
  | 0, _ => w
  | n+1, h => (write w base x n (by omega)).setIfInBounds (base + n) x[n]

private theorem size_write (w : Array UInt64) (b : Nat) (x : TupleK K)
    (n : Nat) (h : n ≤ K) : (write w b x n h).size = w.size := by
  induction n with
  | zero => rfl
  | succ n ih => simp [write, ih]

def set! (a : FlatStructArray K) (i : Nat) (x : TupleK K) : FlatStructArray K :=
  if i < a.size then
    ⟨a.size, write a.words (K * i) x K (Nat.le_refl _), a.stride,
      (size_write ..).trans a.exactSize⟩
  else a

/-- A streaming left fold. No conversion to an array of rows. -/
@[inline] def foldl {β : Type} (a : FlatStructArray K) (f : β → TupleK K → β) (z : β) : β :=
  Fin.foldl a.size (fun b i => f b (a.get i)) z

def toArray (a : FlatStructArray K) := Array.ofFn a.get

@[simp] theorem size_toArray (a : FlatStructArray K) : a.toArray.size = a.size :=
  Array.size_ofFn

@[simp] theorem toArray_empty (h : FlatStride K) : (empty K h).toArray = #[] :=
  Array.ofFn_zero

@[simp] theorem get?_eq (a : FlatStructArray K) (i : Nat) : a.get? i = a.toArray[i]? := by
  simp [get?, toArray, Array.getElem?_ofFn]

@[simp] theorem get!_eq (a : FlatStructArray K) (i : Nat) : a.get! i = a.toArray[i]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ← get?_eq]
  unfold get! get?
  split <;> rfl

theorem foldl_eq {β : Type} (a : FlatStructArray K) (f : β → TupleK K → β) (z : β) :
    a.foldl f z = a.toArray.foldl f z := by
  rw [foldl, Fin.foldl_eq_finRange_foldl, ← Array.foldl_toList, toArray, Array.toList_ofFn]
  rw [show List.ofFn a.get = (List.finRange a.size).map a.get by
        apply List.ext_getElem <;> simp, List.foldl_map]

@[simp] theorem toArray_push (a : FlatStructArray K) (x : TupleK K) :
    (a.push x).toArray = a.toArray.push x := by
  unfold toArray
  refine (Array.ofFn_succ (n := a.size) (f := (a.push x).get)).trans ?_
  congr 1
  · apply congrArg Array.ofFn
    funext i
    apply Vector.ext
    intro j hj
    simp only [get, Vector.getElem_ofFn, read, push, Fin.val_castSucc]
    exact Array.getElem_append_left (by rw [a.exactSize]; exact offset_lt i.isLt hj)
  · apply Vector.ext
    intro j hj
    simp only [get, Vector.getElem_ofFn, read, push]
    rw [Array.getElem_append_right (by rw [a.exactSize]; omega)]
    simp [a.exactSize]

private theorem read_write (a : FlatStructArray K) (x : TupleK K) (i : Nat)
    (r : Fin a.size) (j : Fin K) (n : Nat) (h : n ≤ K) :
    (write a.words (K * i) x n h)[K * r.val + j.val]'(by
      rw [size_write, a.exactSize]; exact offset_lt r.isLt j.isLt) =
    if i = r.val ∧ j.val < n then x[j.val] else a.read r j := by
  induction n with
  | zero => simp [write, read]
  | succ n ih =>
    have hr : K * r.val + j.val < (write a.words (K * i) x n (by omega)).size := by
      rw [size_write, a.exactSize]; exact offset_lt r.isLt j.isLt
    simp only [write, Array.getElem_setIfInBounds hr, ih]
    by_cases he : K * i + n = K * r.val + j.val
    · have eq : i = r.val := by
        rcases Nat.lt_trichotomy i r.val with hl|hl|hl
        · have := offset_lt hl (show n < K from h)
          omega
        · exact hl
        · have := offset_lt hl j.isLt
          omega
      subst i
      have en : n = j.val := by omega
      simp [en]
    · rw [ite_eq_right he]
      split <;> split <;> first | rfl | (simp_all; omega)

@[simp] theorem size_set! (a : FlatStructArray K) (i : Nat) (x : TupleK K) :
    (a.set! i x).size = a.size := by unfold set!; split <;> rfl

@[simp] theorem toArray_set! (a : FlatStructArray K) (i : Nat) (x : TupleK K) :
    (a.set! i x).toArray = a.toArray.set! i x := by
  rw [Array.set!_eq_setIfInBounds]
  unfold set!
  split
  next hi =>
    apply Array.ext
    · simp
    intro r hr hr'
    have h : r < a.toArray.size := by simpa using hr'
    rw [Array.getElem_setIfInBounds h]
    simp only [toArray, Array.getElem_ofFn]
    apply Vector.ext
    intro j hj
    rw [get, Vector.getElem_ofFn]
    have hr : r < a.size := by simpa using h
    have step := read_write a x i ⟨r,hr⟩ ⟨j,hj⟩ K (Nat.le_refl _)
    by_cases he : i = r <;> simpa [get, read, he, hj] using step
  next hi => exact (Array.setIfInBounds_eq_of_size_le (by simpa using Nat.le_of_not_lt hi)).symm

/-- Address decoding is needed only when importing an entire payload. -/
private theorem row_lt {p n : Nat} (h : FlatStride K) (hp : p < K * n) : p / K < n :=
  (Nat.div_lt_iff_lt_mul h.1).mpr (by rwa [Nat.mul_comm])

def ofArray (xs : Array (TupleK K)) (h : FlatStride K := by decide) : FlatStructArray K :=
  ⟨xs.size, Array.ofFn (fun p : Fin (K * xs.size) =>
    (xs[p.val / K]'(row_lt h p.isLt))[p.val % K]'(Nat.mod_lt _ h.1)), h, Array.size_ofFn⟩

@[simp] theorem toArray_ofArray (xs : Array (TupleK K)) (h : FlatStride K) :
    (ofArray xs h).toArray = xs := by
  apply Array.ext
  · simp [ofArray]
  intro i _ hi
  apply Vector.ext
  intro j hj
  simp only [toArray, Array.getElem_ofFn, get, Vector.getElem_ofFn, read, ofArray]
  have hd : (K * i + j) / K = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ h.1, Nat.div_eq_of_lt hj, Nat.zero_add]
  simp [hd, Nat.mod_eq_of_lt hj]

@[simp] theorem ofArray_toArray (a : FlatStructArray K) :
    ofArray a.toArray a.stride = a := by
  obtain ⟨n, w, h, hw⟩ := a
  simp only [ofArray, toArray, Array.size_ofFn]
  congr 1
  apply Array.ext
  · simp [hw]
  intro p _ _
  simp [get, read, Nat.div_add_mod]

theorem ext {a b : FlatStructArray K} (e : a.toArray = b.toArray) : a = b := by
  exact (ofArray_toArray a).symm.trans
    ((congrArg (fun xs => ofArray xs a.stride) e).trans (ofArray_toArray b))

end FlatStructArray

section
variable {K : Nat}

theorem flatStructArray_get_set (a : FlatStructArray K) (i j : Nat) (x : TupleK K) :
    (a.set! i x).get? j = if i = j ∧ i < a.size then some x else a.get? j := by
  simp only [FlatStructArray.get?_eq, FlatStructArray.toArray_set!, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, FlatStructArray.size_toArray]
  by_cases he : i = j
  · subst j
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi, getElem?_def]
  · simp [he]

theorem flatStructArray_push_size (a : FlatStructArray K) (x : TupleK K) :
    (a.push x).size = a.size + 1 ∧ (a.push x).words.size = K * (a.size + 1) :=
  ⟨rfl, (a.push x).exactSize⟩

end

/-- A `RepIso` alone may place owned references in slots. The row witness
excludes these, including in every child of a nested product. -/
structure FlatValue (α : Type) (K : Nat) where
  rep : RepIso α
  row : α → TupleK K
  width : rep.width = K
  scalar : ∀ x, rep.pack x = (row x).toArray.toList.map PureVal.scalar

namespace FlatValue
variable {α β : Type} {K L : Nat}

private def word? : PureVal → Option UInt64
  | .scalar w => some w
  | _ => none

private theorem words_cancel (ws : List UInt64) :
    (ws.map PureVal.scalar).mapM word? = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

def tuple (K : Nat) : FlatValue (TupleK K) K where
  rep := {
    box := fun x => .ctor 0 (x.toArray.toList.map PureVal.scalar)
    width := K
    pack := fun x => x.toArray.toList.map PureVal.scalar
    unpack := fun vs => do
      let ws ← vs.mapM word?
      if h : ws.toArray.size = K then some ⟨ws.toArray, h⟩ else none
    size := by intro x; simp
    cancel := by
      intro x
      rw [words_cancel]
      simp }
  row := id
  width := rfl
  scalar _ := rfl

def word : FlatValue UInt64 1 where
  rep := ⟨.scalar, 1, fun w => [.scalar w], fun vs => vs.head?.bind word?,
    fun _ => rfl, fun _ => rfl⟩
  row x := #v[x]
  width := rfl
  scalar _ := rfl

def prod (a : FlatValue α K) (b : FlatValue β L) : FlatValue (α × β) (K + L) where
  rep := a.rep.prod b.rep
  row x := a.row x.1 ++ b.row x.2
  width := by simp [RepIso.prod, a.width, b.width]
  scalar := by intro x; simp [RepIso.prod, a.scalar, b.scalar]

/-- Give a named record the layout of its fields in ABI order. -/
def map (a : FlatValue α K) (f : α → β) (g : β → α) (inv : ∀ b, f (g b) = b) :
    FlatValue β K where
  rep := a.rep.map f g inv
  row x := a.row (g x)
  width := a.width
  scalar x := a.scalar (g x)

/-- Lean's Float model admits one canonical NaN. Check that invariant
when importing arbitrary bits, preserving all bits of every valid value. -/
private def fromBits (w : UInt64) : Float :=
  let spec := Float.Model.Format.binary64
  letI : Decidable (spec.Valid w.toBitVec) :=
    decidable_of_iff _ ⟨Float.Model.Format.Valid.mk, Float.Model.Format.Valid.eq_packedNaN⟩
  if hw : spec.Valid w.toBitVec then .ofModel ⟨w, hw⟩ else Float.nan

def float : FlatValue Float 1 :=
  word.map fromBits Float.toBits (by
    intro x
    unfold fromBits
    simp only [Float.toBits, x.toModel.valid, ↓reduceDIte])

def decode (r : FlatValue α K) (x : TupleK K) : Option α :=
  r.rep.unpack (x.toArray.toList.map PureVal.scalar)

@[simp] theorem decode_row (r : FlatValue α K) (x : α) : r.decode (r.row x) = some x := by
  rw [decode, ← r.scalar, r.rep.cancel]

def flatten (r : FlatValue α K) (xs : Array α) (h : FlatStride K := by decide) :=
  FlatStructArray.ofArray (xs.map r.row) h

theorem flatten_push (r : FlatValue α K) (h : FlatStride K) (xs : Array α) (x : α) :
    r.flatten (xs.push x) h = (r.flatten xs h).push (r.row x) :=
  FlatStructArray.ext (by simp [flatten])

theorem flatten_set! (r : FlatValue α K) (h : FlatStride K) (xs : Array α) (i : Nat) (x : α) :
    r.flatten (xs.set! i x) h = (r.flatten xs h).set! i (r.row x) := by
  apply FlatStructArray.ext
  rw [FlatStructArray.toArray_set!]
  simp [flatten]

/-- A bad index selects the source default even for a record whose default
has a nonzero encoding. -/
def get! [Inhabited α] (r : FlatValue α K) (a : FlatStructArray K) (i : Nat) : α :=
  if i < a.size then (r.decode (a.get! i)).getD default else outOfBounds

private def unpackSlab (h : FlatStride K) (vs : List PureVal) : Option (FlatStructArray K) := do
  let ws ← vs.mapM word?
  let n := ws.length / K
  if hn : ws.toArray.size = K * n then some ⟨n, ws.toArray, h, hn⟩ else none

private theorem unpackSlab_cancel (a : FlatStructArray K) :
    unpackSlab a.stride (a.words.toList.map PureVal.scalar) = some a := by
  unfold unpackSlab
  rw [words_cancel]
  simp [a.exactSize, Nat.mul_div_cancel_left _ a.stride.1]

private theorem decode_rows (r : FlatValue α K) (xs : List α) :
    (xs.map r.row).mapM r.decode = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.mapM_cons, ih, decode_row]; rfl

/-- One array occupies one calling-convention slot. Its initialized payload
is the concatenated scalar rows. Reject references and fractional rows. -/
def arrayIso (r : FlatValue α K) (h : FlatStride K := by decide) : RepIso (Array α) where
  box xs := .array (xs.toList.map r.rep.box)
  width := 1
  pack xs := [.array ((r.flatten xs h).words.toList.map PureVal.scalar)]
  unpack
    | [.array vs] => do
      let a ← unpackSlab h vs
      return (← a.toArray.toList.mapM r.decode).toArray
    | _ => none
  size _ := rfl
  cancel := by
    intro xs
    dsimp only
    rw [unpackSlab_cancel (r.flatten xs h)]
    simp [flatten, -List.mapM_map, decode_rows]

/-- The payload in this one slot is exactly the sequence of element
packs, in row order, with no interleaved headers or padding. -/
theorem pack_array (r : FlatValue α K) (h : FlatStride K) (xs : Array α) :
    (r.arrayIso h).pack xs = [.array (xs.toList.flatMap r.rep.pack)] := by
  suffices ∀ ys : List α, (r.flatten ys.reverse.toArray h).words.toList.map PureVal.scalar =
      ys.reverse.flatMap r.rep.pack by
    have e := this xs.toList.reverse
    rw [List.reverse_reverse, Array.toArray_toList] at e
    simp only [arrayIso, e]
  intro ys
  induction ys with
  | nil => simp [flatten, FlatStructArray.ofArray]
  | cons y ys ih =>
    have push : (ys.reverse ++ [y]).toArray = ys.reverse.toArray.push y := by
      apply Array.toList_inj.mp
      simp
    rw [List.reverse_cons, push, flatten_push, List.flatMap_append, List.flatMap_singleton, r.scalar]
    simp [FlatStructArray.push, ih]

end FlatValue

/-- The canonical tuple instance. Use `FlatValue.arrayIso` for typed records. -/
def FlatArrayIso (K : Nat) (h : FlatStride K := by decide) : RepIso (Array (TupleK K)) :=
  (FlatValue.tuple K).arrayIso h

/-- A step of any client using the array interface preserves the representation
relation, with arbitrary indices, fold consumers and initial accumulators. -/
theorem flatStructArray_simulates {α β : Type} [Inhabited α] {K : Nat}
    (r : FlatValue α K) (h : FlatStride K) (xs : Array α) (i : Nat) (x : α)
    (f : β → α → β) (z : β) :
    let a := r.flatten xs h
    r.flatten #[] h = FlatStructArray.empty K h ∧
    a.size = xs.size ∧
    a.push (r.row x) = r.flatten (xs.push x) h ∧
    (a.get? i).bind r.decode = xs[i]? ∧
    r.get! a i = xs[i]! ∧
    a.set! i (r.row x) = r.flatten (xs.set! i x) h ∧
    a.foldl (fun b t => f b ((r.decode t).getD default)) z = xs.foldl f z := by
  dsimp only
  have sz : (r.flatten xs h).size = xs.size := Array.size_map
  refine ⟨FlatStructArray.ext ?_, sz, (r.flatten_push h xs x).symm, ?_, ?_,
    (r.flatten_set! h xs i x).symm, ?_⟩
  · simp [FlatValue.flatten]
  · simp only [FlatStructArray.get?_eq, FlatValue.flatten, FlatStructArray.toArray_ofArray,
      Array.getElem?_map]
    cases xs[i]? <;> simp
  · unfold FlatValue.get!
    rw [sz, FlatStructArray.get!_eq]
    by_cases hi : i < xs.size
    · simp [hi, FlatValue.flatten]
    · simp [hi, outOfBounds_eq_default]
  · rw [FlatStructArray.foldl_eq]
    simp only [FlatValue.flatten, FlatStructArray.toArray_ofArray, Array.foldl_map,
      FlatValue.decode_row, Option.getD_some]

namespace FlatStructArray

/-- A two-root heap for the COW law. Addresses are slab indices. RC is
derived from the live references, so the caller cannot assert uniqueness
when the reader and writer point to the same slab. -/
structure Roots (K : Nat) where
  heap : Array (FlatStructArray K)
  writer : Fin heap.size
  reader : Fin heap.size

namespace Roots
variable {K : Nat}

def current (s : Roots K) := s.heap[s.writer.val]
def snapshot (s : Roots K) := s.heap[s.reader.val]
def rc (s : Roots K) : Nat := if s.writer.val = s.reader.val then 2 else 1

def modify (s : Roots K) (f : FlatStructArray K → FlatStructArray K) : Roots K :=
  if s.rc = 1 then
    ⟨s.heap.set s.writer.val (f s.current), ⟨s.writer.val, by simp⟩, ⟨s.reader.val, by simp⟩⟩
  else
    ⟨s.heap.push (f s.current), ⟨s.heap.size, by simp⟩,
      ⟨s.reader.val, by simp; exact Nat.lt_succ_of_lt s.reader.isLt⟩⟩

theorem isolation (s : Roots K) (f : FlatStructArray K → FlatStructArray K) :
    (s.modify f).current = f s.current ∧ (s.modify f).snapshot = s.snapshot ∧
    (s.modify f).rc = 1 ∧
    (s.modify f).heap.size = if s.rc = 1 then s.heap.size else s.heap.size + 1 := by
  have hr := s.reader.isLt
  unfold modify
  split
  next h =>
    have he : s.writer.val ≠ s.reader.val := by intro e; simp [rc, e] at h
    simp [rc, he, current, snapshot, Array.getElem_set]
  next h =>
    simp [h, rc, current, snapshot, Array.getElem_push_lt hr, Nat.ne_of_gt hr]

def set! (s : Roots K) (i : Nat) (x : TupleK K) : Roots K :=
  if i < s.current.size then s.modify (·.set! i x) else s

theorem cow_set (s : Roots K) (i : Nat) (x : TupleK K) :
    (s.set! i x).current.toArray = s.current.toArray.set! i x ∧
    (s.set! i x).snapshot = s.snapshot := by
  unfold set!
  split
  · obtain ⟨hw, hr, _⟩ := s.isolation (·.set! i x)
    rw [hw, hr, toArray_set!]
    exact ⟨rfl, rfl⟩
  next hi =>
    simp [Array.setIfInBounds_eq_of_size_le (xs := s.current.toArray)
      (i := i) (by simpa using Nat.le_of_not_lt hi)]

end Roots
end FlatStructArray
end Sinter.Core
