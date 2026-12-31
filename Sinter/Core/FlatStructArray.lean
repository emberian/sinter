-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.TreeSet.Basic
import Sinter.Core.RepIso
import Sinter.Perceus.ArrayLayout
import Sinter.Perceus.AlphaHygiene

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
    · simp [hi]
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
    simp [rc, he, current, snapshot]
  next =>
    simp [rc, current, snapshot, Array.getElem_push_lt hr, Nat.ne_of_gt hr]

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

namespace Sinter.Core.FlatArrayRep
open Perceus Perceus.CallArity
variable {k : Nat} {Γ : FactCtx} {ρ : PureEnv}

/-! The logical evaluator sees rows, even though the backend only receives
    scalar operands. Use the same product isomorphism at every writer.
    The arity is checked before emitting an instruction, including for
    literals with several distinct producers. -/
private abbrev Row (k : Nat) := RepIso.Fields k
private abbrev iso (k : Nat) := RepIso.ctor 0 k

private theorem regroup (hk : FlatStride k) (rs : List (Row k)) :
    let ws := rs.flatMap (iso k).pack
    ws.length % k = 0 ∧ flatRows k (ws.length / k) ws = rs.map (iso k).box := by
  have len (xs : List (Row k)) : (xs.flatMap (iso k).pack).length = xs.length * k := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,(iso k).size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rfl
  simp only [len,Nat.mul_mod_left,Nat.mul_div_cancel _ hk.1,true_and]
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,flatRows,List.flatMap_cons,List.map_cons]
    have h : ((iso k).pack x).length = k := (iso k).size x
    have take (l : List PureVal) : (((iso k).pack x) ++ l).take k = (iso k).pack x :=
      by simpa only [h] using List.take_left (l₁ := (iso k).pack x) (l₂ := l)
    have drop (l : List PureVal) : (((iso k).pack x) ++ l).drop k = l :=
      by simpa only [h] using List.drop_left (l₁ := (iso k).pack x) (l₂ := l)
    rw [take,drop,ih]
    rfl

/-- For genuine scalar rows the operand list is exactly the payload of
    the one-slot array representation, including for arbitrary bit patterns. -/
theorem literal_layout (hk : FlatStride k) (xs : Array (TupleK k)) :
    let ws := xs.toList.flatMap (FlatValue.tuple k).rep.pack
    (FlatArrayIso k hk).pack xs = [.array ws] ∧
    FlatOp.eval k .literal ws = some ((FlatArrayIso k hk).box xs) := by
  let rows := xs.toList.map (fun x => (⟨(FlatValue.tuple k).rep.pack x,
    (FlatValue.tuple k).rep.size x⟩ : Row k))
  have h := regroup hk rows
  simp only [rows,List.flatMap_map,List.map_map,Function.comp_def,iso,RepIso.ctor] at h
  refine ⟨FlatValue.pack_array _ _ _,?_⟩
  rw [FlatOp.eval,ite_eq_left h.1,h.2]
  rfl

private structure Packed (Γ : FactCtx) (k : Nat) (a : AnfAtom) where
  args : List AnfAtom
  ok : ∀ {ρ}, Γ.Holds ρ → ∃ x : Row k, evalPureAtom ρ a = some ((iso k).box x) ∧
    evalPureAtoms ρ args = some ((iso k).pack x)

/-- A scanned slot can contain an arbitrary precision integer. An
    immediate literal or a successful scalar primitive needs no scan. -/
private def scalar (Γ : FactCtx) : AnfAtom → Bool
  | .scalar _ => true
  | .var x => match Γ.layout.rep x with
    | .tagged63 | .f64 => true
    | .rawWord n => n > 0 && n ≤ 64
    | .scannedPtr 0 => match Γ.lookup x with
      | some (.knownScalar _) | some (.smallNatBound _) | some .nonZero => true
      | _ => false
    | _ => false

private def pack (Γ : FactCtx) (k : Nat) : ∀ a, Option (Packed Γ k a)
  | .var x =>
    match h : Γ.lookup x with
    | some (.knownCtor 0 fs) =>
      if hl : fs.toList.length = (iso k).width ∧ fs.toList.all (scalar Γ) = true then
        some ⟨fs.toList,by
          intro ρ hg
          obtain ⟨_,he,vs,hv,rfl⟩ := (hg _ _ h).1
          exact ⟨⟨vs,(evalLength hv).symm.trans hl.1⟩,he,hv⟩⟩
      else none
    | _ => none
  | _ => none

private structure Literal (Γ : FactCtx) (k : Nat) (as : List AnfAtom) where
  args : List AnfAtom
  ok : ∀ {ρ}, Γ.Holds ρ → ∃ rs : List (Row k),
    evalPureAtoms ρ as = some (rs.map (iso k).box) ∧
    evalPureAtoms ρ args = some (rs.flatMap (iso k).pack)

private def literal (Γ : FactCtx) (k : Nat) : ∀ as, Option (Literal Γ k as)
  | [] => some ⟨[],fun _ => ⟨[],rfl,rfl⟩⟩
  | a :: as => do
    let p ← pack Γ k a
    let q ← literal Γ k as
    return ⟨p.args ++ q.args,by
      intro ρ hg
      obtain ⟨x,hx,hp⟩ := p.ok hg
      obtain ⟨xs,hxs,hq⟩ := q.ok hg
      exact ⟨x::xs,by rw [evalPureAtoms,hx,hxs]; rfl,evalAppend hp hq⟩⟩

private theorem runOp (hk : FlatStride k) (op : FlatOp) (vs : Option (List PureVal)) :
    (RuntimeOp.flat k op).evalPure vs = vs.bind (FlatOp.eval k op) := by
  cases vs <;> simp [RuntimeOp.evalPure,hk.1,hk.2]

private def writer (Γ : FactCtx) (k : Nat) (hk : FlatStride k) :
    ∀ r, Option (Pass.RhsEdit Γ r)
  | .mkArray as => do
    let p ← literal Γ k as
    return ⟨.runtimeCall (.flat k .literal) p.args,by
      intro ds ρ hg
      obtain ⟨xs,he,hp⟩ := p.ok hg
      obtain ⟨hm,hr⟩ := regroup hk xs
      funext i
      cases i with
      | zero => rfl
      | succ => simp only [R,evalPureRhs,he,hp,runOp hk,Option.bind_some,FlatOp.eval,hm,ite_true,hr]; rfl⟩
  | .arrayReserve n =>
    some ⟨.runtimeCall (.flat k .reserve) [n],by
      intro ds ρ _
      funext i
      cases i with
      | zero => rfl
      | succ =>
        simp only [R,evalPureRhs,runOp hk,evalPureAtoms]
        cases evalPureAtom ρ n with
        | none => rfl
        | some v => cases v <;> rfl⟩
  | .arrayReplicate n a => do
    let p ← pack Γ k a
    return ⟨.runtimeCall (.flat k .replicate) (n :: p.args),by
      intro ds ρ hg
      obtain ⟨x,he,hp⟩ := p.ok hg
      funext i
      cases i with
      | zero => rfl
      | succ =>
        rw [R,R,evalPureRhs,evalPureRhs,runOp hk,evalPureAtoms,hp,he]
        cases evalPureAtom ρ n with
        | none => rfl
        | some v =>
          cases v <;> try rfl
          simp [FlatOp.eval,iso,RepIso.ctor,x.property]⟩
  | .arrayPushCow b a => do
    let p ← pack Γ k a
    return ⟨.runtimeCall (.flat k .push) (.var b :: p.args),by
      intro ds ρ hg
      obtain ⟨x,he,hp⟩ := p.ok hg
      funext i
      cases i with
      | zero => rfl
      | succ =>
        rw [R,R,evalPureRhs,evalPureRhs,runOp hk,evalPureAtoms,hp,he,evalPureAtom]
        cases ρ.lookup? b with
        | none => rfl
        | some v =>
          cases v <;> try rfl
          simp [FlatOp.eval,iso,RepIso.ctor,x.property]⟩
  | .arraySetCow b j a => do
    let p ← pack Γ k a
    return ⟨.runtimeCall (.flat k .set) (.var b :: j :: p.args),by
      intro ds ρ hg
      obtain ⟨x,he,hp⟩ := p.ok hg
      funext i
      cases i with
      | zero => rfl
      | succ =>
        rw [R,R,evalPureRhs,evalPureRhs,runOp hk,evalPureAtoms,evalPureAtoms,hp,he,evalPureAtom]
        cases ρ.lookup? b with
        | none => rfl
        | some v =>
          cases evalPureAtom ρ j with
          | none => cases v <;> rfl
          | some w =>
            cases v <;> cases w <;> try rfl
            simp [FlatOp.eval,iso,RepIso.ctor,x.property]; split <;> simp_all⟩
  | .arraySwapCow b i j =>
    some ⟨.runtimeCall (.flat k .swap) [.var b,i,j],by
      intro ds ρ _
      funext m
      cases m with
      | zero => rfl
      | succ =>
        simp only [R,evalPureRhs,runOp hk,evalPureAtoms,evalPureAtom.eq_1]
        cases ρ.lookup? b with
        | none => rfl
        | some v =>
          cases evalPureAtom ρ i with
          | none => cases v <;> rfl
          | some x =>
            cases evalPureAtom ρ j with
            | none => cases v <;> cases x <;> rfl
            | some y =>
              cases v <;> try rfl
              cases x <;> try rfl
              cases y <;> rfl⟩
  | _ => none

private def fetch (ρ : PureEnv) (a : Nat) (i : AnfAtom) :=
  evalPureRhs 1 [] ρ (.arrayGet a i)

private def read (k a : Nat) (i : AnfAtom) (j : Nat) :=
  AnfRhs.runtimeCall (.flat k (.read j none)) [.var a,i]

private theorem read_eq (hk : FlatStride k) (ds : Table) (ρ : PureEnv)
    (a : Nat) (i : AnfAtom) (j n : Nat) :
    evalPureRhs (n+1) ds ρ (read k a i j) =
    match fetch ρ a i with
    | some (.ctor _ xs) => xs[j]?
    | _ => none := by
  simp only [read,fetch,evalPureRhs,runOp hk,evalPureAtoms,evalPureAtom.eq_1]
  cases ρ.lookup? a with
  | none => rfl
  | some v =>
    cases evalPureAtom ρ i with
    | none => cases v <;> rfl
    | some w =>
      cases v <;> cases w <;> try rfl
      rename_i xs u
      simp only [Option.bind_some,FlatOp.eval]
      cases xs[u.toNat]? with
      | none => rfl
      | some v => cases v <;> rfl

private theorem failed {r : AnfRhs} {ds : Table} (js : Stack)
    (x : Nat) (rep : SlotRep) (b : AnfExp)
    (h : ∀ i, evalPureRhs (i+1) ds ρ r = none) :
    E ds ρ js (.letVal x r b rep) = now none := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => simp only [E,evalPureExp.eq_def (i+2),h,now]

/-- Eliminate only a row whose remaining uses are projections. In
    particular the first checked load must fault on every failed get. -/
private structure Slice (k x a : Nat) (i : AnfAtom) (b : AnfExp) where
  out : AnfExp
  hit : Bool
  ok : ∀ ds (ρ σ : PureEnv) js, (∀ y, y ≠ x → ρ.lookup? y = σ.lookup? y) →
    ρ.lookup? x = fetch σ a i → Same (E ds ρ js b) (E ds σ js out)
  miss : hit = true → ∀ ds σ js, fetch σ a i = none → E ds σ js out = now none

private def stop (k x a : Nat) (i : AnfAtom) (b : AnfExp) : Option (Slice k x a i b) := do
  let t := Pass.walk {demand := true} (Inline.depth b + 1) {} b
  match hu : t.uses with
  | none => none
  | some u =>
    if hx : GaloisFixpoint.Demand.get u.1 x = .absent then
      some ⟨t.out,false,by
        intro ds ρ σ js eq _
        apply t.ok (FactCtx.empty ρ)
        rw [hu]
        exact fun y hy => eq y (by rintro rfl; exact hy hx),by simp⟩
    else none

private def project (hk : FlatStride k) (x a : Nat) (i : AnfAtom) :
    ∀ b, Option (Slice k x a i b)
  | .letVal y (.projField z j) tail rep =>
    if h : z = x ∧ j < k ∧ y ≠ x ∧ y ≠ a ∧ y ∉ av i then do
      let t ← project hk x a i tail
      return ⟨.letVal y (read k a i j) t.out rep,true,by
        intro ds ρ σ js eq hx n
        have e : R ds ρ (.projField z j) = R ds σ (read k a i j) := by
          funext m
          cases m with
          | zero => rfl
          | succ m =>
            rw [R,R,read_eq hk,evalPureRhs,h.1,hx]
            cases fetch σ a i with
            | none => rfl
            | some u => cases u <;> rfl
        rw [eLet,eLet,e]
        apply Rel.both
        apply Rel.seq ((self ds n).2.2.1 _ _)
        intro v
        apply t.ok
        · intro w hw
          simp only [lookup,eq w hw]
        · have ai : Agree (av i) (σ.bind y v) σ :=
            fun w hw => by rw [lookup,ite_eq_right (by rintro rfl; exact h.2.2.2.2 hw)]
          rw [lookup,ite_eq_right h.2.2.1,hx]
          simp only [fetch,evalPureRhs,lookup,h.2.2.2.1,ite_false,ai.atom],by
        intro _ ds σ js hf
        apply failed
        intro m
        rw [read_eq hk,hf]⟩
    else stop k x a i (.letVal y (.projField z j) tail rep)
  | b => stop k x a i b

private def reader (Γ : FactCtx) (hk : FlatStride k) (x a : Nat) (i : AnfAtom)
    (b : AnfExp) (rep : SlotRep) : Option (Pass.Edit Γ (.letVal x (.arrayGet a i) b rep)) := do
  let t ← project hk x a i b
  if hit : t.hit = true then
    return ⟨t.out,by
      intro ds ρ js _ n
      cases h : fetch ρ a i with
      | none =>
        rw [failed (ds := ds) (ρ := ρ) (r := .arrayGet a i) js x rep b (fun _ => h),t.miss hit ds ρ js h]
        exact Rel.const _ _
      | some v =>
        rw [constantLet (ds := ds) (ρ := ρ) (r := .arrayGet a i) (v := v) (fun _ => h)]
        exact (t.ok ds _ ρ js (fun y hy => by rw [lookup,ite_eq_right (Ne.symm hy)])
          (by simp [lookup,h]) n).left⟩
  else none

/-! Representation constraints. An edge equates the layout on both sides
    of a COW update, alias, direct call, return or lexical jump. Unknown
    inputs, escaping carriers and unsupported observations forbid a whole
    connected component, including its other incoming branches. -/
private abbrev Port := Nat × Option Nat
-- Ordered keys keep component selection independent of host hashing and
-- machine word size. Compare local slots only within a single procedure.
local instance : Ord Port where
  compare a b := match compare a.1 b.1 with
    | .eq => compare a.2 b.2
    | ord => ord
private abbrev Width := {k : Nat // FlatStride k}
private abbrev Selection := Std.TreeMap Port Width
private abbrev TableInfo := Array AnfFunDecl
private abbrev Labels := List (Nat × Vars)

private structure Graph where
  adj : Std.TreeMap Port (List Port) := {}
  blocked : Std.TreeSet Port := {}
  exclude : Std.TreeSet Nat := {}
  origins : Std.TreeSet Port := {}
  fixed : Selection := {}
  need : Std.TreeMap Port Nat := {}
  dynamic : Bool := false
  identity : Bool := false

private def link (p q : Port) : StateM Graph Unit := do
  modify fun g => {g with adj := g.adj.insert p (q :: g.adj[p]?.getD [])}
  modify fun g => {g with adj := g.adj.insert q (p :: g.adj[q]?.getD [])}

private def block (p : Port) : StateM Graph Unit :=
  modify fun g => {g with blocked := g.blocked.insert p}

private def blockVars (f : Nat) (xs : Vars) : StateM Graph Unit :=
  xs.forM fun x => block (f,some x)

private def connect (f : Nat) (p : Port) : AnfAtom → StateM Graph Unit
  | .var x => link p (f,some x)
  | _ => block p

private def boundary (ds : TableInfo) (f : Nat) : StateM Graph Unit := do
  block (f,none)
  if let some d := ds[f]? then blockVars f (d.params.map Prod.fst)

private def actuals (f g : Nat) (ps : Vars) (as : List AnfAtom) : StateM Graph Unit := do
  if ps.length != as.length then
    blockVars f (fv as)
    blockVars g ps
  else
    for (p,a) in ps.zip as do connect f (g,some p) a

private def call (ds : TableInfo) (f : Nat) (p : Port) (g : Nat) (as : List AnfAtom) :
    StateM Graph Unit := do
  if let some d := ds[g]? then
    link p (g,none)
    actuals f g (d.params.map Prod.fst) as
  else
    block p
    blockVars f (fv as)

/-- A read must have at least one checked projection. An unresolved
    default, a later use of the row or an out-of-range column prevents
    conversion. The proof of erasure uses the demand pass's support. -/
private def columns (x : Nat) : AnfExp → Nat → Option Nat
  | .letVal _ (.projField z j) b _, n =>
    if x == z then columns x b (max n (j+1))
    else if n > 0 && !expMentionsVar x b then some n else none
  | b,n => if n > 0 && !expMentionsVar x b then some n else none

private def constrain (p : Port) (Γ : FactCtx) (r : AnfRhs) (a : AnfAtom) :
    StateM Graph Unit := do
  let .var y := a | return ← block p
  let some (.knownCtor 0 fs) := Γ.lookup y | return ← block p
  let k := fs.size
  if hk : 1 ≤ k ∧ k ≤ 8 then
    if (writer Γ k hk r).isSome then
      modify fun g => {g with fixed := g.fixed.insert p ⟨k,hk⟩}
    else block p
  else block p

private def note (ds : TableInfo) (f : Nat) (Γ : FactCtx) (x : Nat) (r : AnfRhs)
    (b : AnfExp) : StateM Graph Unit := do
  let p : Port := (f,some x)
  match r with
  | .atom a => connect f p a
  | .directCall g as => call ds f p g as
  | .mkArray as =>
    modify fun g => {g with origins := g.origins.insert p}
    blockVars f (fv as)
    if let a :: _ := as then constrain p Γ r a
  | .arrayReserve n =>
    modify fun g => {g with origins := g.origins.insert p}
    blockVars f (av n)
  | .arrayReplicate n a =>
    modify fun g => {g with origins := g.origins.insert p}
    blockVars f (av n ++ av a)
    constrain p Γ r a
  | .arraySetCow y i a =>
    link p (f,some y)
    blockVars f (av i ++ av a)
    constrain p Γ r a
  | .arrayPushCow y a =>
    link p (f,some y)
    blockVars f (av a)
    constrain p Γ r a
  | .arraySwapCow y i j =>
    link p (f,some y)
    blockVars f (av i ++ av j)
  | .arrayLen _ => block p
  | .arrayGet y i none =>
    block p
    blockVars f (av i)
    let a : Port := (f,some y)
    match columns x b 0 with
    | none => block a
    | some n => modify fun g => {g with need := g.need.insert a (max n (g.need[a]?.getD 0))}
  | _ =>
    block p
    blockVars f (reads r)
    match r with
    | .mkPap g .. => boundary ds g
    | .papData _ targets .. => targets.forM fun (g,_) => boundary ds g
    | .applyN .. | .dispatch .. => modify fun g => {g with dynamic := true}
    | .runtimeCall (.ref .ptrEq) _ => modify fun g => {g with identity := true}
    | _ => pure ()

private def component (g : Graph) : Nat → List Port → Std.TreeSet Port → List Port →
    Option (Std.TreeSet Port × List Port)
  | _, [], seen, acc => some (seen,acc)
  | 0, _, _, _ => none
  | n+1, p :: ps, seen, acc =>
    if seen.contains p then component g n ps seen acc
    else component g n (g.adj[p]?.getD [] ++ ps) (seen.insert p) (p::acc)

private def choose (g : Graph) : Selection := Id.run do
  if g.identity || g.fixed.isEmpty then return {}
  let mut out : Selection := {}
  let mut seen : Std.TreeSet Port := {}
  -- At most one pop per directed edge, plus the starting node.
  let budget := g.adj.foldl (fun n _ ns => n + ns.length) 1
  for (root,k) in g.fixed do
    if seen.contains root then continue
    let some (next,ps) := component g budget [root] seen [] | return {}
    seen := next
    if !ps.any g.origins.contains then continue
    if ps.any (fun p => g.blocked.contains p || g.exclude.contains p.1 ||
        (g.need[p]?.getD 0) > k.val || (g.fixed[p]?.any (fun w => w.val != k.val))) then
      continue
    for p in ps do out := out.insert p k
  return out

/-- An edit is constructed with its proof. Failure to construct any
    requested edit aborts the conversion before publishing a table. -/
private def rewrite (s : Selection) (f : Nat) (Γ : FactCtx) (x : Nat) (b : AnfExp)
    (rep : SlotRep) : ∀ r, Option (Pass.Edit Γ (.letVal x r b rep))
  | .arrayGet a i none =>
    match s[(f,some a)]? with
    | some w => reader Γ w.property x a i b rep
    | none => some (Pass.stationary _ _)
  | r =>
    match s[(f,some x)]? with
    | none => some (Pass.stationary _ _)
    | some w =>
      if (match r with | .atom _ | .directCall .. => true | _ => false) then
        some (Pass.stationary _ _)
      else (writer Γ _ w.property r).map (fun t => Pass.replace (rep := rep) t x b)

private def emitLet {b : AnfExp} (x : Nat) (r : AnfRhs) (rep : SlotRep)
    (t : Pass.Tree (Γ.bind x (Γ.infer r)) b) (s : Selection) (f : Nat) :
    Option (Pass.Tree Γ (.letVal x r b rep)) := do
  let e ← rewrite s f Γ x t.out rep r
  return ⟨e.val,none,by
    intro ds ρ σ js hg eq
    change ρ = σ at eq
    subst σ
    exact (Pass.letCongr (rep := rep) (x := x) (r := r) rfl
      (fun _ _ hv => t.ok (hg.bind _ (hg.infer hv)) (Pass.fitsSelf ..))).trans (e.property hg)⟩

private abbrev Build (α : Type) := Selection → Option α

mutual
private def plan (ds : TableInfo) (f : Nat) (js : Labels) (Γ : FactCtx) :
    ∀ e, StateM Graph (Build (Pass.Tree Γ e))
  | .letVal x r b rep => do
    note ds f Γ x r b
    let t ← plan ds f js (Γ.bind x (Γ.infer r)) b
    return fun s => do emitLet x r rep (← t s) s f
  | .ifScalar c l r => do
    blockVars f (av c)
    let a ← plan ds f js (Γ.test c true) l
    let b ← plan ds f js (Γ.test c false) r
    return fun s => do return Pass.ifNode c (← a s) (← b s)
  | .jp j ps u e => do
    let scope := (j,ps) :: js
    let a ← plan ds f scope (Γ.params ps) u
    let b ← plan ds f scope Γ e
    return fun s => do return Pass.jpNode j ps (← a s) (← b s)
  | .cases x as d => do
    block (f,some x)
    let t ← arms ds f js Γ x as d
    return fun s => (t s).map (Pass.caseNode x)
  | e => do
    match e with
    | .ret a => connect f (f,none) a
    | .tailCall g as => call ds f (f,none) g as
    | .jmp j as =>
      match js.lookup j with
      | some ps => actuals f f ps as
      | none => blockVars f (fv as)
    | _ => modify fun g => {g with identity := true}
    return fun _ => some (Pass.walk {} 0 Γ e)
termination_by e => sizeOf e

private def arms (ds : TableInfo) (f : Nat) (js : Labels) (Γ : FactCtx) (x : Nat) :
    ∀ as d, StateM Graph (Build (Pass.Arms Γ x as d))
  | [], none => pure (fun _ => some ⟨[],none,none,by intro _ _ _ _ _ _ _ _ n; exact Rel.const _ _⟩)
  | [], some e => do
    let t ← plan ds f js Γ e
    return fun s => do
      let q ← t s
      return ⟨[],some q.out,q.uses,by intro _ _ _ _ _ h a _; exact q.ok h a⟩
  | .mk tag sc ps e :: as, d => do
    blockVars f ps
    let t ← plan ds f js (Γ.arm x tag sc ps) e
    let u ← arms ds f js Γ x as d
    return fun s => do return Pass.consArm tag sc ps (← t s) (← u s)
termination_by as d => sizeOf as + sizeOf d
end

private def Good (d w : AnfFunDecl) : Prop :=
  d.params = w.params ∧ ∀ ts (vs : List PureVal), d.params.length = vs.length →
    let ρ := PureEnv.bindMany [] (d.params.map Prod.fst) vs
    Same (E ts ρ [] d.body) (E ts ρ [] w.body)

private abbrev Output (ds : Table) := {os : Table // ∀ i : Nat, Option.Rel Good ds[i]? os[i]?}

/-- Remove a constructor or alias only when its operands were already
    bound. An unbound field must still fail even if no row escapes. -/
def discard (Γ : FactCtx) : ∀ r, Option (PLift (Pass.Total Γ r))
  | .atom a =>
    if h : (av a).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        cases a with
        | scalar u => exact ⟨.scalar u,fun _ => rfl⟩
        | var y =>
          obtain ⟨v,hv⟩ := Pass.bound hg h y (by simp [av])
          exact ⟨v,fun _ => hv⟩⟩
    else none
  | .ctorBox t as =>
    if h : (fv as).all (fun x => (Γ.lookup x).isSome) then
      some ⟨by
        intro ds ρ hg
        obtain ⟨vs,hv,_⟩ := available (as := as) (Pass.bound hg h) (fun _ hx => hx)
        exact ⟨.ctor t vs,by intro; simp [evalPureRhs,hv]⟩⟩
    else none
  | _ => none

private def cleanup := Pass.build {demand := true, discard}

private def compile (ds : TableInfo) (f : Nat) : ∀ rows, StateM Graph (Build (Output rows))
  | [] => pure (fun _ => some ⟨[],by intro i; simp⟩)
  | d :: rows => do
    if !NoShadowDecl d then modify fun g => {g with exclude := g.exclude.insert f}
    let Γ := ({layout := d.layout} : FactCtx).params (d.params.map Prod.fst)
    let t ← plan ds f [] Γ d.body
    let tail ← compile ds (f+1) rows
    return fun s => do
      let e ← t s
      let u ← tail s
      let w := {d with body := e.out}
      return ⟨{w with body := cleanup.edit w} :: u.val,by
        intro i
        cases i with
        | zero =>
          apply Option.Rel.some
          refine ⟨rfl,?_⟩
          intro ts vs hl
          exact Same.trans (e.ok ((FactCtx.empty [] d.layout).params (vs := vs)
            (ps := d.params.map Prod.fst) (by simp [hl])) (Pass.fitsSelf ..))
            (cleanup.ok w vs hl ts)
        | succ i => exact u.property i⟩

private theorem calls {ds : Table} (o : Output ds) (n : Nat) :
    Bodies ds o.val n ∧ Calls ds o.val n ∧ (∀ ρ r, Rel n (R ds ρ r) (R o.val ρ r)) ∧
      (∀ v vs, Rel n (A ds v vs) (A o.val v vs)) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,
      fun _ _ => Rel.zero ..⟩
  | succ n ih =>
    obtain ⟨e,c,r,a⟩ := ih
    have same := identical e c r
    refine ⟨same,?_,rhsStep c a,applyStep c a⟩
    intro f vs
    have eq (ts : Table) : C ts f vs =
        match ts[f]? with
        | some d => if d.params.length == vs.length then
            E ts (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body else now none
        | none => now none := by
      funext i
      simp only [C,evalPureModule]
      cases ts[f]? <;> simp only [] <;> first | rfl | split <;> rfl
    rw [eq,eq]
    generalize hd : ds[f]? = d
    generalize hw : o.val[f]? = w
    have h := o.property f
    rw [hd,hw] at h
    cases h with
    | none => exact Rel.const _ _
    | @some d w h =>
      simp only [← h.1]
      split
      next len =>
        have hl := eq_of_beq len
        exact ⟨Pass.chain (same _ _ d.body).1 (h.2 _ vs hl),
          Pass.chain (same _ _ w.body).2 (fun i => (h.2 _ vs hl i).symm)⟩
      next => exact Rel.const _ _

mutual
private def hasRows : AnfExp → Bool
  | .letVal _ (.arraySetCow ..) _ _ | .letVal _ (.arrayPushCow ..) _ _
  | .letVal _ (.arrayReplicate ..) _ _ | .letVal _ (.mkArray (_::_)) _ _ => true
  | .letVal _ _ b _ => hasRows b
  | .jp _ _ a b | .ifScalar _ a b => hasRows a || hasRows b
  | .cases _ as d => hasRowsIn as || (match d with | some b => hasRows b | none => false)
  | _ => false
private def hasRowsIn : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => hasRows b || hasRowsIn as
end

private def candidate (m : AnfModule) (exports : List Nat) : Option (Output m.funcs) := do
  guard (m.funcs.any fun d => hasRows d.body)
  let ds := m.funcs.toArray
  let (build,g) := (compile ds 0 m.funcs).run {}
  let roots := if g.dynamic then List.range ds.size else m.entryFunc :: exports
  let s := choose ((roots.forM (boundary ds)).run g).2
  guard (!s.isEmpty)
  build s

/-- A successful conversion keeps every public parameter and result ABI.
    Supply all external roots, including aliases, before pruning the table. -/
def transform (m : AnfModule) (exports : List Nat := []) : AnfModule :=
  {m with funcs := match candidate m exports with
    | some o => o.val
    | none => m.funcs}

theorem sound (m : AnfModule) (exports : List Nat) (f : Nat) (vs : List PureVal) (v : PureVal) :
    (∃ i, C m.funcs f vs i = some v) ↔
    (∃ i, C (transform m exports).funcs f vs i = some v) := by
  unfold transform
  cases candidate m exports with
  | none => rfl
  | some o =>
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨k,hk⟩ := ((calls o (i+1)).2.1 f vs).1 i (by omega) v h
      exact ⟨k,hk k (Nat.le_refl _)⟩
    · rintro ⟨i,h⟩
      obtain ⟨k,hk⟩ := ((calls o (i+1)).2.1 f vs).2 i (by omega) v h
      exact ⟨k,hk k (Nat.le_refl _)⟩

/-- Logical rows used by the ANF simulation. The matching physical slot
    is given by `literal_layout`, with no row pointer or per-row tag. -/
def logical (a : FlatStructArray k) : PureVal := (FlatArrayIso k a.stride).box a.toArray

theorem slab_reserve (hk : FlatStride k) (n : UInt64) :
    FlatOp.eval k .reserve [.scalar n] = some (logical (.empty k hk)) := by
  simp [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval]

theorem slab_replicate (hk : FlatStride k) (n : UInt64) (v : TupleK k) :
    FlatOp.eval k .replicate (.scalar n :: (FlatValue.tuple k).rep.pack v) =
      some (logical (.ofArray (Array.replicate n.toNat v) hk)) := by
  simp [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval,FlatValue.tuple]

theorem slab_push (a : FlatStructArray k) (v : TupleK k) :
    FlatOp.eval k .push (logical a :: (FlatValue.tuple k).rep.pack v) =
      some (logical (a.push v)) := by
  simp [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval,FlatValue.tuple]

theorem slab_set (a : FlatStructArray k) (i : UInt64) (v : TupleK k) :
    FlatOp.eval k .set (logical a :: .scalar i :: (FlatValue.tuple k).rep.pack v) =
      some (logical (a.set! i.toNat v)) := by
  simp [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval,FlatValue.tuple]
  intro hi
  apply List.ext_getElem
  · simp
  · intro j hj _
    simp at hj
    simp [show i.toNat ≠ j by omega]

def swap (a : FlatStructArray k) (i j : Nat) : FlatStructArray k :=
  match a.get? i, a.get? j with
  | some x, some y => (a.set! i y).set! j x
  | _, _ => a

theorem slab_swap (a : FlatStructArray k) (i j : UInt64) :
    FlatOp.eval k .swap [logical a,.scalar i,.scalar j] =
      some (logical (swap a i.toNat j.toNat)) := by
  simp only [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval,swap,
    List.getElem?_map,Array.getElem?_toList,FlatStructArray.get?_eq]
  cases a.toArray[i.toNat]? <;> cases a.toArray[j.toNat]? <;> simp

theorem slab_read (a : FlatStructArray k) (i : UInt64) (j : Fin k) (d : Option UInt64) :
    FlatOp.eval k (.read j.val d) [logical a,.scalar i] =
      if hi : i.toNat < a.size then some (.scalar (a.read ⟨i.toNat,hi⟩ j))
      else d.map PureVal.scalar := by
  simp only [logical,FlatArrayIso,FlatValue.arrayIso,FlatOp.eval,List.getElem?_map,
    Array.getElem?_toList,← FlatStructArray.get?_eq]
  by_cases hi : i.toNat < a.size
  · simp [FlatStructArray.get?,hi,FlatValue.tuple,FlatStructArray.get,j.isLt]
  · simp [FlatStructArray.get?,hi]

end Sinter.Core.FlatArrayRep
