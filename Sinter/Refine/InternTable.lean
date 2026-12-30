/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.KernelAst

/-! Transaction-local symbols. Zero in a bucket means vacant. Occupied buckets
store a row number plus one, so an ID is always a zero-based array index.
No hash, symbol number or probe position is a persistent declaration key. -/
set_option autoImplicit false
namespace Sinter.Frontend

abbrev SymId := UInt32

def KName.indexHash : KName → UInt64
  | .anonymous => 14695981039346656037
  | .num p n => mixHash (mixHash p.indexHash 1) (hash n)
  | .str p s => mixHash (mixHash p.indexHash 2) (hash s)

instance : Hashable KName := ⟨KName.indexHash⟩

namespace LinearProbe

/-- Reduce the hash before converting it. A high hash bit must not
allocate a bignum for every probe of a small table. No probe reads
the starting position when the bucket array is empty. -/
@[inline] def home (h : UInt64) (size : Nat) :=
  if size == 0 then 0
  else if size < 2^64 then (h % size.toUInt64).toNat else h.toNat

theorem home_eq (h : UInt64) {size : Nat} (positive : 0 < size) :
    home h size = h.toNat % size := by
  simp only [home,beq_eq_false_iff_ne.mpr (Nat.ne_of_gt positive),Bool.false_eq_true,↓reduceIte]
  split
  next small =>
    rw [UInt64.toNat_mod,show size.toUInt64.toNat = size from Nat.mod_eq_of_lt small]
  next large =>
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h.toNat_lt (Nat.le_of_not_gt large))]

@[inline] def next (i size : Nat) := if i+1 < size then i+1 else 0

/-- A bounded walk also terminates on a malformed or full table. -/
@[specialize] def probe (slots : Array UInt32) (matchesRow : SymId → Bool) : Nat → Nat → Nat
  | 0, _ => slots.size
  | fuel+1, i =>
    let x := slots[i]?.getD 0
    if x == 0 || matchesRow (x-1) then i
    else probe slots matchesRow fuel (next i slots.size)

/-- A witness only constrains the prefix before the desired row. It does
not impose canonical placement, insertion order or a particular capacity. -/
inductive Reaches (slots : Array UInt32) (test : SymId → Bool) (pos : Nat) : Nat → Nat → Prop
  | here {n} (stop : (slots[pos]?.getD 0 == 0 || test (slots[pos]?.getD 0 - 1)) = true) :
      Reaches slots test pos (n+1) pos
  | step {i n} (skip : (slots[i]?.getD 0 == 0 || test (slots[i]?.getD 0 - 1)) = false)
      (rest : Reaches slots test pos n (next i slots.size)) : Reaches slots test pos (n+1) i

theorem Reaches.probe_eq {s test p n i} (h : Reaches s test p n i) :
    probe s test n i = p := by
  induction h with
  | here stop => simp only [probe, stop, ↓reduceIte]
  | step skip _ ih => simp only [probe, skip, Bool.false_eq_true, ↓reduceIte, ih]

@[inline] def row? (slots : Array UInt32) (i : Nat) : Option SymId :=
  let x := slots[i]?.getD 0
  if x == 0 then none else some (x-1)

theorem probe_sound {s : Array UInt32} {test : SymId → Bool} {i n id}
    (h : row? s (probe s test n i) = some id) : test id = true := by
  induction n generalizing i with
  | zero => simp [probe,row?] at h
  | succ n ih =>
    simp only [probe] at h
    split at h
    · rename_i stop
      simp only [row?] at h
      split at h
      · contradiction
      · rename_i nz
        rw [← Option.some.inj h]
        exact (Bool.or_eq_true _ _ |>.mp stop).resolve_left nz
    · exact ih h

def capacity (count : Nat) := max 16 (2*count)

@[specialize] def grow (n : Nat) (hashRow : Nat → UInt64) : Array UInt32 := Id.run do
  let cap := capacity (n+1)
  let mut out := Array.replicate cap (0 : UInt32)
  for i in [:n] do
    let j := probe out (fun _ => false) cap (home (hashRow i) cap)
    out := out.set! j (i+1).toUInt32
  return out

end LinearProbe
open LinearProbe

structure InternTable where
  names : Array KName := #[]
  buckets : Array UInt32 := #[]
  deriving Inhabited

namespace InternTable

def reserve (n : Nat) : InternTable :=
  ⟨Array.emptyWithCapacity n, Array.replicate (capacity n) 0⟩

@[inline] def resolve (t : InternTable) (i : SymId) := t.names[i.toNat]?

@[inline] private def test (t : InternTable) (n : KName) (i : SymId) : Bool :=
  t.resolve i == some n

@[inline] private def seek (t : InternTable) (n : KName) :=
  probe t.buckets (t.test n) t.buckets.size (home n.indexHash t.buckets.size)

@[inline] def find? (t : InternTable) (n : KName) : Option SymId :=
  row? t.buckets (t.seek n)

@[inline] def contains (t : InternTable) (n : KName) := (t.find? n).isSome

/-- Grow before 75% occupancy. Return none on exhaustion instead of
wrapping an ID to the sentinel. Rehash only row numbers. -/
def intern? (t : InternTable) (n : KName) : Option (SymId × InternTable) := do
  let p := t.seek n
  if let some i := row? t.buckets p then return (i,t)
  let size := t.names.size
  guard (size < 4294967295)
  let (b,j) := if 4*(size+1) > 3*t.buckets.size then
      let b := grow size fun i => t.names[i]!.indexHash
      (b,probe b (fun _ => false) b.size (home n.indexHash b.size))
    else (t.buckets,p)
  guard (j < b.size)
  return (size.toUInt32,⟨t.names.push n,b.set! j (size+1).toUInt32⟩)

def intern (t : InternTable) (n : KName) : SymId × InternTable :=
  match t.intern? n with
  | some x => x
  | none => panic! "symbol capacity exceeded"

def Wf (t : InternTable) : Prop :=
  t.names.size < 4294967296 ∧
  (∀ p i, row? t.buckets p = some i → i.toNat < t.names.size) ∧
  ∀ i n, t.resolve i = some n → ∃ p, row? t.buckets p = some i ∧
    Reaches t.buckets (t.test n) p t.buckets.size (home n.indexHash t.buckets.size)

theorem find?_resolve {t : InternTable} (h : t.Wf) {n i} (hr : t.resolve i = some n) :
    t.find? n = some i := by
  obtain ⟨_,_,w⟩ := h
  obtain ⟨p,atP,path⟩ := w i n hr
  unfold find? seek
  rw [path.probe_eq, atP]

theorem intern_inj {t : InternTable} (h : t.Wf) {i j : SymId} {n : KName}
    (hi : t.resolve i = some n) (hj : t.resolve j = some n) : i = j :=
  Option.some.inj ((find?_resolve h hi).symm.trans (find?_resolve h hj))

end InternTable

def InternRel (t : InternTable) (f : KName → Option SymId) : Prop :=
  t.Wf ∧ ∀ n i, f n = some i ↔ t.resolve i = some n

theorem InternTable.rel {t : InternTable} (h : t.Wf) : InternRel t t.find? := by
  refine ⟨h, fun n i => ⟨fun e => ?_, InternTable.find?_resolve h⟩⟩
  have ok := LinearProbe.probe_sound (s := t.buckets) (test := t.test n)
    (n := t.buckets.size) (i := home n.indexHash t.buckets.size) e
  exact of_decide_eq_true (by simpa [InternTable.test] using ok)

/-- Dense values for an extensible set of names. -/
structure NameMap (α : Type) where
  ids : InternTable := {}
  values : Array α := #[]

namespace NameMap
def reserve {α} (n : Nat) : NameMap α := ⟨.reserve n,Array.emptyWithCapacity n⟩

@[inline] def find? {α} (m : NameMap α) (k : KName) : Option α := do
  let i ← m.ids.find? k
  m.values[i.toNat]?

@[inline] def insert {α} (m : NameMap α) (k : KName) (v : α) : NameMap α :=
  let (i,ids) := m.ids.intern k
  ⟨ids, if i.toNat == m.values.size then m.values.push v else m.values.setIfInBounds i.toNat v⟩

def keys {α} (m : NameMap α) := m.ids.names.toList
end NameMap

/-- Sparse per-symbol payloads. Dense rows permit all UInt32 keys, including
zero and UInt32.max, without allocating a table as large as the domain. -/
structure FlatSymMap (α : Type) where
  slots : Array UInt32 := #[]
  rows : Array (SymId × α) := #[]
  deriving Inhabited

namespace FlatSymMap
variable {α : Type}

@[inline] private def test (m : FlatSymMap α) (k i : SymId) :=
  (m.rows[i.toNat]?.map Prod.fst) == some k

private def start (m : FlatSymMap α) (k : SymId) := home (mixHash 37 k.toUInt64) m.slots.size

@[inline] private def seek (m : FlatSymMap α) (k : SymId) :=
  probe m.slots (m.test k) m.slots.size (m.start k)

def find? (m : FlatSymMap α) (k : SymId) : Option α := do
  let i ← row? m.slots (m.seek k)
  let (key,v) ← m.rows[i.toNat]?
  guard (key == k)
  return v

def insert (m : FlatSymMap α) (k : SymId) (v : α) : FlatSymMap α := Id.run do
  let p := m.seek k
  if let some i := row? m.slots p then
    return { m with rows := m.rows.setIfInBounds i.toNat (k,v) }
  let size := m.rows.size
  if size ≥ 4294967295 then panic! "symbol map capacity exceeded"
  let (b,j) := if 4*(size+1) > 3*m.slots.size then
      let b := grow size fun i => mixHash 37 (m.rows[i]?.map Prod.fst |>.getD 0).toUInt64
      (b, probe b (fun _ => false) b.size (home (mixHash 37 k.toUInt64) b.size))
    else (m.slots,p)
  return ⟨b.set! j (size+1).toUInt32, m.rows.push (k,v)⟩

/-- Relate an arbitrary mathematical partial map to its contents and
reachability. No condition on the order of unequal colliding keys. -/
structure Represents (m : FlatSymMap α) (lookup : SymId → Option α) : Prop where
  sound : ∀ (i : Nat) k v, m.rows[i]? = some (k,v) → lookup k = some v
  cover : ∀ k v, lookup k = some v → ∃ p i, row? m.slots p = some i ∧
    m.rows[i.toNat]? = some (k,v) ∧ Reaches m.slots (m.test k) p m.slots.size (m.start k)

theorem find?_eq_lookup {m : FlatSymMap α} {lookup : SymId → Option α}
    (h : m.Represents lookup) (k : SymId) : m.find? k = lookup k := by
  unfold find? seek
  cases e : lookup k with
  | some v =>
    obtain ⟨p,i,s,r,path⟩ := h.cover k v e
    rw [path.probe_eq, s]
    simp [r,guard]
  | none =>
    cases s : row? m.slots (probe m.slots (m.test k) m.slots.size (m.start k)) with
    | none => rfl
    | some i =>
      cases r : m.rows[i.toNat]? with
      | none => simp [r]
      | some pair =>
        obtain ⟨a,v⟩ := pair
        have ne : a ≠ k := by
          intro eq
          subst a
          have := h.sound _ _ _ r
          simp [e] at this
        simp [r,ne,guard]

end FlatSymMap

theorem InternTable.empty_wf : ({} : InternTable).Wf := by
  simp [Wf,resolve,row?]

theorem InternTable.intern?_of_resolve {t : InternTable} (h : t.Wf) {n i}
    (hr : t.resolve i = some n) : t.intern? n = some (i,t) := by
  have e := InternTable.find?_resolve h hr
  unfold InternTable.find? at e
  simp [InternTable.intern?,e]

theorem FlatSymMap.empty_represents {α} :
    ({} : FlatSymMap α).Represents (fun _ => none) := by
  constructor <;> simp

end Sinter.Frontend
