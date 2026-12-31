-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.FlatStructArray

set_option autoImplicit false
namespace Sinter.Core.FlatStructArrayTest

-- BEGIN native workload
structure ENode4 where
  op : UInt64
  lhs : UInt64
  rhs : UInt64
  cost : UInt64
  deriving Inhabited, DecidableEq

private def fillRows (a : Array ENode4) : Nat → Array ENode4
  | 0 => a
  | n+1 =>
    let x := n.toUInt64
    fillRows (a.push ⟨x, x+1, x+2, x+3⟩) n

@[export ip10_fill]
def fill (n : Nat) := fillRows (Array.mkEmpty n) n

-- An odd multiplier visits all 65536 slots before repeating.
private def updateRows (a : Array ENode4) (n : UInt64) : Array ENode4 :=
  if h : n = 0 then a else
    let i := ((n-1) * 40503 &&& 65535).toNat
    let p := a[i]!
    updateRows (a.set! i ⟨p.op + 1, p.lhs + 3, p.rhs + 5, p.cost + 7⟩) (n-1)
termination_by n.toNat
decreasing_by
  have hn : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le n 1 (by change 1 ≤ n.toNat; omega)]
  change n.toNat - 1 < n.toNat
  omega

@[export ip10_update]
def update (a : Array ENode4) (steps : Nat) := updateRows a steps.toUInt64

@[export ip10_sweep]
def sweep (a : Array ENode4) : UInt64 :=
  a.foldl (fun acc p => acc + p.op + p.lhs + p.rhs + p.cost) 0

def overwrite (a : Array ENode4) (i : Nat) (x : UInt64) :=
  a.setIfInBounds i ⟨x, 100, 101, 102⟩

def grow (a : Array ENode4) (x : UInt64) := a.push ⟨x, 200, 201, 202⟩
-- END native workload

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

def node : FlatValue ENode4 4 :=
  (FlatValue.tuple 4).map (fun t => ⟨t[0], t[1], t[2], t[3]⟩)
    (fun e => #v[e.op, e.lhs, e.rhs, e.cost]) (by intro e; rfl)

/-- The exact benchmark loop expressed on the word model. The kernel
checks all iteration counts. The native gate checks the emitted slab and
its allocation behavior separately. -/
private def flatUpdates (a : FlatStructArray 4) : Nat → FlatStructArray 4
  | 0 => a
  | m+1 =>
    let i := (m.toUInt64 * 40503 &&& 65535).toNat
    let t := a.get! i
    flatUpdates (a.set! i #v[t[0]+1, t[1]+3, t[2]+5, t[3]+7]) m

private theorem node_get (xs : Array ENode4) (i : Nat) :
    (node.flatten xs).get! i = node.row xs[i]! := by
  rw [FlatStructArray.get!_eq, FlatValue.flatten, FlatStructArray.toArray_ofArray]
  by_cases hi : i < xs.size
  · simp [hi]
  · simp [hi]
    decide +kernel

private theorem updates_agree (xs : Array ENode4) (n : UInt64) :
    node.flatten (updateRows xs n) = flatUpdates (node.flatten xs) n.toNat := by
  rw [updateRows]
  split
  next h => subst n; rfl
  next h =>
    have hn : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    have step : n.toNat = (n-1).toNat + 1 := by
      rw [UInt64.toNat_sub_of_le n 1 (by change 1 ≤ n.toNat; omega)]
      change n.toNat = n.toNat - 1 + 1
      omega
    rw [step, flatUpdates]
    dsimp only
    have bits (v : UInt64) : v.toNat.toUInt64 = v := UInt64.ofNat_toNat (x := v)
    simp only [bits, node_get, updates_agree _ (n-1), FlatValue.flatten_set!]
    rfl
termination_by n.toNat
decreasing_by omega

theorem bench_agrees (xs : Array ENode4) (steps : Nat) :
    let a := flatUpdates (node.flatten xs) steps.toUInt64.toNat
    node.flatten (update xs steps) = a ∧
    a.foldl (fun acc t => acc + t[0] + t[1] + t[2] + t[3]) 0 = sweep (update xs steps) := by
  dsimp only [update]
  rw [← updates_agree, FlatStructArray.foldl_eq, FlatValue.flatten,
    FlatStructArray.toArray_ofArray, Array.foldl_map]
  exact ⟨rfl, rfl⟩

example (x y : Float) :
    (FlatValue.float.prod FlatValue.float).row (x, y) = #v[x.toBits, y.toBits] := rfl

private def slab := node.flatten (fill 3)
private def patch : TupleK 4 := #v[91,92,93,94]

#tooth wrong_stride :
    slab.get? 1 = some #v[1,2,3,4] ∧
    slab.words.extract 1 5 ≠ (slab.get! 1).toArray ∧
    (slab.set! 1 patch).words = #[2,3,4,5,91,92,93,94,0,1,2,3]

#tooth bounds :
    slab.get? 3 = none ∧ (slab.set! 3 patch).words = slab.words ∧
    (slab.push patch).get? 3 = some patch ∧ (slab.push patch).size = 4

private def shared : FlatStructArray.Roots 4 := ⟨#[slab], 0, 0⟩
private def splitRoots := shared.set! 1 patch
private def overwritten := shared.heap.set! 0 (shared.current.set! 1 patch)

#tooth mutated_alias :
    shared.rc = 2 ∧ splitRoots.rc = 1 ∧ splitRoots.heap.size = 2 ∧
    splitRoots.snapshot.words = slab.words ∧ splitRoots.current.get? 1 = some patch ∧
    overwritten[shared.reader.val]?.map (·.words) ≠ some slab.words ∧
    (splitRoots.set! 2 patch).heap.size = 2 ∧ (splitRoots.set! 2 patch).snapshot.words = slab.words

#tooth fold_order :
    slab.foldl (fun (acc : UInt64) t => acc * (10 : UInt64) + t[0]) 0 = 210 ∧
    (FlatStructArray.empty 1).foldl (fun acc t => acc + t[0]) 42 = 42

#tooth nested_fields :
    ((FlatValue.word.prod FlatValue.word).prod FlatValue.word).row ((5,6),7) = #v[5,6,7]

#tooth reject_bad_rows :
    ((FlatArrayIso 2).unpack [.array [.scalar 1]]).isNone = true ∧
    ((FlatArrayIso 2).unpack [.array [.scalar 1, .ctor 0 []]]).isNone = true

#tooth stride_limits : ¬ FlatStride 0 ∧ FlatStride 1 ∧ FlatStride 8 ∧ ¬ FlatStride 9

#tooth tuple_round_trip :
    ((FlatArrayIso 2).unpack ((FlatArrayIso 2).pack #[#v[1,2], #v[3,4]])) =
      some #[#v[1,2], #v[3,4]]

#tooth widest_row :
    ((FlatStructArray.empty 8).push #v[1,2,3,4,5,6,7,8]).get? 0 =
      some #v[1,2,3,4,5,6,7,8]

#print axioms FlatStructArray.header
#print axioms FlatStructArray.ofArray_toArray
#print axioms FlatValue.float
#print axioms FlatValue.pack_array
#print axioms FlatArrayIso
#print axioms bench_agrees
#print axioms flatStructArray_get_set
#print axioms flatStructArray_push_size
#print axioms flatStructArray_simulates
#print axioms FlatStructArray.Roots.cow_set

end Sinter.Core.FlatStructArrayTest
