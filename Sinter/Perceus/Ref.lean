-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObjectHeader

set_option autoImplicit false
namespace Sinter.Perceus

def refObjTag : UInt16 := 0xFFFA

inductive RefOp where
  | new | get | set | swap | take | put | ptrEq
  deriving DecidableEq, Repr, Inhabited

namespace RefOp

/-- The cell owns one edge. Take transfers that edge and leaves the
    unoccupied word zero, which is neither a pointer nor a tagged value. -/
inductive Step where
  | retain | release | store | clear
  deriving Repr, DecidableEq

/-- Logical ownership actions. The SSA emitter saves the old word first
    and publishes a replacement before releasing the saved edge. -/
def steps : RefOp → List Step
  | .get => [.retain]
  | .set => [.release, .store]
  | .new | .put | .swap => [.store]
  | .take => [.clear]
  | .ptrEq => []

/-- Count references to an arbitrary tracked heap address, including
    aliases held outside the operation. A scalar contributes no edge. -/
def edge (p v : Nat) : Nat := if v = p then 1 else 0

structure State where
  slot : Nat
  count : Nat
  deriving DecidableEq, Repr

def run (p new : Nat) : List Step → State → Option State
  | [], s => some s
  | .retain :: ops, s => run p new ops { s with count := s.count + edge p s.slot }
  | .release :: ops, s =>
    if s.count < edge p s.slot then none
    else run p new ops { s with count := s.count - edge p s.slot }
  | .store :: ops, s => run p new ops { s with slot := new }
  | .clear :: ops, s => run p new ops { s with slot := 0 }

theorem get_conserves (p old outside : Nat) :
    run p 0 (steps .get) ⟨old, outside + edge p old⟩ =
      some ⟨old, outside + edge p old + edge p old⟩ := rfl

theorem set_conserves (p old new outside : Nat) :
    run p new (steps .set) ⟨old, outside + edge p old + edge p new⟩ =
      some ⟨new, outside + edge p new⟩ := by
  simp only [steps, run, ite_eq_right (by omega : ¬outside + edge p old + edge p new < edge p old)]
  congr 2
  omega

/-- Deletion logging must see the live old word. Updating the slot
    before releasing that saved word gives the same final count,
    including when the two values alias. -/
theorem publish_then_release (p old new outside : Nat) :
    let total := outside + edge p old + edge p new
    run p new (steps .set) ⟨old,total⟩ =
      some ⟨new, total - edge p old⟩ := by
  dsimp only
  rw [set_conserves]
  congr 2
  omega

theorem transfer_conserves (p old new outside : Nat) :
    run p new (steps .swap) ⟨old, outside + edge p old + edge p new⟩ =
      some ⟨new, outside + edge p new + edge p old⟩ ∧
    run p new (steps .take ++ steps .put) ⟨old, outside + edge p old + edge p new⟩ =
      some ⟨new, outside + edge p new + edge p old⟩ := by
  rw [Nat.add_right_comm outside]
  exact ⟨rfl,rfl⟩

/-- #tooth. A missed retain loses the snapshot. A second release
    underflows the last owner. Storing alone leaks the overwritten edge. -/
theorem tooth_ref_ownership :
    run 128 0 (steps .get) ⟨128,1⟩ = some ⟨128,2⟩ ∧
    run 128 0 [] ⟨128,1⟩ ≠ some ⟨128,2⟩ ∧
    run 128 160 (steps .set) ⟨128,1⟩ = some ⟨160,0⟩ ∧
    run 128 160 [.release,.release,.store] ⟨128,1⟩ = none ∧
    run 128 160 [.store] ⟨128,1⟩ ≠ some ⟨160,0⟩ ∧
    run 128 128 (steps .set) ⟨128,2⟩ = some ⟨128,1⟩ ∧
    run 128 128 (steps .swap) ⟨160,1⟩ = some ⟨128,1⟩ ∧
    run 128 128 (steps .take ++ steps .put) ⟨160,1⟩ = some ⟨128,1⟩ ∧
    run 128 128 [.clear,.release] ⟨160,1⟩ ≠ some ⟨128,1⟩ := by decide +kernel

end RefOp

/-- Promote on the retain that would create the 64th owner. -/
def stickyRc : UInt64 := 64
def runtimeStickyDupIdx : UInt16 := 32

/-- Aligned references plus two select the cycle collector at a tick. -/
def refTickTag : UInt64 := 2

namespace RefOp

/-- A trial removes just the edges originating inside the discovered
    subgraph. The worklist adds back exactly the edges from live sources.
    Counts include multiplicity, even for repeated elements of an array. -/
def residual (rc internal : Nat) := rc - internal

theorem trial_conserves (outside live dead : Nat) :
    residual (outside + live + dead) (live + dead) + live = outside + live := by
  unfold residual
  omega

theorem trial_collects_iff (outside live dead : Nat) :
    residual (outside + live + dead) (live + dead) + live = 0 ↔
      outside = 0 ∧ live = 0 := by
  rw [trial_conserves]
  omega

/-- The restore pass starts with every positive residual. Each scanned
    edge from a restored node makes its destination live. Thus no path
    from a register, a deferred drop or an outside heap cell can be lost. -/
inductive Reach (root : Nat → Prop) (arc : Nat → Nat → Prop) : Nat → Prop
  | start {x} : root x → Reach root arc x
  | step {x y} : Reach root arc x → arc x y → Reach root arc y

theorem trial_preserves_reachable {root : Nat → Prop} {arc : Nat → Nat → Prop}
    {after : Nat → Nat} (seed : ∀ x, root x → 0 < after x)
    (scan : ∀ x y, 0 < after x → arc x y → 0 < after y)
    {x} (path : Reach root arc x) : 0 < after x := by
  induction path with
  | start h => exact seed _ h
  | step _ e ih => exact scan _ _ ih e

theorem promote_preserves_layout (rc : UInt32) (tag : UInt16) (scan raw : UInt8) :
    let h := packSplitObjHdr rc tag scan raw &&& 0xffffffff00000000
    unpackObjRc h = 0 ∧ unpackObjTag h = tag ∧
    unpackObjNumScanFields h = scan ∧ unpackObjNumRawWords h = raw := by
  have clear : packSplitObjHdr rc tag scan raw &&& 0xffffffff00000000 =
      packSplitObjHdr 0 tag scan raw := by
    unfold packSplitObjHdr packObjHdr
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft,
      UInt32.toBitVec_toUInt64, UInt16.toBitVec_toUInt64]
    rw [show (0xffffffff00000000 : UInt64).toBitVec = (~~~(0#64)) <<< 32 from rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.shiftLeft_eq',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_zero,
      BitVec.getLsbD_setWidth, show ((32 : UInt64).toBitVec % 64).toNat = 32 from rfl,
      show ((48 : UInt64).toBitVec % 64).toNat = 48 from rfl]
    by_cases h : i < 32
    · simp [h, show ¬32 ≤ i by omega, show ¬48 ≤ i by omega]
    · rw [BitVec.getLsbD_of_ge rc.toBitVec i (by omega)]
      simp [hi, show 32 ≤ i by omega, show i - 32 < 64 by omega]
  rw [clear]
  obtain ⟨a,b,c,d,_⟩ := unpack_packSplitObjHdr 0 tag scan raw
  exact ⟨a,b,c,d⟩

end RefOp
end Sinter.Perceus
