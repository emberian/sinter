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

/-- This is also the program expanded by the SSA emitter. The result
    of get, swap and take is the word loaded before executing the steps. -/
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
end Sinter.Perceus
