-- SPDX-License-Identifier: AGPL-3.0-only
import Trjitt.AxiomGate
import CallArityReference

/-- Fuse range construction on both legs of the measurement. The accumulator
    is still a function before the ANF pass and consumes its predecessor once. -/
noncomputable def countedState (n seed : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (stateStep seed)
    (fun i prior => stateStep (prior i)) n 7

theorem rangeActions (n seed : Nat) :
    (List.range n).foldl (fun (prior : Nat → Nat) i => stateStep (prior i)) (stateStep seed) =
    Nat.rec (motive := fun _ => Nat → Nat) (stateStep seed)
      (fun i prior => stateStep (prior i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem foldlState_counted : foldlState = countedState := by
  funext n seed
  exact congrFun (rangeActions n seed) 7

#trjitt_verify_axioms rangeActions
#trjitt_verify_axioms foldlState_counted

def applyStep (f : Nat → Nat) (s : Nat) : Nat := f s

noncomputable def loopClosure (n delta : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 3
    (fun _ s => applyStep (fun x => Nat.add x delta) s) n
