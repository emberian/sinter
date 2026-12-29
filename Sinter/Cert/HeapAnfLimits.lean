/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.CheckPerceusSim

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-! A compiler-independent boundary of the tagged calling convention.
The two source runs are successful checked elaborations. The target may
have any number of functions, any initial arenas, and its own fuel. -/

def distinguish : AnfModule :=
  ⟨[{ name := "distinguish", params := [(0,.owned)],
      body := .ifScalar (.var 0) (.ret (.scalar 1)) (.ret (.scalar 0)) }], 0⟩

def high : UInt64 := 0x8000000000000000

theorem distinguish_checked :
    compile distinguish = some (elabPerceusSafe distinguish) ∧
    evalPureModule 4 distinguish [.scalar 0] = some (.scalar 0) ∧
    evalPureModule 4 distinguish [.scalar high] = some (.scalar 1) ∧
    evalRcModule 4 (elabPerceusSafe distinguish) [.scalar 0] = .ok (.scalar 0,{}) ∧
    evalRcModule 4 (elabPerceusSafe distinguish) [.scalar high] = .ok (.scalar 1,{}) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms distinguish_checked

def resultWord : Option StepOutcome → Option UInt64
  | some (.returned w _ _) => some w
  | _ => none

variable {s : SinterModule} {arenas : Array ArenaView} {args : List UInt64}
  {x : UInt64} {k l : Nat}

theorem run_more {st : ExecState}
    (ok : resultWord (runSteps k s st) = some x) (more : Nat) :
    resultWord (runSteps (k + more) s st) = some x := by
  induction k generalizing st with
  | zero => contradiction
  | succ k ih =>
    rw [runSteps] at ok
    rw [Nat.succ_add, runSteps]
    cases h : stepState s st <;> rw [h] at ok
    · contradiction
    · rename_i o
      cases o with
      | next => exact ih ok
      | returned => exact ok
      | trapped => contradiction

#trjitt_verify_axioms run_more

theorem eval_more (ok : resultWord (evalModule k s args arenas) = some x) (le : k ≤ l) :
    resultWord (evalModule l s args arenas) = some x := by
  obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold evalModule at ok ⊢
  split at ok <;> rename_i hf
  · rw [dite_eq_left hf]
    dsimp only at ok ⊢
    split at ok <;> rename_i hb
    · rw [dite_eq_left hb]
      split at ok
      · split at ok
        · rename_i hn
          rw [ite_eq_left hn]
          exact run_more ok more
        · contradiction
      · contradiction
    · contradiction
  · contradiction

#trjitt_verify_axioms eval_more

/-- Even if the two runs are given different amounts of target fuel,
the same tagged input and empty heap cannot branch both ways. -/
theorem tooth_tagged_input_collision (s : SinterModule) (a : Array ArenaView) :
    ¬ ((∃ i, resultWord (evalModule i s [tagScalar 0] a) = some (tagScalar 0)) ∧
       (∃ j, resultWord (evalModule j s [tagScalar high] a) = some (tagScalar 1))) := by
  rintro ⟨⟨i,hi⟩,j,hj⟩
  rw [show tagScalar high = tagScalar 0 from rfl] at hj
  have e := (eval_more hi (Nat.le_max_left i j)).symm.trans (eval_more hj (Nat.le_max_right i j))
  exact (by decide : tagScalar 0 ≠ tagScalar 1) (Option.some.inj e)

#trjitt_verify_axioms tooth_tagged_input_collision

/-- This observation discards the output heap, requires just one input
argument, and only examines the results of fault-free scalar returns. -/
def ScalarObservation (r : AnfModule) (s : SinterModule) (a : Array ArenaView) :=
  ∀ (x y : UInt64) (k : Nat) (h : RcHeap),
    evalRcModule k r [.scalar x] = .ok (.scalar y,h) →
    ∃ j, resultWord (evalModule j s [tagScalar x] a) = some (tagScalar y)

theorem tooth_no_unrestricted_lowering (s : SinterModule) (a : Array ArenaView) :
    ¬ ScalarObservation (elabPerceusSafe distinguish) s a := by
  intro obs
  obtain ⟨_,_,_,h0,h1⟩ := distinguish_checked
  exact tooth_tagged_input_collision s a ⟨obs _ _ _ _ h0,obs _ _ _ _ h1⟩

#trjitt_verify_axioms tooth_no_unrestricted_lowering

/-- This obstruction survives composition with the checked elaborator. -/
theorem tooth_checked_pair (s : SinterModule) (a : Array ArenaView) :
    ∃ r, compile distinguish = some r ∧
      (∀ x y, evalPureModule 4 distinguish [.scalar x] = some (.scalar y) →
        ∃ rv g bound, (∀ k ≥ bound, evalRcModule k r [.scalar x] = .ok (rv,g)) ∧
          ValRel g rv (.scalar y) ∧ Exact g rv) ∧ ¬ ScalarObservation r s a :=
  ⟨_, distinguish_checked.1, fun _ _ ev => compile_sound distinguish_checked.1 ev,
    tooth_no_unrestricted_lowering s a⟩

#trjitt_verify_axioms tooth_checked_pair

set_option maxRecDepth 16384 in
theorem fields256_run :
    let m : AnfModule := ⟨[{ name := "fields256", params := [], body := .letVal 0 (.ctorBox 7 (List.replicate 256 (.scalar 0))) (.ret (.var 0)) }],0⟩
    evalRcModule 4 m [] =
      .ok (.ptr 0, { cells := #[.live 1 (.ctor 7 (List.replicate 256 (.scalar 0)))],
                     freshAllocs := 1 }) := by rfl

#trjitt_verify_axioms fields256_run

end Sinter.Cert.UpfrontGeneralAnfSim
