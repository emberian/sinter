-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNbe

/-! An open Boolean reduction can ask about both constructors with the
same left evaluation. A refusal does not justify the opposite answer.
The caller retains control of the declaration table, local identities
and abstraction of any outstanding metavariables. -/
set_option autoImplicit false
namespace Sinter.Jit.OpenBoolean
open Frontend Term

variable {env : KEnv} {lhs : KExpr}

private def classify (e : KExpr) : Option Bool :=
  if e = bool true then some true else if e = bool false then some false else none

private theorem classify_iff (e : KExpr) (b : Bool) :
    classify e = some b ↔ e = bool b := by
  have ne : bool true ≠ bool false := by decide +kernel
  unfold classify
  split
  · subst e
    cases b <;> simp [ne]
  · split
    · subst e
      cases b <;> simp [Ne.symm ne]
    · cases b <;> simp_all

/-- Inspect an already-evaluated left operand. A caller can retain the
    same result for a continuation when the observation is inconclusive. -/
def observe (r : OpenNbe.Result env lhs) : Option Bool :=
  classify (reifyNbe r.val)

theorem observe_sound (r : OpenNbe.Result env lhs) {b : Bool}
    (h : observe r = some b) : CicDefEq env lhs (bool b) := by
  rw [← (classify_iff _ _).mp h]
  exact r.sound

/-- A successful result is the returned constructor itself. In particular
    some false is positive evidence for Bool.false. -/
def probe (env : KEnv) (fuel : Nat) (lhs : KExpr) : Option Bool :=
  observe (OpenNbe.eval env fuel lhs)

theorem probe_sound (fuel : Nat) {b : Bool}
    (h : probe env fuel lhs = some b) : CicDefEq env lhs (bool b) :=
  observe_sound _ h

private theorem reify_bool (env : KEnv) (fuel : Nat) (b : Bool) :
    reifyNbe (openNbe env fuel (bool b)) = bool b := by
  cases fuel <;> cases b <;> rfl

/-- Both constructor queries factor through the same readback. This
    includes literal equality at zero fuel. Failure says nothing about
    conversion at another budget or after instantiation. -/
theorem probe_iff (env : KEnv) (fuel : Nat) (lhs : KExpr) (b : Bool) :
    probe env fuel lhs = some b ↔ openNbeEq env fuel lhs (bool b) = true := by
  rw [openNbeEq, reify_bool, decide_eq_true_eq]
  exact classify_iff _ _

end Sinter.Jit.OpenBoolean
