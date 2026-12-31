-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
open Lean Elab Term
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
elab "deepFalse" : term => do
  let mut e := Lean.mkConst ``Bool.true
  for _ in [:161] do e := mkApp (Lean.mkConst ``Bool.not) e
  return e
-- Bypass tactic-side reduction. Only the kernel checks this candidate.
elab "unchecked_refl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  g.assign (← Meta.mkEqRefl (Lean.mkConst ``Bool.true))
  return []
theorem mustFail : deepFalse = true := by unchecked_refl

-- Make refusal exercise the exhausted probe even when the offending
-- dependency is hidden under a large tree of supported operations.
elab "wrapped%" b:term : term => do
  let mut e ← elabTerm b (some (mkConst ``Bool))
  for _ in [:160] do e := mkApp (mkConst ``Bool.not) e
  return e

def falseImpl : Bool := true
@[implemented_by falseImpl] def logicalBit : Bool := false
noncomputable def chosenBit : Bool := Classical.choice (show Nonempty Bool from ⟨true⟩)
axiom assumedBit : Bool

theorem rejectDecideFalse : decide False = true := by unchecked_refl
theorem rejectImpl : (wrapped% logicalBit) = true := by unchecked_refl
theorem rejectChoice : (wrapped% chosenBit) = true := by unchecked_refl
theorem rejectAxiom : (wrapped% assumedBit) = true := by unchecked_refl

-- Runtime concatenation has no definitional reduction for this opaque
-- Init declaration. A correct native string must not authorize rfl.
theorem rejectOpaqueAppend :
    (wrapped% (decide (String.Internal.append "λ" "é" = "λé"))) = true := by unchecked_refl
