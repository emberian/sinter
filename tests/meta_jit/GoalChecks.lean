/- SPDX-License-Identifier: AGPL-3.0-only -/
import ProofBuilder

theorem duplicate (P : Prop) (h : P) : (P ∧ P) ∧ (P ∧ P) ∧ (P ∧ P) ∧ (P ∧ P) := by
  repeat' constructor
  exact_each h
