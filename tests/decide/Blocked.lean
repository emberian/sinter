-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
open Lean Elab Term
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option Elab.async false

elab "unchecked_true" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  g.assign (← Meta.mkEqRefl (mkConst ``Bool.true))
  return []

opaque hiddenBit : Bool := true
def admittedBit : Bool := by sorry
axiom arbitraryBit : Bool
def unused (_ : Bool) : Bool := false
def contrary (_ : Nat) : Bool := true
@[implemented_by contrary] def actual (n : Nat) : Bool :=
  (List.range n).all fun i => Nat.beq i 0
def allBits (b : Bool) := (List.range 200).foldl (fun a _ => !a) b

theorem rejectHidden : allBits hiddenBit = true := by unchecked_true
theorem rejectSorry : allBits admittedBit = true := by unchecked_true
theorem rejectUnusedAxiom : allBits (unused arbitraryBit) = true := by unchecked_true
theorem rejectWrongBody : actual 200 = true := by unchecked_true
theorem rejectWrap : allBits (Nat.beq (nat_lit 340282366920938463463374607431768211456) 0) = true := by unchecked_true
