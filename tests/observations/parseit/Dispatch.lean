-- SPDX-License-Identifier: AGPL-3.0-only
import Fusion
import Sinter.Elab.ObservationFactor

/-! Derive a finite observation of the upstream driver from general
    parser laws. The source and both decision coordinates are discovered
    in Driver. No concrete token answers are supplied to the command. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

factor_observation zooStep as altStep using [ParseLaws.parse_after, ParseLaws.token_view]
#check altStep_transport
#print altStep

def altLoop : Nat → Nat → Nat
  | 0, s => s
  | i+1, s => altLoop i ((s + altStep (s + i) + 13) % 1000003)

def altBench (n : Nat) := altLoop n 17

theorem throughLoop (n s : Nat) : zooLoop n s = altLoop n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [zooLoop,altLoop,altStep_link,ih]

theorem linked : zooBench = altBench := funext fun n => throughLoop n 17
#print axioms linked
open Lean in
run_cmd do
  for n in [``altStep_transport,``altBench] do
    unless (← collectAxioms n).isEmpty do throwError "unexpected dependencies for {n}"
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``zooStep).isSome then
    throwError "unexpected csimp"
