-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
open Lean Elab
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace ProofBlocked

elab "wrong_bit" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  g.assign (← Meta.mkEqRefl (mkConst ``Bool.true))
  return []

def spin (b : Bool) := (List.range 200).foldl (fun a _ => !a) b
def ignoreProof (_ : True) := false
axiom myFalse : False
theorem badProof : True := myFalse.elim
theorem admittedProof : True := by sorry
noncomputable def digit : Nat := Classical.choice (show Nonempty Nat from ⟨1⟩)

-- #tooth. Each invalid declaration must fail in the kernel. The first
-- two proofs disappear from code, but never from the source audit.
theorem rejectFalse : spin (ignoreProof badProof) = true := by wrong_bit
theorem rejectProofSorry : spin (ignoreProof admittedProof) = true := by wrong_bit
theorem rejectNatChoice : spin (digit == 1) = true := by wrong_bit
theorem rejectPanic : spin (panic! "bad branch") = true := by wrong_bit
theorem rejectWordSize : spin (System.Platform.numBits == 64) = true := by wrong_bit
end ProofBlocked
