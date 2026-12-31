-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Elab.Tactic.Basic
import Sinter.Ir.WfFast
import Sinter.Runtime.Allocator
open Lean Elab Sinter.Ir Sinter.Runtime
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
namespace GraphNegative

elab "claim_true" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  g.assign (← Meta.mkEqRefl (mkConst ``Bool.true))
  return []
elab "claim_false" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  g.assign (← Meta.mkEqRefl (mkConst ``Bool.false))
  return []

-- #tooth. Reverse the expected bit on the same data and predicate.
-- The worker never receives the requested answer.
def checkAt (i : Nat) :=
  let xs := runtimeFuncs.toList
  ((xs.drop i).take 1).all (WfFast.check xs)
theorem rejectHead : checkAt 0 = false := by claim_false
theorem rejectNegated : (!(checkAt 1)) = true := by claim_true

-- #tooth. Even after the audit has visited choice inside proof terms,
-- a computational use still has to pass independent quotation.
noncomputable def arbitrary : Bool := Classical.choice (show Nonempty Bool from ⟨true⟩)
def spin (b : Bool) := (List.range 200).foldl (fun a _ => !a) b
theorem rejectCached : spin arbitrary = true := by claim_true

-- #tooth. A dead panic message is still a source dependency.
axiom invalidMessage : String
noncomputable def latent (b : Bool) := if b then (panicCore invalidMessage : Bool) else false
theorem rejectMessage : spin (latent false) = true := by claim_true
end GraphNegative
