/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBenchCore

set_option autoImplicit false
set_option Elab.async false

namespace Sinter.Bootstrap.Perceus

open Sinter.Frontend Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert

private def rbWellFormedOn (out : Lowered) : Bool :=
  match out with
  | .ok (mod, _) => checkModuleWf mod && mod.funcs.toList.all (fun f => f.arity <= 5)
  | .error _ => false

def rbWellFormed : Bool := rbWellFormedOn rbCompiled

set_option maxHeartbeats 6400000
set_option maxRecDepth 131072

-- Check disjoint groups independently. Every call still sees the full
-- signature table. The final group covers any remaining procedures.
theorem rbWellFormed_ok : rbWellFormed = true := by
  refine (congrArg rbWellFormedOn rbCompiled_eq).trans ?_
  change (checkModuleWf rbConcreteMod && rbConcreteMod.funcs.toList.all (fun f => f.arity <= 5)) = true
  rw [checkModuleWf_eq_fast, checkModuleWfFast, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by decide +kernel, ?_⟩, by decide +kernel⟩
  refine allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ ?_))))))))) <;> decide +kernel

end Sinter.Bootstrap.Perceus
