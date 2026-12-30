/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBenchCore

set_option autoImplicit false

namespace Sinter.Bootstrap.Perceus

open Sinter.Frontend Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert

def rbWellFormed : Bool :=
  match rbCompiled with
  | .ok (mod, _) => checkModuleWf mod && mod.funcs.toList.all (fun f => f.arity <= 5)
  | .error _ => false

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 131072 in
theorem rbWellFormed_ok : rbWellFormed = true := by
  unfold rbWellFormed
  rw [rbStage]
  unfold rbRaw lowerKernelBinEntries
  rw [rbRoundTrip]
  decide +kernel

#trjitt_verify_axioms rbWellFormed_ok

end Sinter.Bootstrap.Perceus
