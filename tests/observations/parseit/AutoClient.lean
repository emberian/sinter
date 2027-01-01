-- SPDX-License-Identifier: AGPL-3.0-only
import Workload
import AutoDynamic

/-! Dynamic inputs and a reused pool exercise the same parser rule.
    Neither client names a particular producer at the call site. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

-- The optimizer must run before any hand-specialized comparisons are in scope.
open Lean in
run_cmd do
  let env ← getEnv
  for n in [`ParseWork.direct, `ParseWork.observed, `ParseWork.combined] do
    if env.contains n then throwError "unexpected reference implementation {n}"

optimize_observations ParseWork.raw as autoRaw
optimize_observations ParseWork.rawB as autoRawB
example : ParseWork.raw = autoRaw := autoRaw_link
example : ParseWork.rawB = autoRawB := autoRawB_link
#print axioms autoRaw_link
#print axioms autoRawB_link
