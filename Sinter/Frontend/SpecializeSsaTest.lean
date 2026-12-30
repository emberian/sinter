/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Specialize
import Sinter.Ir.EvalFast

/-! Kernel replay of the specialized dictionary and recursive fold.
Keep the indexed interpreter out of the compiler's import graph. Each
lemma releases its reduction cache before the next check starts. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Frontend.Specialize
open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize
set_option maxRecDepth 65536

private theorem dictWf : checkModuleWf (compileSsa dictBench) = true := by
  simp only [checkModuleWf, ← WfFast.check_eq]
  decide +kernel

private theorem dictRun : Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) := by
  simp only [Scalar.runWord, evalModule_eq_indexed]
  decide +kernel

private theorem foldWf : checkModuleWf (compileSsa foldBench) = true := by
  simp only [checkModuleWf, ← WfFast.check_eq]
  decide +kernel

private theorem foldRun : Scalar.runWord (compileSsa foldBench) 10 = some (tagScalar 42) := by
  simp only [Scalar.runWord, evalModule_eq_indexed]
  decide +kernel

theorem specialized_ssa :
    checkModuleWf (compileSsa dictBench) = true ∧
    Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) ∧
    checkModuleWf (compileSsa foldBench) = true ∧
    Scalar.runWord (compileSsa foldBench) 10 = some (tagScalar 42) :=
  ⟨dictWf, dictRun, foldWf, foldRun⟩

end Sinter.Frontend.Specialize
