/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! An entry can be used as soon as its compilation has been justified.
All source events and all corresponding target arguments are quantified. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Frontend Perceus

def Erasure.Realized (env : KEnv) (entry : KName) (p rc : AnfModule) :=
  PureScope p ∧ rc = perceusCompileModule p ∧
    ∀ e xs, CicSemantics env entry e → Arguments p.funcs e.args xs →
      ∃ v, Represents p.funcs e.reply v ∧ ∃ fuel, evalPureModule fuel p xs = some v

theorem erasure_iff :
    FrontendCicErasureSound ↔
    ∀ {env entry p rc}, ConePure env entry → compileKernelToAnf env entry = .ok (p,rc) →
      Erasure.Realized env entry p rc :=
  ⟨fun h => h.erase, fun h => ⟨h⟩⟩

end Sinter.Assurance
