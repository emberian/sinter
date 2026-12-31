/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! An entry can be used as soon as its compilation has been justified.
All source events and all corresponding target arguments are quantified. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Frontend Perceus

abbrev ReplyRelation := List AnfFunDecl → BoundaryValue → PureVal → Prop

def Erasure.EventsWith (R : ReplyRelation) (env : KEnv) (entry : KName) (p rc : AnfModule) :=
  PureScope p ∧ rc = perceusCompileModule p ∧
    ∀ e xs, CicSemantics env entry e → Arguments p.funcs e.args xs →
      ∃ v, R p.funcs e.reply v ∧ ∃ fuel, evalPureModule fuel p xs = some v

abbrev Erasure.Realized := Erasure.EventsWith Represents
abbrev Erasure.ReturnsEvents := Erasure.EventsWith ReturnedValue

theorem Erasure.Realized.returns {env entry p rc} (h : Realized env entry p rc) :
    ReturnsEvents env entry p rc := by
  refine ⟨h.1,h.2.1,?_⟩
  intro e xs ev args
  obtain ⟨v,rep,run⟩ := h.2.2 e xs ev args
  exact ⟨v,.value rep,run⟩

theorem erasure_iff :
    FrontendCicErasureSound ↔
    ∀ {env entry p rc}, ConePure env entry → compileKernelToAnf env entry = .ok (p,rc) →
      Erasure.ReturnsEvents env entry p rc :=
  ⟨fun h => h.erase, fun h => ⟨h⟩⟩

end Sinter.Assurance
