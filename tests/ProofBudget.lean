-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr

namespace Sinter.Frontend.ProofBudget
private def good := KName.mkSimple "ok"
private def forbidden := KName.mkSimple "notAllowed"
private def other := KName.mkSimple "other"
private def env : KEnv := { decls := [
  .thm good [] (.sort .zero) (.sort .zero),
  .thm other [] (.sort .zero) (.const good []),
  .axiomDecl forbidden [] (.sort .zero)] }

/-- Repeated dependencies consume one unit. The next distinct dependency
    is still checked. A dependency reached through a theorem also counts. -/
theorem budget :
    checkProofConeAxiomFree 1 env [] [good,good,good] = true ∧
    checkProofConeAxiomFree 1 env [] [other] = false ∧
    checkProofConeAxiomFree 2 env [] [other] = true ∧
    checkProofConeAxiomFree 2 env [] [good,good,forbidden] = false ∧
    checkProofConeAxiomFree 1 env [] [good,good,forbidden] = false := by
  decide +kernel

#guard checkProofConeAxiomFree 2 env [] (List.replicate 9000 good ++ [forbidden]) == false
#guard checkProofConeAxiomFree 2 env [] (List.replicate 9000 good ++ [other]) == true
end Sinter.Frontend.ProofBudget
