/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

namespace Sinter.Assurance
open Sinter.Frontend

/-- Operational erasure never licenses an axiom in the exported kernel
    cone, even if the only use of the witness is in a proof position. -/
example (env : KEnv) (entry : KName) (params : List KName) (ty : KExpr)
    (present : KDecl.axiomDecl (.mkSimple "lcProof") params ty ∈ env.decls) :
    ¬ ConePure env entry :=
  fun h => h.declarations _ present

end Sinter.Assurance
