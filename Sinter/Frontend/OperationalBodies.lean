-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.KernelAst

namespace Sinter.Frontend

/-- Wire data from the scoped extension. The head is a routing hint only. -/
structure RuleTag where
  name : KName
  head : KName
  phase : UInt8
  unfoldDef : Bool
  deriving Repr, BEq

/-- Executable-only input. These bodies do not enter KEnv proof lookup. -/
structure OperationalBodies where
  implementedBy : List (KName × KName) := []
  bodies : List KDecl := []
  directives : List RuleTag := []
  /-- Provenance of erased TheoremVal signatures. Never a rewrite witness. -/
  erasedTheorems : List KName := []
  /-- Explicit runtime policy. Never inferred from partiality or missing bodies. -/
  fastPanic : Bool := false
  /-- Process-local selectors assigned to explicitly admitted C imports. -/
  foreignSlots : List (KName × Nat) := []
  deriving Repr

end Sinter.Frontend
