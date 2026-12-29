-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExport

namespace Sinter.Frontend

/-- Executable-only input. These bodies do not enter KEnv proof lookup. -/
structure OperationalBodies where
  implementedBy : List (KName × KName) := []
  bodies : List KDecl := []
  deriving Repr

end Sinter.Frontend
