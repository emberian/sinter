-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenDecision

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Jit.OpenConversionTest
open Frontend OpenDecision

private def box := KName.mkSimple "Box"
private def ctor := KName.mkStr2 "Box" "mk"
private def ty := KExpr.sort (.succ .zero)
private def value := KExpr.sort .zero
private def env : KEnv := {decls := [
  .indBlock [⟨box, [], .sort (.succ (.succ .zero)), [box], [ctor], 0, 0, false, 0⟩]
    [KCtorVal.mk ctor [] (.forallE .anonymous ty (.const box [])) box 0 0 1] []]}

private def rigid := KExpr.fvar (.mkSimple "f")
private def other := KExpr.fvar (.mkSimple "other")
private def delayed := KExpr.app (.lam .anonymous ty (.bvar 0)) value
private def args (x y : KExpr) := KExpr.app (.app rigid x) y
private def field (x : KExpr) := KExpr.proj box 0 x
private def lhs := field (args delayed delayed)
private def rhs := field (args value value)

-- This is the pair worker's positive proof path. Neither projection reduces
-- to a field. The suspended arguments convert under the same rigid head.
#guard (extend {} env.decls lhs rhs).toOption.isSome
#guard (extend {} [] lhs rhs).toOption.isNone
#guard openNbeEq env 8 lhs rhs == false
theorem projected : CicDefEq env lhs rhs :=
  compareValues_sound env 8 lhs rhs (by decide +kernel)

-- The first argument is a valid proof, but reusing it for a different
-- second argument would incorrectly discharge these obligations.
example : compareValues env 8 lhs (field (args value other)) = none := by decide +kernel
example : compareValues env 8 (field (args delayed other)) rhs = none := by decide +kernel
example : compareValues env 8 lhs (.proj box 1 (args value value)) = none := by decide +kernel
example : compareValues env 8 lhs (.proj (.mkSimple "Other") 0 (args value value)) = none :=
  by decide +kernel
example : compareValues env 0 lhs rhs = none := by decide +kernel
example : compareValues env 8 lhs (field (.app (.app other value) value)) = none :=
  by decide +kernel

#print axioms projected
end Sinter.Jit.OpenConversionTest
