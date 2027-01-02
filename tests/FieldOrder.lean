-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr

namespace FieldOrderTest
open Sinter.Frontend Sinter.Frontend.EraseM

private def recTy := KName.mkSimple "Pair"
private def update (x : Nat) : KExpr :=
  .app (.const (.mkSimple "edit") []) (.proj recTy 0 (.bvar x))
private def env : CompileEnv := CompileEnv.indexed {decls := []}

#guard FieldOrder.at? env recTy 0 [update 0,.proj recTy 1 (.bvar 0)] == some 0
#guard FieldOrder.at? env recTy 0 [.bvar 4,update 0,.proj recTy 1 (.bvar 0)] == some 1
#guard (FieldOrder.at? env recTy 0 [update 0,.proj recTy 1 (.bvar 2)]).isNone
#guard (FieldOrder.at? env recTy 0 [update 0,.proj recTy 0 (.bvar 0)]).isNone
#guard (FieldOrder.at? env recTy 0 [update 0,.proj recTy 1 (update 0)]).isNone
#guard (FieldOrder.at? env recTy 0 [update 0,.proj (.mkSimple "Other") 1 (.bvar 0)]).isNone

private def last := KName.mkStr2 "Pair" "last"
private def accessor (external : Option String) : CompileEnv :=
  CompileEnv.indexed {decls := [.defn last [] (.sort .zero)
    (.lam .anonymous (.sort .zero) (.proj recTy 1 (.bvar 0))) external]}
private def exampleFields : List KExpr := [update 0,.app (.const last []) (.bvar 0)]
#guard FieldOrder.at? (accessor none) recTy 0 exampleFields == some 0
#guard (FieldOrder.at? (accessor (some "external")) recTy 0 exampleFields).isNone
#guard (FieldOrder.at? env recTy 0 exampleFields).isNone
private def withParam : CompileEnv := CompileEnv.indexed {
  decls := [.defn last [] (.sort .zero)
    (.lam .anonymous (.sort .zero)
      (.lam .anonymous (.sort .zero) (.proj recTy 1 (.bvar 0)))) none]}
private def paramFields (p : KExpr) := [update 0, KExpr.mkApps (.const last []) [p,.bvar 0]]
#guard FieldOrder.at? withParam recTy 1 (paramFields (.bvar 1)) == some 0
#guard (FieldOrder.at? withParam recTy 1 (paramFields (update 2))).isNone
#guard FieldOrder.exchange 1 [1,2,3,4] == [1,3,2,4]
#print axioms Sinter.Frontend.EraseM.FieldOrder.restore
end FieldOrderTest
