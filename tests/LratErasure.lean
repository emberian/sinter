/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.SinterDecide
import Sinter.Frontend.ConePruneTest

/- Executable erasure and logical verification see the same unmodified
   expressions. A polymorphic worker retains its argument slot even when
   the actual type is a proposition. -/
namespace Sinter.Frontend.LratErasure
open Sinter.Cert

private def marker := KName.mkSimple "lcProof"
private def worker := KName.mkSimple "ignoreArg"
private def goal := KName.mkSimple "goal"
private def yes := KExpr.const (.mkSimple "True") []
private def lit := KExpr.const (.mkStr2 "Bool" "true") []
private def witness := KExpr.app (.const marker []) yes
private def prop := KExpr.sort .zero
private def bool := ConePure.boolTy
private def fixture (e : KExpr) : KEnv :=
  { decls := [
      .axiomDecl marker [] (.forallE .anonymous prop (.bvar 0)),
      .defn worker [.mkSimple "u"]
        (.forallE .anonymous (.sort (.param (.mkSimple "u"))) (.forallE .anonymous (.bvar 0) bool))
        (.lam .anonymous (.sort (.param (.mkSimple "u"))) (.lam .anonymous (.bvar 0) lit)) none,
      .defn goal [] bool e none] }

private def generic (t e : KExpr) :=
  KExpr.mkApps (.const worker [.zero]) [t,e]

private def lower (e : KExpr) (op : Bool) :=
  eraseEntriesWith (fixture e) [("goal",goal)] 128 true op {} []

private def refused (e : KExpr) (op : Bool) : Bool :=
  match lower e op with
  | .error (.customAxiom n) => n == marker
  | _ => false

#guard (lower (generic yes witness) true).isOk
#guard refused (generic yes witness) false
#guard refused (generic bool witness) true
#guard refused witness true
#guard (lower (.letE .anonymous yes witness lit) true).isOk
#guard refused (.letE .anonymous bool witness (.bvar 0)) true

example : checkConePure (fixture (generic yes witness)) goal =
    .error (.customAxiom marker) := rfl

example : checkConePure (fixture (.letE .anonymous yes witness lit)) goal =
    .error (.customAxiom marker) := rfl

-- Compare all workers, including the retained argument slot.
#guard ConePrune.compareModules
  ((lower (generic yes witness) true).toOption.map (·.1))
  ((lower (generic yes (.sort .zero)) true).toOption.map (·.1))

private def forged : KEnv :=
  let e := fixture (.letE .anonymous yes (.const (.mkSimple "lemma") []) lit)
  { e with decls := .thm (.mkSimple "lemma") [] yes witness :: e.decls }

example : checkConePure forged goal = .error (.customAxiom marker) := rfl
example : checkProofConeAxiomFree 16 forged [] [.mkSimple "lemma"] = false := rfl

end Sinter.Frontend.LratErasure
