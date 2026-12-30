/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Perceus.DemandFixedPoint

set_option autoImplicit false
namespace Sinter.Perceus.DemandTest
open Sinter.Frontend

open Demand

private def ty (n : String) := KExpr.const (.mkSimple n) []

private def ctor (n : String) (ts : List KExpr) : KCtorVal :=
  { name := .mkStr2 n "mk", induct := .mkSimple n, cidx := 0, levelParams := []
    type := ts.foldr (fun t b => .forallE .anonymous t b) (ty n)
    numParams := 0, numFields := ts.length }

private def block (c : KCtorVal) (recursive := false) (rs : List KRecVal := []) : KDecl :=
  .indBlock [{name := c.induct,levelParams := [],type := .sort (.succ .zero),
              all := [c.induct], ctors := [c.name], numParams := 0, numIndices := 0,
              isRec := recursive}] [c] rs

private def point := ctor "Point" [ty "UInt64",ty "UInt64"]
private def loop := ctor "Loop" [ty "Loop"]
private def particle := ctor "Particle" [ty "Point",ty "Point"]
private def openTy := ctor "Open" [.bvar 0, ty "UInt64"]
private def recursiveOuter := ctor "Outer" [ty "Loop",ty "UInt64"]
private def projection (x : KExpr) := KExpr.proj point.induct 1 x

private def casesRule : KRecVal :=
  let rule := KExpr.lam .anonymous (.sort .zero) (.lam .anonymous (.sort .zero)
    (.lam .anonymous (ty "Point") (.lam .anonymous (ty "Point")
      (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))))
  {name := .mkStr2 "Particle" "cases", levelParams := [], type := .sort (.succ .zero)
   all := [particle.induct], numParams := 0, numIndices := 0, numMotives := 1, numMinors := 1
   rules := [{ctor := particle.name, nfields := 2, rhs := rule}]}

private def env : KEnv :=
  let vec := fun x y => KExpr.mkApps (.const point.name []) [.lit (.natVal x),.lit (.natVal y)]
  let p := KExpr.mkApps (.const particle.name []) [vec 31 37,vec 41 43]
  let fn := fun n t b => KDecl.defn (.mkSimple n) [] t b none
  let inner := KExpr.proj particle.induct 1 p
  let arm := KExpr.lam .anonymous (ty "Point") (.lam .anonymous (ty "Point") (projection (.bvar 0)))
  let branch := KExpr.mkApps (.const casesRule.name []) [.lam .anonymous (ty "Particle") (ty "UInt64"),arm,p]
  {decls := [block point,block loop true,block particle false [casesRule],
    fn "make" (ty "Particle") p, fn "escape" (ty "Point") inner,
    fn "read" (ty "UInt64") (projection inner),fn "match" (ty "UInt64") branch]}

/-- #tooth. A recursive shell and an unknown field keep their slots even
    alongside a different single-constructor type with the very same tag. -/
theorem tooth_recursive_open :
    EraseM.fieldPlan env particle = [.product 0 [.wide,.wide],.product 0 [.wide,.wide]] ∧
    EraseM.fieldPlan env recursiveOuter = [.leaf .scanned,.leaf .wide] ∧
    EraseM.fieldPlan env loop = [.leaf .scanned] ∧
    EraseM.fieldPlan env openTy = [.leaf .scanned,.leaf .wide] ∧
    Unpack.slots (EraseM.fieldPlan env openTy) 1 = [1] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def erased (name : String) : Option AnfModule := do
  let (m,_,_) ← (eraseEntriesWith env [(name,.mkSimple name)] 40 true false {} []).toOption
  return m

private def computes (name : String) (expected : PureVal) (boxes : Nat) : Bool :=
  match erased name with
  | none => false
  | some m => evalPureModule 16 m [] == some expected &&
      (Sinter.Perceus.Specialize.count m).box == boxes

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem nested_erasure :
    (computes "make" (.ctor 0 [.scalar 31,.scalar 37,.scalar 41,.scalar 43]) 1 &&
     computes "read" (.scalar 43) 1 && computes "match" (.scalar 43) 1 &&
     computes "escape" (.ctor 0 [.scalar 41,.scalar 43]) 2) = true := by decide +kernel

private def consume (more : Bool) : AnfModule :=
  let b := AnfExp.cases 0 [.mk 0 false [1] (.ret (.var 1))] none
  ⟨[{name := "consume",params := [(0,.owned)],
     body := if more then .letVal 2 (.projField 0 0) b else b}],0⟩

set_option maxRecDepth 8192 in
/-- #tooth. Only a linear case gains ownership. On that path the
    borrowed-field duplicate becomes a unique shell transfer. -/
theorem tooth_linear :
    (demandBorrows (consume false)).funcs[0]!.params = [(0,.owned)] ∧
    (demandBorrows (consume true)).funcs[0]!.params = [(0,.borrowed)] ∧
    (perceusCompileModule (inferBorrowsModule (consume false))).funcs[0]!.body =
      .cases 0 [.mk 0 false [1] (.dup 1 (.ret (.var 1)))] none ∧
    (perceusCompileModule (demandBorrows (consume false))).funcs[0]!.body =
      .cases 0 [.mk 0 false [1] (.reset 1000 0 1 [1] (.dropReuse 1000 (.ret (.var 1))))] none :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_recursive_open
#trjitt_verify_axioms nested_erasure
#trjitt_verify_axioms tooth_linear

end Sinter.Perceus.DemandTest
