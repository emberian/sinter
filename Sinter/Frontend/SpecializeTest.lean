/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Ir.EvalFast

/-! A KEnv dictionary whose method captures a run-time value. Exercise the
same eraser, specialization, RC insertion and lowering as the public entry. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Frontend.SpecializeTest

open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize

/-- Specializing a six-word loop at a constant argument must leave room
    for the original back edge when that argument changes. A nonrecursive
    function with the same signature can safely drop the argument. -/
theorem wide_tail_loop :
    let args := (List.range 6).map AnfAtom.var
    let loop : AnfFunDecl := {name := "loop", params := (List.range 6).map (·, .owned),
                               body := .tailCall 0 args}
    let key : Key := ⟨0, inputs 5 ++ [.lit 0], 5⟩
    Hybrid.allowed [loop] key = false ∧
      Hybrid.allowed [{loop with body := .ret (.var 0)}] key = true := by
  decide +kernel

def entry := KName.mkSimple "driver"

def env : KEnv :=
  let D := KName.mkSimple "Step"
  let mk := KName.mkStr2 "Step" "mk"
  let twice := KName.mkSimple "twice"
  let x := KName.mkSimple "x"
  let d := KName.mkSimple "d"
  let ty := KExpr.const (KName.mkSimple "Nat") []
  let fn := KExpr.forallE x ty ty
  let dict := KExpr.const D []
  let ind : KIndTypeVal :=
    { name := D, levelParams := [], type := .sort (.succ .zero), all := [D],
      ctors := [mk], numParams := 0, numIndices := 0 }
  let ctor : KCtorVal :=
    { name := mk, levelParams := [], type := .forallE x fn dict,
      induct := D, cidx := 0, numParams := 0, numFields := 1 }
  let method := KExpr.proj D 0 (.bvar 1)
  let run := KExpr.lam d dict (.lam x ty (.app method (.app method (.bvar 0))))
  let add := KExpr.lam x ty
    (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 1, .bvar 0])
  let driver := KExpr.lam x ty
    (KExpr.mkApps (.const twice []) [.app (.const mk []) add, .lit (.natVal 12)])
  { decls := [
      .indBlock [ind] [ctor] [],
      .defn twice [] (.forallE d dict fn) run none,
      .defn entry [] fn driver none ], csimpRules := [] }

private def raw : Option AnfModule := do
  let .defn nm us ty value ext ← env.findDecl? entry | none
  let .ok (i,s) := (EraseM.ensureDefCompiled 64 nm us ty value ext).run { env := env } | none
  return ⟨s.outFuncs.toList,i⟩

private def measure (m : AnfModule) := (count m, rcMeasure m 15)

set_option maxRecDepth 32768 in
example : raw.map measure = some (⟨1,2,1,1⟩, some (42,2)) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem kernel_dictionary :
    raw.map measure = some (⟨1,2,1,1⟩, some (42,2)) ∧
    (compileKernelToAnf env entry 64).toOption.map (fun p => measure p.1) =
      some (⟨0,0,0,0⟩, some (42,0)) ∧
    (compileKernelToMachSsa env entry #[] 64).toOption.map
      (fun m => (checkModuleWf m, Scalar.runWord m 15)) = some (true, some (tagScalar 42)) :=
  by
    simp only [checkModuleWf_eq_fast]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
/-- #tooth. The specialized dictionary must keep both checked additions.
    With no linked heap the first promotion is an explicit trap. -/
theorem tooth_dictionary_overflow :
    (match compileKernelToMachSsa env entry #[] 64 with
     | .ok m =>
       match evalModule 256 m [tagScalar 0x3fffffffffffffff] #[] with
       | some (.trapped 13 _ _) => true
       | _ => false
     | _ => false) = true := by
  simp only [evalModule_eq_indexed]
  decide +kernel

end Sinter.Frontend.SpecializeTest
