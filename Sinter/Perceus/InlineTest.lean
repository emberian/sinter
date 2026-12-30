-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Specialize
namespace Sinter.Perceus.InlineTest
open Sinter.Perceus

private def inc : AnfFunDecl :=
  {name := "inc", params := [(0,.owned)], nextFreshId := 2
   layout := {wide := [0,1], wideResult := true}
   body := .letVal 1 (.prim .add (.var 0) (.scalar 1)) (.ret (.var 1))}

private def wrap : AnfFunDecl :=
  {inc with name := "wrap", body := .letVal 1 (.directCall 2 [.var 0]) (.ret (.var 1))}

private def caller : AnfFunDecl :=
  {name := "use", params := [(0,.owned),(1,.owned)], nextFreshId := 1
   layout := {wide := [0,2], scalarParams := [1], scalarResult := true}
   body := .jp 7 [] (.letVal 2 (.directCall 1 [.var 0])
     (.letVal 3 (.prim .eq (.var 2) (.var 0)) (.ret (.var 3)))) (.jmp 7 [])}

private def chain : AnfModule := ⟨[caller,wrap,inc],0⟩

set_option maxRecDepth 8192 in
theorem bottom_up :
    let out := inlineSmallFuncs chain
    (Specialize.count out).calls = 0 ∧
    out.funcs[0]!.layout.scalarParams = [1] ∧ out.funcs[0]!.layout.scalarResult = true ∧
    out.funcs[0]!.layout.wide = [4,5,6,7,0,2] ∧
    evalPureModule 32 {out with entryFunc := 1} [.scalar 0x8000000000000000] =
      some (.scalar 0x8000000000000001) ∧
    evalPureModule 32 out [.scalar 41,.scalar 1] = some (.scalar 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms bottom_up

/-- #tooth. A local mutual cycle, an open variable and an arity mismatch. -/
theorem tooth_no_capture :
    let bad := {inc with body := AnfExp.ret (.var 1)}
    let short := {inc with params := []}
    Inline.components #[[1],[0]] = [[0,1]] ∧
    (Specialize.count (inlineSmallFuncs ⟨[caller,bad],0⟩)).calls = 1 ∧
    (Specialize.count (inlineSmallFuncs ⟨[caller,short],0⟩)).calls = 1 ∧
    evalPureModule 32 (inlineSmallFuncs ⟨[caller,bad],0⟩) [.scalar 42,.scalar 1] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_no_capture
end Sinter.Perceus.InlineTest
