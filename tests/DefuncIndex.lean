-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Defunc

/-! Regression checks for the closure-class index and its consumers. -/
set_option autoImplicit false
namespace DefuncIndexTest
open Sinter.Perceus

private def inc (n : UInt64) : AnfFunDecl :=
  {name := "inc", params := [(0,.owned)], nextFreshId := 2
   body := .letVal 1 (.prim .add (.var 0) (.scalar n)) (.ret (.var 1))}

-- Different targets can share a join. Give the same target two
-- allocation sites to test first occurrence in the label scan.
private def branch (dst target : Nat) : AnfExp :=
  .letVal dst (.mkPap target 1 []) (.jmp 10 [.var dst])

private def dispatch (source : AnfExp) (workers : List AnfFunDecl) : AnfModule :=
  let entry : AnfFunDecl := {
    name := "dispatch", params := [(0,.owned),(1,.owned)], nextFreshId := 64
    body := .jp 10 [2] (.letVal 3 (.applyN (.var 2) [.scalar 41]) (.ret (.var 3))) source}
  ⟨entry::workers,0⟩

private def repeated := dispatch
  (.ifScalar (.var 0) (branch 4 1) (.ifScalar (.var 1) (branch 5 2) (branch 6 1)))
  [inc 1,inc 2]

#guard match Defunc.prepare? repeated [0] 128 with
  | some m =>
    match m.funcs[0]!.body with
    | .jp _ _ (.letVal _ (.dispatch ks ..) ..) _ => ks == [(2,0),(1,0)]
    | _ => false
  | none => false

#guard [0,1].all fun a => [0,1].all fun b =>
  let args := [PureVal.scalar a,.scalar b]
  let old := evalPureModule 64 repeated args
  old == some (.scalar (if a == 0 && b != 0 then 43 else 42)) &&
    evalPureModule 64 (Defunc.lower (Defunc.run repeated [0])) args == old

-- Requests waiting on a returned closure wake only when the preceding
-- application has linked the producer's result to its caller.
private def returns (g : Nat) : AnfFunDecl :=
  {name := "returns", params := [(0,.owned)], nextFreshId := 2
   body := .letVal 1 (.mkPap g 1 []) (.ret (.var 1))}

private def chain : AnfModule :=
  let entry : AnfFunDecl := {
    name := "chain", params := [], nextFreshId := 4
    body := .letVal 0 (.mkPap 1 1 []) <|
      .letVal 1 (.applyN (.var 0) [.scalar 0]) <|
      .letVal 2 (.applyN (.var 1) [.scalar 0]) <|
      .letVal 3 (.applyN (.var 2) [.scalar 41]) (.ret (.var 3))}
  ⟨[entry,returns 2,returns 3,inc 1],0⟩

#guard !(LowerM.modHasApplyN (Defunc.run chain [0]))
#guard evalPureModule 64 (Defunc.lower (Defunc.run chain [0])) [] == some (.scalar 42)
#guard LowerM.modHasApplyN (Defunc.run chain [0,1])
#guard (Defunc.prepare? chain [0] 1).isNone

-- Never silently truncate the class to fit the dispatch cap.
private def fan (n : Nat) : AnfModule :=
  let more := (List.range n).foldr (fun k e => AnfExp.ifScalar (.var 0) (branch (k+5) (k+2)) e)
    (branch 4 1)
  dispatch more (List.replicate (n+1) (inc 1))
#guard !(LowerM.modHasApplyN (Defunc.run (fan 7) [0]))
#guard LowerM.modHasApplyN (Defunc.run (fan 8) [0])

theorem replay {out : AnfModule} (h : Defunc.prepare? repeated [0] 128 = some out)
    (args : List PureVal) (v : PureVal) (ok : evalPureModule 64 repeated args = some v) :
    evalPureModule 64 out args = some v :=
  Defunc.prepare?_sound h 64 args v ok

end DefuncIndexTest
