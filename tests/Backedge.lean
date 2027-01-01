-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured

/-! Expose the producer on both incoming edges of a recursive join.
The step can inspect the state after branching on a different argument. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace BackedgeTest
open Sinter.Perceus

private def pair (x y : Nat) : AnfExp :=
  .letVal 6 (.ctorBox 0 [.var x,.var y]) (.ret (.var 6))

private def choose (a b c : Nat) : AnfExp :=
  .letVal 5 (.prim .eq (.var a) (.var c))
    (.ifScalar (.var 5) (pair c b) (pair c a))

private def init : AnfFunDecl :=
  {name := "init", nextFreshId := 7, params := [(0,.owned),(1,.owned),(2,.owned)],
   body := choose 0 1 2}

private def step : AnfFunDecl :=
  {name := "step", nextFreshId := 7, params := [(0,.owned),(1,.owned)],
   body := .cases 0 [.mk 0 false [2,3] (choose 2 3 1)] none}

private def loop : AnfFunDecl :=
  let recurrent := AnfExp.letVal 5 (.prim .sub (.var 4) (.scalar 1))
    (.letVal 6 (.directCall 2 [.var 3,.var 4]) (.jmp 0 [.var 6,.var 5]))
  let start := AnfExp.letVal 7 (.directCall 1 [.var 0,.var 1,.var 2])
    (.jmp 0 [.var 7,.var 2])
  {name := "loop", nextFreshId := 8, params := [(0,.owned),(1,.owned),(2,.owned)],
   body := .jp 0 [3,4] (.ifScalar (.var 4) recurrent (.ret (.var 3))) start}

private def source : AnfModule := ⟨[loop,init,step],0⟩
private def optimized := Structured.prepare source

#guard (Inline.edges optimized.funcs[0]!.body).isEmpty
#guard match optimized.funcs[0]!.body with
  | .jp _ [_,_,_] _ _ => true
  | _ => false
#guard (List.range 15).all fun i =>
  let args := [PureVal.scalar 3, .scalar 8, .scalar i.toUInt64]
  let original := evalPureModule 512 source args
  original.isSome && evalPureModule 512 optimized args == original

theorem correct (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i source args = some v) ↔
    ∃ j, evalPureModule j optimized args = some v :=
  Structured.prepare_sound source args v

-- An unknown initial state is insufficient to justify removing a
-- check, and a mixed-shape producer cannot supply a tuple guarantee.
private def unknown : AnfFunDecl := {init with body := .ret (.var 0)}
private def mixed : AnfFunDecl :=
  {step with body := .ifScalar (.var 1) step.body (.ret (.scalar 0))}
#guard !Structured.constructed unknown.body && !Structured.constructed mixed.body
#guard (Structured.producers [loop,unknown,mixed]).isEmpty
end BackedgeTest
