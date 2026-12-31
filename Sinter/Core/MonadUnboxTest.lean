-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.MonadUnbox

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace Sinter.Core.MonadUnboxTest
open Perceus MonadUnbox

private def cell (b : AnfExp) : AnfModule :=
  ⟨[{name := "local", params := [],
      body := .letVal 1 (.runtimeCall (.ref .new) [.scalar 7]) b}],0⟩

private def refused (b : AnfExp) : Bool :=
  match (promoteLocalRefs (cell b)).funcs[0]!.body with
  | .letVal 1 (.runtimeCall (.ref .new) _) _ _ => true
  | _ => false

/-- #tooth An alias escaping via a constructor, closure, return, second
    ref argument, pointer comparison or read during vacancy is unsafe. -/
theorem tooth_alias :
    refused (.letVal 2 (.atom (.var 1)) (.letVal 3 (.ctorBox 0 [.var 2]) (.ret (.var 3)))) &&
    refused (.letVal 2 (.mkPap 0 2 [.var 1]) (.ret (.var 2))) &&
    refused (.ret (.var 1)) &&
    refused (.letVal 2 (.atom (.var 1)) (.tailCall 0 [.var 1,.var 2])) &&
    refused (.letVal 2 (.runtimeCall (.ref .ptrEq) [.var 1,.var 1]) (.ret (.var 2))) &&
    refused (.letVal 2 (.runtimeCall (.ref .take) [.var 1])
      (.letVal 3 (.runtimeCall (.ref .get) [.var 1]) (.ret (.var 3)))) = true := by
  decide +kernel

private def loop : AnfModule :=
  cell <| .jp 9 [2]
    (.ifScalar (.var 2)
      (.letVal 3 (.runtimeCall (.ref .take) [.var 1]) <|
       .letVal 4 (.prim .add (.var 3) (.scalar 3)) <|
       .letVal 5 (.runtimeCall (.ref .put) [.var 1,.var 4]) <|
       .letVal 6 (.prim .sub (.var 2) (.scalar 1)) (.jmp 9 [.var 6]))
      (.letVal 7 (.runtimeCall (.ref .get) [.var 1]) (.ret (.var 7))))
    (.jmp 9 [.scalar 3])

/-- #tooth A captured initial value would give 7 instead of 16. -/
theorem tooth_back_edge :
    (match (promoteLocalRefs loop).funcs[0]!.body with
    | .jp 9 [_,_] _ (.jmp 9 [_,.scalar 7]) => true
    | _ => false) = true ∧
    (match evalPureModule 64 (promoteLocalRefs loop) [] with
    | some (.scalar 16) => true
    | _ => false) = true := by decide +kernel

private def helper (name : String) (g : Nat) : AnfFunDecl :=
  {name,params := [(0,.owned),(1,.owned)]
   body := .ifScalar (.var 0)
    (.letVal 2 (.runtimeCall (.ref .get) [.var 1]) <|
     .letVal 3 (.prim .add (.var 2) (.scalar 1)) <|
     .letVal 4 (.runtimeCall (.ref .set) [.var 1,.var 3]) <|
     .letVal 5 (.prim .sub (.var 0) (.scalar 1)) (.tailCall g [.var 5,.var 1]))
    (.ret (.scalar 0))}

def helpers : AnfModule :=
  let m := cell <| .letVal 2 (.directCall 1 [.scalar 4,.var 1]) <|
    .letVal 3 (.runtimeCall (.ref .get) [.var 1]) (.ret (.var 3))
  {m with funcs := m.funcs ++ [helper "left" 2, helper "right" 1]}

theorem tooth_mutual_write :
    (promoteLocalRefs helpers).funcs.length = 5 ∧
    (match evalPureModule 128 (promoteLocalRefs helpers) [] with
    | some (.scalar 11) => true
    | _ => false) = true := by decide +kernel

/-- #tooth Entry and back edge forward the alias through a join formal.
    Mixed ref/non-ref incoming edges must roll the entire edit back. -/
private def viaJoin (other : Bool) : AnfExp :=
  .jp 9 [2,3] (.ifScalar (.var 3)
    (.letVal 4 (.runtimeCall (.ref .set) [.var 2,.scalar 10])
      (.jmp 9 [if other then .scalar 0 else .var 2,.scalar 0]))
    (.letVal 5 (.runtimeCall (.ref .get) [.var 2]) (.ret (.var 5))))
    (.jmp 9 [.var 1,.scalar 1])

theorem tooth_forwarded_alias :
    refused (viaJoin true) = true ∧
    (match evalPureModule 32 (promoteLocalRefs (cell (viaJoin false))) [] with
    | some (.scalar 10) => true
    | _ => false) = true := by decide +kernel

private def caught := cell <|
  .letVal 2 (.runtimeCall (.ref .set) [.var 1,.scalar 10]) <|
  .letVal 3 (.ctorBox 1 [.scalar 1]) <|
  .cases 3 [.mk 0 false [4] (.ret (.scalar 0)),
    .mk 1 false [5] (.letVal 6 (.runtimeCall (.ref .get) [.var 1]) (.ret (.var 6)))] none

private def rollback : StateT Nat (Except Nat) Nat := do
  try
    set 10
    throw 1
  catch _ => get

/-- #tooth The same catch sees a write to a cell, but starts with
    its input state in StateT over Except. -/
theorem tooth_catch :
    (match evalPureModule 32 (promoteLocalRefs caught) [] with
    | some (.scalar 10) => true | _ => false) = true ∧
    (match rollback.run 7 with | .ok (7,7) => true | _ => false) = true := by
  decide +kernel

private def tail (arity target : Nat) : AnfFunDecl :=
  {name := "edge",params := (List.range arity).map (·,.owned),body := .tailCall target []}

theorem tooth_stack_growth :
    stackFits ⟨[tail 5 1,tail 8 0],0⟩ = false ∧
    stackFits ⟨[tail 5 1,tail 8 2,tail 8 1],0⟩ = true := by decide +kernel

private def stepArm (t : UInt16) (left : Bool) : AnfExp :=
  let inner := if left then [AnfAtom.scalar 2,.scalar 3] else [.scalar 3,.scalar 5]
  let outer := if left then [AnfAtom.var 1,.scalar 5] else [.scalar 2,.var 1]
  .letVal 1 (.ctorBox 0 inner) <|
  .letVal 2 (.ctorBox 0 outer) <|
  .letVal 3 (.ctorBox t [.var 2]) (.ret (.var 3))

private def stepModule (done yieldStep : AnfExp) : AnfModule :=
  let consumer : AnfFunDecl := {
    name := "consume", params := [(0,.owned)]
    body := .letVal 1 (.directCall 1 [.var 0]) <|
      .cases 1 [.mk 0 false [2] (.ret (.var 2)), .mk 1 false [3] (.ret (.var 3))] none }
  let worker : AnfFunDecl := {
    name := "step", params := [(0,.owned)]
    body := .ifScalar (.var 0) done yieldStep }
  ⟨[consumer,worker],0⟩

private def physicalStep (m : AnfModule) : Option AnfFunDecl := do
  let out ← lowerResults? (CprUnbox.run m 32)
  out.funcs[2]?

/-- Both exits have three payload words, with different product trees.
    Check the worker operands in order, including the left child of done. -/
theorem step_both_exits :
    (match physicalStep (stepModule (stepArm 0 true) (stepArm 1 false)) with
    | some d =>
      match d.body with
      | .ifScalar _
          (.letVal _ (.returnFields 0 [.scalar 2,.scalar 3,.scalar 5]) _ _)
          (.letVal _ (.returnFields 1 [.scalar 2,.scalar 3,.scalar 5]) _ _) =>
        d.signature.returns.any fun s => s.tagged && s.words == 3
      | _ => false
    | none => false) = true := by decide +kernel

/-- #tooth The two producers of the same arm disagree about the left
    child. Only the shared outer pair may be opened. -/
theorem step_mixed_children :
    (physicalStep (stepModule (stepArm 1 true) (stepArm 1 false))).any
      (fun d => d.signature.returns.any fun s => s.arms.all fun a => a.size == 2) = true := by
  decide +kernel

end Sinter.Core.MonadUnboxTest
