-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ScheduleCore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Sinter.Frontend.NumericLoanTest
open Sinter.Perceus Sinter.Perceus.RcSound

private def read (body : AnfExp) : AnfFunDecl :=
  {name := "read", params := [(0,.owned),(1,.owned)], nextFreshId := 7
   body := .letVal 2 (.projField 0 0) body}
private def num : AnfRhs := .runtimeCall (.numeric .add) [.var 2,.var 1]
private def finish := AnfExp.letVal 3 num (.ret (.var 3))
private def src : AnfModule := ⟨[read finish],0⟩
private def inferred := inferBorrowsModule src

-- The parent is borrowed. The independent numeric input still transfers
-- ownership, and the actual field gets its own retain for the slow path.
example : inferred.funcs[0]!.params = [(0,.borrowed),(1,.owned)] := rfl
example : (perceusCompileModule inferred).funcs[0]!.body =
    .letVal 2 (.projField 0 0) (.dup 2 finish) := rfl
example : accepted inferred = true := rfl

-- All binary runtime operations, including comparisons and signed
-- arithmetic. The actual generated declarations go through the RC
-- checker. Pure evaluation starts before mode inference.
private def binary (op : NumOp) : AnfModule :=
  ⟨[read (.letVal 3 (.runtimeCall (.numeric op) [.var 2,.var 1]) (.ret (.var 3)))],0⟩

private theorem checked (op : NumOp) (arity : op.arity = 2) :
    let m := inferBorrowsModule (binary op)
    m.funcs[0]!.params = [(0,.borrowed),(1,.owned)] ∧ accepted m = true := by
  cases op <;> simp [NumOp.arity] at arity <;> exact ⟨rfl,rfl⟩

theorem soundNumeric (op : NumOp) (arity : op.arity = 2)
    {args : List PureVal} {fuel : Nat} {v : PureVal}
    (h : evalPureModule fuel (binary op) args = some v) :
    let m := inferBorrowsModule (binary op)
    ∃ rv g bound, (∀ k ≥ bound, evalRcModule k (perceusCompileModule m) args = .ok (rv,g)) ∧
      ValRel g rv v ∧ Exact g rv := by
  apply sound (checked op arity).2
  rw [Sinter.Elab.inferBorrows_preserves]
  exact h

-- Reusing the same projected operand needs one credit per consuming
-- occurrence. Exercise every supported arity, including fused operations.
private def repeated (op : NumOp) : AnfModule :=
  let f : AnfFunDecl := {
    name := "repeated", params := [(0,.owned)], nextFreshId := 3
    body := .letVal 1 (.projField 0 0)
      (.letVal 2 (.runtimeCall (.numeric op) (List.replicate op.arity (.var 1))) (.ret (.var 2))) }
  ⟨[f],0⟩

theorem repeatedOperands (op : NumOp) (boxed : op ≠ .fromWord) :
    let m := inferBorrowsModule (repeated op)
    m.funcs[0]!.params = [(0,.borrowed)] ∧ accepted m = true := by
  cases op <;> first | exact ⟨rfl,rfl⟩ | contradiction

-- Removing the retain would be a different, unsound optimization.
example : checkPerceusModule inferred inferred = false := rfl
example : (inferBorrowsModule src true).funcs[0]!.params = [(0,.owned),(1,.owned)] := rfl
example : (inferBorrowsModule src false true).funcs[0]!.params = [(0,.owned),(1,.owned)] := rfl

private def owner (body : AnfExp) :=
  (inferBorrowsModule ⟨[read body],0⟩).funcs[0]!.params[0]!.2

-- An escaping projection, a nested update, and a consuming continuation
-- each require a transferable parent, even on only one branch.
example : owner (.letVal 3 num (.ret (.var 2))) = .owned := rfl
example : owner (.letVal 3 (.arraySetCow 2 (.scalar 0) (.var 1)) (.ret (.var 3))) = .owned := rfl
example : owner (.ifScalar (.var 1) finish
    (.letVal 3 (.applyN (.var 1) [.var 2]) (.ret (.var 3)))) = .owned := rfl
example : owner (.letVal 4 (.atom (.scalar 0)) finish) = .owned := rfl
example : owner (.letVal 3 (.runtimeCall (.numeric .fromWord) [.var 2]) (.ret (.var 3))) = .owned := rfl
example : owner (.letVal 3 (.runtimeCall (.numeric .add) [.var 2]) (.ret (.var 3))) = .owned := rfl

-- A qualifying numeric use does not override an independent transfer
-- of the same parent. A capture inside a lexical join also counts.
example : owner (.letVal 3 num
    (.letVal 4 (.projField 0 1)
      (.letVal 5 (.arraySetCow 4 (.scalar 0) (.var 3)) (.ret (.var 5))))) = .owned := rfl
example : owner (.letVal 3 num
    (.jp 4 [] (.ret (.var 2)) (.jmp 4 []))) = .owned := rfl

-- A read-only accessor must retain the selected array element on return.
private def accessor : AnfModule := inferBorrowsModule ⟨[read (
  .letVal 3 (.runtimeCall (.numeric .lt) [.var 1,.var 2])
    (.ifScalar (.var 3)
      (.letVal 4 (.projField 0 1) (.letVal 5 (.arrayGet 4 (.var 1) none) (.ret (.var 5))))
      (.ret (.scalar 0))))],0⟩

example : accessor.funcs[0]!.params = [(0,.borrowed),(1,.owned)] := rfl

-- The result of a successful read survives the caller releasing both
-- its parent and its array. No element reference may leak on failure.
private def values (i : UInt64) : List PureVal :=
  [.ctor 0 [.scalar 1,.array [.ctor 7 []]],.scalar i]

example : evalRcModule 48 (perceusCompileModule accessor) (values 0) =
    .ok (.ptr 0, {cells := #[.live 1 (.ctor 7 []),.free,.free], freshAllocs := 3, freeCount := 2}) := rfl
example : evalRcModule 48 (perceusCompileModule accessor) (values 1) =
    .ok (.scalar 0, {cells := #[.free,.free,.free], freshAllocs := 3, freeCount := 3}) := rfl

end Sinter.Frontend.NumericLoanTest
