-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr

/-! A callback and an argument from the process entry meet at an
indirect call. The admissible input set matters even when the body
of that callback happens to be known. -/
set_option autoImplicit false
namespace Sinter.Frontend.ProcessTest
open Sinter.Perceus Sinter.Perceus.Specialize

private def client : AnfModule :=
  let main : AnfFunDecl := {
    name := "consume", params := [(0,.owned)], nextFreshId := 3
    body := .letVal 1 (.mkPap 2 2 [.scalar 7])
      (.letVal 2 (.ctorBox 7 [.var 1])
        (.tailCall 1 [.var 2,.var 0])) }
  ⟨[main,dictBench.funcs[1]!,dictBench.funcs[2]!],0⟩

private def closed := (processCallbacks client [("consume",0)] true).out

#guard (PrivateSlots.infer id client.funcs 0 32 (Array.replicate 3 [])).isNone
#guard PrivateSlots.dataSafe client.funcs
#guard closed.funcs.length > client.funcs.length
#guard (List.range 10).all fun n =>
  let args := [PureVal.scalar n.toUInt64]
  let expected := some (PureVal.scalar (n + 14).toUInt64)
  evalPureModule 64 closed args == expected && evalPureModule 64 client args == expected

-- A public caller, unlike argv, can supply an arbitrary procedure
-- number, including one about to be allocated by the compiler.
example (n a : Nat) (xs : List PureVal) : ¬ Structured.processArgs [.pap n a xs] := by
  intro h
  have bad := h [] (.pap n a xs) (by simp)
  cases bad with
  | pap _ lookup => simp at lookup

-- No reliance on names, export order or the absence of known callers.
example : (processCallbacks client [("consume",0)] false).out = client := rfl
example : (processCallbacks client [("consume",0),("method",2)] true).out = client := rfl
example : (processCallbacks client [("wrongRoot",1)] true).out = client := rfl

-- A malformed capture is unsafe even on process arguments.
private def malformed : AnfModule :=
  let bad := {client.funcs[2]! with body := AnfExp.letVal 3 (.mkPap 3 1 []) (.ret (.var 3))}
  {client with funcs := client.funcs.set 2 bad}
#guard !(PrivateSlots.dataSafe malformed.funcs)
#guard (processCallbacks malformed [("entry",0)] true).out.funcs.length == 3

end Sinter.Frontend.ProcessTest
