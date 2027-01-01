-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured

/-! Contifying a single-use worker creates a new consumer of its return.
Inspect the caller, since the unpruned worker must remain callable too. -/
set_option autoImplicit false
namespace ContifyTest
open Sinter.Perceus

private def nested : AnfFunDecl :=
  { name := "_lam_7", params := [(0,.owned),(1,.owned)], nextFreshId := 6
    body := .jp 2 [3]
      (.letVal 4 (.ctorBox 0 [.var 0,.var 3])
       (.letVal 5 (.ctorBox 1 [.var 4]) (.ret (.var 5))))
      (.ifScalar (.var 1) (.jmp 2 [.var 0]) (.jmp 2 [.scalar 37])) }

private def receiver (body : AnfExp) : AnfFunDecl :=
  { name := "client", params := [(0,.owned),(1,.owned)], nextFreshId := 7
    body := .letVal 2 (.directCall 1 [.var 0,.var 1]) body }

private def source : AnfModule :=
  ⟨[receiver (.cases 2 [.mk 1 false [3]
    (.cases 3 [.mk 0 false [4,5] (.ret (.var 5))] none)] none),nested],0⟩

private def optimized := Structured.contifyLifted source []

private def count (m : AnfModule) :=
  Specialize.count ⟨[m.funcs[0]!],0⟩

#guard (count optimized).calls == 0 && (count optimized).box == 0
#guard (count (Structured.contifyLifted source [1])).calls == 1

-- A different return shape, including an observable failure branch.
private def optional : AnfModule :=
  let producer := {nested with
    body := .ifScalar (.var 0)
      (.letVal 3 (.ctorBox 1 [.var 1]) (.ret (.var 3)))
      (.ret (.scalar 0))}
  ⟨[receiver (.cases 2 [.mk 0 true [] (.ret (.scalar 17)),
                         .mk 1 false [3] (.ret (.var 3))] none),producer],0⟩

#guard (count (Structured.contifyLifted optional [])).box == 0
#guard (count (Structured.contifyLifted optional [])).calls == 0
#guard [source,optional].all fun m => (List.range 8).all fun i =>
  let args := [PureVal.scalar i.toUInt64,.scalar (i%2).toUInt64]
  let original := evalPureModule 64 m args
  original.isSome && evalPureModule 64 (Structured.contifyLifted m []) args == original

-- An escaping result is still a constructor. No handler gets to discard it.
private def escaped : AnfModule := ⟨[receiver (.ret (.var 2)),nested],0⟩
#guard (count (Structured.contifyLifted escaped [])).box >= 2

end ContifyTest
