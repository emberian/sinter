-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr

set_option autoImplicit false
namespace Sinter.Frontend.TraversalLoan.Tests
open Sinter.Perceus

private def block (x key h t cmp : Nat) (miss : UInt64 := 0) : AnfExp :=
  .cases x [
    .mk 0 true [] (.ret (.scalar miss)),
    .mk 1 false [h,t] (
      .letVal cmp (.prim .eq (.var h) (.var key)) (
      .ifScalar (.var cmp) (.ret (.var h)) (.jmp 9 [.var t,.var key])))] none

private def walk : AnfFunDecl :=
  {name := "lookup", params := [(0,.owned),(1,.owned)],
   body := .jp 9 [2,3] (block 2 3 4 5 6) (block 0 1 7 8 9)}

private def recovered := (recover? walk 0).getD walk
#guard recovered.params == [(0,.borrowed),(2,.owned)]
#guard LowerM.hasSelfTail 0 recovered.body

private def input : PureVal :=
  .ctor 1 [.scalar 7,.ctor 1 [.scalar 2,.ctor 1 [.scalar 4,.scalar 0]]]

#guard [walk,recovered].all fun d =>
  [0,7,2,4,9].all fun n =>
    evalPureModule 80 ⟨[d],0⟩ [input,.scalar n] ==
      some (.scalar (if [7,2,4].contains n then n else 0))

-- A selected field escapes and must be retained before return. No
-- reset of the borrowed parent may precede the recursive edge.
#guard match (perceusCompileModule ⟨[recovered],0⟩ (eraseScalarRc := true)).funcs.head!.body with
  | .cases 0 [_,.mk 1 false [4,6]
      (.letVal _ _ (.ifScalar _ (.dup 4 _) (.tailCall 0 [.var 6,.var 2])) _)] none => true
  | _ => false

-- Equal-looking continuations can differ in a constant, capture a
-- fixed parameter, or recurse through a different join label.
#guard (recover? {walk with body := .jp 9 [2,3] (block 2 3 4 5 6 1) (block 0 1 7 8 9)} 0).isNone
#guard (recover? {walk with body := .jp 9 [2,3] (block 2 1 4 5 6) (block 0 1 7 8 9)} 0).isNone
#guard (recover? {walk with body := .jp 10 [2,3] (block 2 3 4 5 6) (block 0 1 7 8 9)} 0).isNone
#guard (recover? {walk with signature := .words [0]} 0).isNone
#guard (recover? {walk with body := .jp 9 [2,3] (block 2 3 4 5 6) (block 0 1 7 8 8)} 0).isNone

-- A fresh cursor or a local owner in an invariant borrowed position
-- could require a post-call release and would defeat the tail loop.
private def fresh (x key h t z : Nat) (cursor : Bool) : AnfExp :=
  .cases x [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [h,t]
    (.letVal z (.ctorBox 0 [.var h])
      (.jmp 9 (if cursor then [.var z,.var key] else [.var t,.var z])))] none

private def rebuilt (cursor : Bool) : AnfFunDecl :=
  {walk with
    params := [(0,.owned),(1,.borrowed)]
    body := .jp 9 [2,3] (fresh 2 3 4 5 6 cursor) (fresh 0 1 7 8 9 cursor)}

#guard (recover? (rebuilt true) 0).isNone
#guard (recover? (rebuilt false) 0).isNone

-- Consuming an exhaustive fold can reclaim the spine incrementally.
private def allRows (x key h t : Nat) :=
  AnfExp.cases x [.mk 0 true [] (.ret (.var key)), .mk 1 false [h,t]
    (.jmp 9 [.var t,.var key])] none
#guard (recover? {walk with body := .jp 9 [2,3] (allRows 2 3 4 5) (allRows 0 1 7 8)} 0).isNone

private def m : AnfModule := ⟨[walk],0⟩
#guard (run m m true false).funcs.head!.params == walk.params
#guard (run m m false true).funcs.head!.params == walk.params
#guard (run m m false false).funcs.head!.params == recovered.params

end Sinter.Frontend.TraversalLoan.Tests
