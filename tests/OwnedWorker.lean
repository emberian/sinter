-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Optimize

/-! A guarded update can recycle its incoming record on every trip. A
    scalar-only worker and one returning a field still benefit from splitting. -/
set_option autoImplicit false
namespace OwnedWorker
open Sinter.Perceus Specialize

private def step (write direct : Bool) : AnfFunDecl :=
  let update := if write then AnfRhs.arraySetCow 2 (.scalar 0) (.var 0)
                else .prim .add (.var 2) (.scalar 1)
  let advance := AnfExp.letVal 4 update
    (.letVal 5 (.prim .sub (.var 0) (.scalar 1))
    (.letVal 6 (.ctorBox 0 [.var 4,.var 3]) (.tailCall 0 [.var 5,.var 6])))
  let exit := if direct then AnfExp.ret (.var 1)
              else .letVal 7 (.projField 1 1) (.ret (.var 7))
  { name := "advance", params := [(0,.owned),(1,.owned)], nextFreshId := 8
    body := .ifScalar (.var 0) (.cases 1 [.mk 0 false [2,3] advance] none) exit }

private def keys (d : AnfFunDecl) :=
  ((worker [] false {} d (plain 0 2)).map (·.keys)).getD []

#guard keys (step true true) == [plain 0 2]
#guard (keys (step false true)).map (·.arity) == [3]
#guard (keys (step true false)).map (·.arity) == [3]

private def original : AnfModule := ⟨[step true true],0⟩
private def chosen := optimizeAnf original

#guard (List.range 7).all fun n =>
  let args := [PureVal.scalar n.toUInt64,.ctor 0 [.array [.scalar 10],.scalar 19]]
  let expected := some (PureVal.ctor 0 [.array [.scalar (if n == 0 then 10 else 1)],.scalar 19])
  evalPureModule 128 original args == expected && evalPureModule 128 chosen args == expected

theorem correct (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i original xs = some v) ↔
    (∃ j, evalPureModule j chosen xs = some v) :=
  optimizeAnf_sound original {} xs v

end OwnedWorker
