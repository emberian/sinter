-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Defunc

/-! The number of rounds needed by an unrelated export must not change
    whether a closed callback is converted to a direct dispatch. -/
set_option autoImplicit false
namespace DefuncClosure
open Sinter.Perceus

private def branch (x g : Nat) : AnfExp :=
  .letVal x (.mkPap g 1 []) (.tailCall 3 [.var x])

private def add (n : UInt64) : AnfFunDecl :=
  {name := "add" ++ toString n, params := [(0,.owned)], nextFreshId := 2
   body := .letVal 1 (.prim .add (.var 0) (.scalar n)) (.ret (.var 1))}

private def client : AnfFunDecl :=
  {name := "client", params := [(0,.owned)], nextFreshId := 3
   body := .ifScalar (.var 0) (branch 1 1) (branch 2 2)}

private def relay : AnfFunDecl :=
  {name := "relay", params := [(0,.owned)], nextFreshId := 2
   body := .letVal 1 (.applyN (.var 0) [.scalar 41]) (.ret (.var 1))}

-- The two returns connect the outermost records. Each field merge
-- exposes another pair of records at the next level.
private def nest (n base : Nat) : AnfExp :=
  (List.range n).foldr (fun i rest =>
    .letVal (base+i) (.ctorBox 0 [.var (if i == 0 then 1 else base+i-1)]) rest)
    (.ret (.var (if n == 0 then 1 else base+n-1)))

private def together (other : AnfFunDecl) : AnfModule :=
  ⟨[client,add 1,add 2,relay,other],0⟩

private def program (n : Nat) := together {
  name := "unrelated", params := [(0,.owned),(1,.owned)], nextFreshId := 2*n+2
  body := .ifScalar (.var 0) (nest n 2) (nest n (2+n)) }

private def converted (m : AnfModule) :=
  let lowered := Defunc.lower (Defunc.run m [0,4] 2048)
  !LowerM.modHasApplyN lowered && [0,1].all fun x =>
    let args := [PureVal.scalar x]
    let r := evalPureModule 32 m args
    r == some (.scalar (if x == 0 then 43 else 42)) && evalPureModule 32 lowered args == r

#guard converted (program 128)
#guard converted (program 129)
#guard converted (program 512)

-- A recursive list relates a class to its own tail. Cycles are fine
-- once there are no more distinct roots to merge.
private def cyclic := together {
  name := "list", params := [(0,.owned)], nextFreshId := 6
  body := .jp 1 [1,2]
    (.ifScalar (.var 1)
      (.letVal 3 (.prim .sub (.var 1) (.scalar 1))
        (.letVal 4 (.ctorBox 1 [.var 1,.var 2]) (.jmp 1 [.var 3,.var 4])))
      (.ret (.var 2)))
    (.jmp 1 [.var 0,.scalar 0]) }
#guard converted cyclic

-- A public relay admits unknown callbacks. A truncated input scan
-- cannot establish closure either. Neither may authorize conversion.
#guard (Defunc.prepare? (program 129) [0,3,4] 2048).isNone
#guard (Defunc.prepare? (program 129) [0,4] 1).isNone

end DefuncClosure
