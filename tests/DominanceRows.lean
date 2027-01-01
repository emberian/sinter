-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ir.SsaCore

/-! Exact ordered rows matter to clients of the dominance solver.
    Reaching a fixed point of set membership alone cannot stop this
    iteration. -/
set_option autoImplicit false
namespace DominanceRowsTest
open Sinter.Ir

-- Row 1 has a self-edge. Its mask is {7} from the start, while each
-- further sweep must retain one more occurrence of 7 in the result.
private def repeated (k : Nat) :=
  domFixLoop 2 #[[],[1]] #[[],[7]] k #[[],[9]] #[[],[7]]

#guard repeated 0 == #[[],[9]]
#guard repeated 1 == #[[],[7]]
#guard repeated 4 == #[[],[7,7,7,7]]

-- Each shared tail survives unchanged. Copies of its elements in the
-- prefix of the first operand must also survive, in the original order.
private def tail : List VReg := [0,1,2,3,4,5,6,7,8,9]
#guard Dom.meetRows 0 tail (99 :: tail) == tail
#guard Dom.meetRows 0 ([3,99,3,4] ++ tail) tail == [3,3,4] ++ tail

-- Unrelated rows exercise both word boundaries and high sparse ids.
private def wide : List VReg :=
  [0,63,64,65535,64] ++ (List.range 99).map fun i => (i*117).toUInt16
private def other : List VReg :=
  [64,65535,0] ++ (List.range 61).map fun i => (i*351).toUInt16
#guard [0,1,17,1024].all fun w =>
  Dom.meetRows w wide other == wide.filter other.contains

private def exercise (k : Nat) : Bool := Id.run do
  let n := 2 + k%9
  let defs := ((List.range n).map fun i =>
    [(3*i+k).toUInt16, (i+63).toUInt16, (7*i).toUInt16]).toArray
  let preds := ((List.range n).map fun i =>
    if i == 0 then [] else [i-1, (3*i+k)%n, (2*i+1)%n]).toArray
  let ins := Array.replicate n [42]
  let outs := Array.replicate n ((List.range 80).map Nat.toUInt16)
  return [0,1,2,4,n+1].all fun fuel =>
    domFixLoop n preds defs fuel ins outs == domFixLoopSpec n preds defs fuel ins outs

#guard (List.range 32).all exercise
#print axioms Sinter.Ir.domFixLoop_eq
end DominanceRowsTest
