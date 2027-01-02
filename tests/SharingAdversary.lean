-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured
import Sinter.Perceus.Optimize
import Sinter.Perceus.RcSound

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace SharingAdversary
open Sinter.Perceus Sinter.Core

private def row (body : AnfExp) : AnfFunDecl :=
  {name := "caller", params := [(0,.owned)], body, nextFreshId := 30}

private def box (x : Nat) (k : AnfExp) (tag : UInt16 := 7) : AnfExp :=
  .letVal x (.ctorBox tag [.var 0]) k (.scannedPtr 0)
private def copies (k : AnfExp) := box 1 (box 2 k)
private def ptr (x y : Nat) : AnfExp :=
  .letVal 5 (.runtimeCall (.ref .ptrEq) [.var x,.var y]) (.ret (.var 5)) .tagged63

-- Lexical resolution sees only the two outer boxes. At a jump, the RC
-- interpreter keeps the current environment and binds parameters over it.
-- A locally hidden use of the inner boxes can thus escape via 8 and 9.
private def captured (body : AnfExp) :=
  box 8 (box 9 (.jp 12 [] (ptr 8 9) (copies body)) 9) 8

private def aliasPair : AnfExp :=
  .letVal 8 (.atom (.var 1)) (.letVal 9 (.atom (.var 2)) (.jmp 12 []) (.scannedPtr 0)) (.scannedPtr 0)
private def joinPair : AnfExp := .jp 20 [8,9] (.jmp 12 []) (.jmp 20 [.var 1,.var 2])
private def casePair : AnfExp :=
  .letVal 7 (.ctorBox 4 [.var 1,.var 2]) (.cases 7 [.mk 4 false [8,9] (.jmp 12 [])] none)
private def projectionPair : AnfExp :=
  .letVal 7 (.ctorBox 4 [.var 1,.var 2])
    (.letVal 8 (.projField 7 0) (.letVal 9 (.projField 7 1) (.jmp 12 [])))

private def scalar (m : AnfModule) : Option (UInt64 × Nat) := do
  let .ok (.scalar x,h) := RcSound.evalRcModule 120 (perceusCompileModule m) [.scalar 17]
    | none
  guard (h.cells.all (· matches .free))
  return (x,h.freshAllocs)

private def checkEscape (body : AnfExp) : Bool := Id.run do
  let d := row (captured body)
  let m : AnfModule := ⟨[d],0⟩
  let check := (Structured.sharing m).permit
  let raw := (SlottedEgglog.spinesWith check).run m
  let blind := (SlottedEgglog.spines true).run m
  return !(ObservationGraph.isolated d).valid &&
    !(check d).any (fun permit => permit 1 && permit 2) &&
    (Specialize.rcMeasure m 17).map Prod.fst == some 0 &&
    (Specialize.rcMeasure blind 17).map Prod.fst == some 1 &&
    Specialize.rcMeasure raw 17 == Specialize.rcMeasure m 17 &&
    (scalar (Structured.run m)).map Prod.fst == some 0

#guard checkEscape joinPair
#guard checkEscape aliasPair
#guard checkEscape casePair
#guard checkEscape projectionPair

-- The join counterexample changes the answer even when both executions
-- release every heap cell. A dangling reference cannot explain the result.
#guard Id.run do
  let m : AnfModule := ⟨[row (captured joinPair)],0⟩
  let raw := (SlottedEgglog.spinesWith (Structured.sharing m).permit).run m
  return scalar m == some (0,4) && scalar raw == scalar m &&
    scalar ((SlottedEgglog.spines true).run m) == some (1,3)

-- The consumer can be compiled together with the producer or attached
-- after an open producer has already been optimized.
#guard Id.run do
  let give := row (copies (.letVal 6 (.ctorBox 4 [.var 1,.var 2]) (.ret (.var 6))))
  let caller := row (.letVal 3 (.directCall 0 [.var 0])
    (.letVal 4 (.projField 3 0) (.letVal 7 (.projField 3 1) (ptr 4 7))))
  let m : AnfModule := ⟨[give,caller],1⟩
  let optimized := Structured.run ⟨[give],0⟩
  let linked : AnfModule := ⟨optimized.funcs ++ [caller],1⟩
  return scalar m == some (0,3) && (scalar (Structured.run m)).map Prod.fst == some 0 &&
    scalar linked == scalar m

-- A distinct, non-shadowing join can still share its two private shells
-- in a module that has an identity observer elsewhere.
#guard Id.run do
  let sum := AnfExp.letVal 5 (.projField 3 0)
    (.letVal 6 (.projField 4 0) (.letVal 7 (.prim .add (.var 5) (.var 6)) (.ret (.var 7))))
  let d := row (copies (.jp 12 [3,4] sum (.jmp 12 [.var 1,.var 2])))
  let m : AnfModule := ⟨[d,row (copies (ptr 1 2))],0⟩
  let check := (Structured.sharing m).permit
  let raw := (SlottedEgglog.spinesWith check).run m
  return (ObservationGraph.isolated d).valid &&
    (check d).any (fun permit => permit 1 && permit 2) &&
    scalar m == some (34,2) && scalar raw == some (34,1) &&
    (scalar (Structured.run m)).map Prod.fst == some 34

end SharingAdversary
