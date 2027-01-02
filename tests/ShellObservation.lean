-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Assurance.ShellObservation
import Sinter.Perceus.Structured
import Sinter.Perceus.Optimize

set_option autoImplicit false
namespace ShellObservationTest
open Sinter.Perceus Sinter.Core
open Sinter.Assurance.ShellObservation

private def row (name : String) (body : AnfExp) : AnfFunDecl :=
  {name, params := [(0,.owned)], body, nextFreshId := 20}

private def copies (k : AnfExp) : AnfExp :=
  .letVal 1 (.ctorBox 7 [.var 0]) (.letVal 2 (.ctorBox 7 [.var 0]) k (.scannedPtr 0)) (.scannedPtr 0)
private def sum (a b : Nat) :=
  AnfExp.letVal 5 (.projField a 0)
    (.letVal 6 (.projField b 0) (.letVal 7 (.prim .add (.var 5) (.var 6)) (.ret (.var 7))))
private def ptr (a b : Nat) :=
  AnfExp.letVal 5 (.runtimeCall (.ref .ptrEq) [.var a,.var b]) (.ret (.var 5)) .tagged63
private def join (k : AnfExp) :=
  AnfExp.jp 12 [3,4] k (.ifScalar (.var 0) (.jmp 12 [.var 1,.var 2]) (.jmp 12 [.var 2,.var 1]))
private def observer := row "observer" (copies (ptr 1 2))
private def exampleTable (k : AnfExp) : AnfModule := ⟨[row "caller" (copies k),observer],0⟩
private def privatePair (k : AnfExp) :=
  let m := exampleTable k
  ((Structured.sharing m).permit m.funcs.head!).any fun allow => allow 1 && allow 2

-- Two independent uses through a branch and join.
#guard privatePair (join (sum 3 4))
#guard privatePair (.jp 12 [3,4,9]
  (.ifScalar (.var 9) (.jmp 12 [.var 4,.var 3,.scalar 0]) (sum 3 4))
  (.jmp 12 [.var 1,.var 2,.var 0]))
#guard !privatePair (join (ptr 3 4))
#guard !privatePair (.letVal 8 (.atom (.var 2)) (ptr 1 8))
#guard !privatePair (.letVal 8 (.ctorBox 3 [.var 1,.var 2]) (.ret (.var 8)))
#guard !privatePair (.letVal 6 (.mkPap 100 2 [.var 1]) (.ret (.var 6)))
#guard !privatePair (.tailCall 0 [.var 1])
#guard !privatePair (.letVal 6 (.directCall 101 [.var 2]) (.ret (.var 6)))
#guard !privatePair (.letVal 1 (.atom (.var 2)) (ptr 1 2))
#guard !privatePair (.jmp 99 [.var 0])
#guard !privatePair (.ret (.var 404))

private def blocked (op : RuntimeOp) :=
  let m := exampleTable (join (sum 3 4))
  let d := row "effect" (.letVal 9 (.runtimeCall op [.var 0,.var 0]) (.ret (.var 9)))
  ((Structured.sharing {m with funcs := d::m.funcs}).permit m.funcs.head!).isNone
#guard blocked .sendLinear && blocked (.process .traceIfShared) && blocked (.process (.foreign 0))

-- Observe physical identity in the RC interpreter. Blind CSE changes
-- the equality test. The checked path retains distinct equal objects.
#guard Id.run do
  let m := exampleTable (join (ptr 3 4))
  let old := Specialize.rcMeasure m 17
  let blind := Specialize.rcMeasure ((Structured.pipeline true).run m) 17
  let guarded := Specialize.rcMeasure (Structured.run m) 17
  return old == some (0,2) && blind == some (1,1) && guarded == old

#guard Id.run do
  let m := exampleTable (join (sum 3 4))
  let off := (Structured.pipeline false).run m
  let out := Structured.run m
  return [0,1,17,1000].all fun n =>
    Specialize.rcMeasure off n == some (2*n,2) && Specialize.rcMeasure out n == some (2*n,1)

open Omni in
example (see : Nat → Bool) (u v : UInt64) :
    Boundary.project see ⟨[.syscall u v],0⟩ = ⟨[.syscall u v],0⟩ := by
  simp [Boundary.project,Boundary.visible]

#print axioms Sinter.Core.Omni.Boundary.At.bind
#print axioms Sinter.Core.Omni.Boundary.At.trans
#print axioms Sinter.Core.Omni.Boundary.iff_post
#print axioms Sinter.Core.Omni.Boundary.exact_iff
#print axioms checked
#print axioms required
#print axioms permitted_pair

end ShellObservationTest
