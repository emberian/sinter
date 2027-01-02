-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Assurance.ShellObservation
import Sinter.Perceus.Optimize

set_option autoImplicit false
namespace CallSharingTest
open Sinter.Perceus Sinter.Core

private def fn (name : String) (vars : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name,params := vars.map (·,.owned),body,nextFreshId := 21}

private def caller := fn "caller" [0]
  (.letVal 1 (.ctorBox 7 [.var 0])
    (.letVal 2 (.ctorBox 7 [.var 0]) (.tailCall 1 [.var 1,.var 2]) (.scannedPtr 0))
    (.scannedPtr 0))
private def forwarder := fn "forwarder" [3,4] (.tailCall 2 [.var 4,.var 3])
private def consumer := fn "consumer" [1,2]
  (.letVal 6 (.projField 1 0)
    (.letVal 7 (.projField 2 0)
      (.letVal 8 (.prim .add (.var 6) (.var 7)) (.ret (.var 8)))))
private def identityTest := fn "observer" [1,2]
  (.letVal 5 (.runtimeCall (.ref .ptrEq) [.var 1,.var 2]) (.ret (.var 5)) .tagged63)
private def program (d : AnfFunDecl) : AnfModule :=
  ⟨[caller,forwarder,d,identityTest],0⟩
private def permits (m : AnfModule) :=
  (Structured.shellPolicy (Structured.shellIndex m) caller).any fun ok => ok 1 && ok 2

#guard !(Structured.Sharing.localOnly.permit caller).any (fun ok => ok 1 && ok 2)
#guard permits (program consumer)
#guard !permits (program identityTest)
#guard !permits (program {identityTest with body := .ret (.var 1)})
#guard !permits (program {consumer with body := .tailCall 8 [.var 1]})
#guard !permits (program {consumer with body := .tailCall 1 [.var 1]})
#guard !permits (program {identityTest with name := "caller"})
#guard Id.run do
  let m := program consumer
  let shared := (SlottedEgglog.spinesWith (Structured.shellPolicy (Structured.shellIndex m))).run m
  return [0,1,17,1000].all fun n =>
    Specialize.rcMeasure m n == some (2*n,2) &&
    Specialize.rcMeasure shared n == some (2*n,1) &&
    Specialize.rcMeasure (Structured.run m) n == some (2*n,1) &&
    Specialize.rcMeasure (Structured.run (program identityTest)) n == some (0,2)

#print axioms Sinter.Assurance.ShellObservation.permitted_across_calls
end CallSharingTest
