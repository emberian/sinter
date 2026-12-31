/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoopExamples
import Sinter.Assurance.WholeSystemSpec

/-! Reconstruct both recurrence certificates, run actual source and SSA
examples, and optionally write the numeric Linux launchers. -/
set_option autoImplicit false
open Sinter Sinter.Assurance Sinter.Assurance.Lowering.ScalarFlow Sinter.Perceus Sinter.Ir
open Loop.Examples

private def exercise (dir : Option String) (name : String) (p : AnfModule)
    (result : UInt64 → UInt64 → UInt64) : IO Unit := do
  let (specialized,rc) := Frontend.Specialize.compileAnf p
  let m := optimized rc
  let some ⟨images,_⟩ := buildNumericImages m | throw (IO.userError s!"{name} failed to package")
  for (x,y) in ([(0,42),(1,0),(17,91),(257,4096),(513,0x7fffffffffff0000)] :
      List (UInt64 × UInt64)) do
    let expected := result x y
    let args := [PureVal.scalar x,PureVal.scalar y]
    let some (.scalar pureWord) := evalPureModule 8192 p args
      | throw (IO.userError "pure evaluation failed")
    let some (.scalar transformed) := evalPureModule 8192 specialized args
      | throw (IO.userError "specialized evaluation failed")
    let .ok (.scalar rcWord,_) := RcSound.evalRcModule 8192 rc args
      | throw (IO.userError "ownership evaluation failed")
    unless pureWord == expected && transformed == expected && rcWord == expected do
      throw (IO.userError s!"{name} source mismatch at {x}, {y}")
    for code in [linked rc,m] do
      let some (.returned word _ snaps) :=
        evalModule 16384 code [tagScalar x,tagScalar y] HeapSim.Boundary.ready.views
        | throw (IO.userError "target evaluation failed")
      unless word == tagScalar expected && snaps.length == x.toNat+3 do
        throw (IO.userError s!"{name} target mismatch at {x}, {y}")
  if let some path := dir then IO.FS.writeBinFile (path ++ "/" ++ name) images.elf
  IO.println s!"{name} checked 5 source, specialized, RC, linked and optimized runs"

def main (args : List String) : IO Unit := do
  let some ⟨k,_⟩ := Loop.stride 48 (optimizedSource (linear 17)) | throw (IO.userError "missing stride")
  let some ⟨op,_⟩ := Loop.boundedFold 48 (optimizedSource mixed) | throw (IO.userError "missing fold")
  unless k == 17 && decide (op = formula) do throw (IO.userError "unexpected recurrence")
  unless (Loop.stride 48 (linear 17 0)).isNone &&
      (Loop.boundedFold 48 (linear 17 0)).isNone do throw (IO.userError "zero decrement")
  exercise args.head? "stride" (linear 17) (fun x y => x*17+y)
  exercise args.head? "checksum" mixed (fun x y => y ^^^ checksum (x.toNat%256))
