/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ThinSource

set_option autoImplicit false
open Sinter Sinter.Assurance Sinter.Frontend Sinter.Ir Sinter.Perceus Sinter.Object
open Sinter.Cert

private def abi : ThinLink.EntryABI := fun ty =>
  let nat := KExpr.const (.mkSimple "Nat") []
  if ty == .forallE (.mkSimple "n") nat nat then some (1,.scalar) else none

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected fixture directory")
  let read := fun file => IO.FS.readBinFile (System.FilePath.mk dir / file)
  let base ← read "Base.olean"
  let caller ← read "Caller.olean"
  let a ← read "Base.sinter.o"
  let b ← read "Caller.sinter.o"
  let entry := KName.mkSimple "relay"
  let some p := ThinProjection.install [base,caller] [b,a] entry abi
    | throw (IO.userError "two-object projection rejected")
  let i := p.target.image
  let some reordered := ThinProjection.install [caller,base] [a,b] entry abi
    | throw (IO.userError "object permutation rejected")
  unless i.elf == (← read "relay") && i.elf == reordered.target.image.elf do
    throw (IO.userError "the semantic checker and the CLI produced different images")
  let pc := i.launch.entry
  let altered := i.code.set! (pc+11) (i.code[pc+11]! ^^^ 1)
  if Native.LinkCall.validate i.ir altered i.witness then
    throw (IO.userError "corrupt jump displacement accepted")
  let other ← read "Other.sinter.o"
  unless (ThinLink.linkMods abi [b,other] entry).isSome do
    throw (IO.userError "same-ABI control failed to link")
  if (ThinProjection.install [base,caller] [b,other] entry abi).isSome ||
      (ThinProjection.install [← read "Other.olean",caller] [b,a] entry abi).isSome then
    throw (IO.userError "accepted an addition in place of the projection")
  let views := Lowering.Boxed.world.views
  for n in ([0,1,37,37,4611686018427387903] : List UInt64) do
    let w := tagScalar n
    let some (.returned v _ [outer,inner]) := evalModule p.target.route.cost i.ir [w] views
      | throw (IO.userError "missing SSA return or observation")
    unless v == w && outer.funcId == i.ir.entryFunc && inner.funcId != outer.funcId do
      throw (IO.userError "wrong answer or caller/callee order")
    let layout : Native.Loader.Layout :=
      ⟨Elf64Exe.base,i.elf,i.code,pc,[w],views,4096,0x200000000,0x300000008⟩
    let (.running s,[],_) := ZellicX86.run profile quietOracle 7 layout.state 0
      | throw (IO.userError "x86 process did not run")
    unless s.cpu.gpr.rax == w.toBitVec && s.cpu.rip == 0x100 &&
        s.cpu.gpr.rsp == layout.sp+8 && s.cpu.gpr.r15 == layout.state.cpu.gpr.r15 do
      throw (IO.userError "x86 result, stack or saved register mismatch")
  IO.println s!"Verified route in {i.ir.funcs.size}-procedure image, entry {i.ir.entryFunc}, code offset {pc}"
