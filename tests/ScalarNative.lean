/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarNative

set_option autoImplicit false
open Sinter Sinter.Ir Sinter.Assurance Sinter.Perceus Sinter.Cert Sinter.Object
open Sinter.Assurance.Lowering.ScalarFlow
open Generate.Mask

private def corrupt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

/-- Stop at the public return, independently of the lengths of the
two machine paths. Both loaders point the saved return PC at 0x100. -/
private def machines (b : Images) (c : Call) (word : UInt64) : IO Unit := do
  let xl : Native.Loader.Layout :=
    ⟨Elf64Exe.base,b.elf,b.xCode,b.xCfg.entry,c.words,c.world.views,4096,0x200000000,0x300000008⟩
  let al : Native.ArmLoader.Layout :=
    ⟨NativePorts.Darwin.base,b.mach,b.aCode,b.aCfg.entry,c.words,c.world.views,4096,0x200000000,0x300000000⟩
  let mut x := false
  let mut a := false
  for k in [1:17] do
    if !x then
      let (.running s,[],_) := ZellicX86.run profile quietOracle k xl.state 3
        | throw (IO.userError "x86 execution failed")
      if s.cpu.rip == 0x100 then
        unless s.cpu.gpr.rax == word.toBitVec do throw (IO.userError "x86 return mismatch")
        x := true
    if !a then
      let t := _root_.run k al.state
      unless read_err t == .None do throw (IO.userError "Arm execution failed")
      if read_pc t == 0x100 then
        unless read_gpr 64 0 t == word.toBitVec do throw (IO.userError "Arm return mismatch")
        a := true
    if x && a then return
  throw (IO.userError "missing machine return")

def main (args : List String) : IO Unit := do
  let some pkg := install | throw (IO.userError "mask installation failed")
  let m := table program
  let b := pkg.files
  let off := NativePorts.Darwin.codeOff + NativePorts.Darwin.userOff
  unless b.elf.extract Elf64Exe.codeOff (Elf64Exe.codeOff+b.xCode.size) == b.xCode &&
      b.mach.extract off (off+b.aCode.size) == b.aCode do
    throw (IO.userError "installed payload mismatch")
  if Native.Incoming.validate m (corrupt b.xCode b.xCfg.entry) b.xWitness ||
      Native.ArmLoader.validate m (corrupt b.aCode b.aCfg.entry) b.aWitness then
    throw (IO.userError "modified entry accepted")
  for (x,y) in ([(0,42),(63,42),(0x7fffffffffffffff,0x6000000000000001)] : List (UInt64 × UInt64)) do
    let value := x &&& y
    let c := invocation [x,y] value
    let some (.returned v _ _) := evalModule 32 m c.words c.world.views
      | throw (IO.userError "SSA did not return")
    unless v == tagScalar value do throw (IO.userError "SSA return mismatch")
    machines b c v
    IO.println s!"{x} & {y} = {value} on SSA, x86-64 and Arm64"
  if let [file] := args then IO.FS.writeBinFile file b.elf
