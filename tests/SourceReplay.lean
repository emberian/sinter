/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.GraphLiteral

set_option autoImplicit false
open Sinter Sinter.Frontend Sinter.Ir Sinter.Assurance Sinter.Perceus Sinter.Cert Sinter.Object
open Sinter.Assurance.Project.Identity

private def corrupt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

private def runModels (label : String) (steps : Nat) (m : SinterModule) (b : Images)
    (c : Call) (word : UInt64) : IO Unit := do
  let some (.returned v _ _) := evalModule steps m c.words c.world.views
    | throw (IO.userError "SSA did not return")
  let xl : Native.Loader.Layout :=
    ⟨Elf64Exe.base,b.elf,b.xCode,b.xCfg.entry,c.words,c.world.views,4096,0x200000000,0x300000008⟩
  let al : Native.ArmLoader.Layout :=
    ⟨NativePorts.Darwin.base,b.mach,b.aCode,b.aCfg.entry,c.words,c.world.views,4096,0x200000000,0x300000000⟩
  let (.running s,[],_) := ZellicX86.run profile quietOracle steps xl.state 3
    | throw (IO.userError "x86 process failed")
  let t := _root_.run steps al.state
  unless v == word && s.cpu.rip == 0x100 && s.cpu.gpr.rax == word.toBitVec &&
      read_pc t == 0x100 && read_gpr 64 0 t == word.toBitVec && read_err t == .None do
    throw (IO.userError s!"reply mismatch for {label}")
  IO.println s!"{label} -> {word} (SSA, x86-64, Arm64)"

def main (args : List String) : IO Unit := do
  let m := optimized (Project.rc metaData)
  let some ⟨b,_⟩ := install
    | throw (IO.userError "production graph validation failed")
  let off := NativePorts.Darwin.codeOff + NativePorts.Darwin.userOff
  unless b.elf.extract Elf64Exe.codeOff (Elf64Exe.codeOff+b.xCode.size) == b.xCode &&
      b.mach.extract off (off+b.aCode.size) == b.aCode do
    throw (IO.userError "installed code or placement bound differs")
  let g := Project.armGraph b.aCfg.entry
  if graphs m {b with xCode := corrupt b.xCode b.xCfg.entry} g ||
      graphs m {b with aCode := corrupt b.aCode b.aCfg.entry} g ||
      graphs m b (Project.armGraph (b.aCfg.entry+4)) then
    throw (IO.userError "accepted a damaged graph")
  for n in ([0,1,37,37,2^62-1] : List (Fin (2^62))) do
    runModels s!"identity {n.val}" 2 m b (call n) (tagScalar n.val.toUInt64)
  if let [dir] := args then IO.FS.writeBinFile (dir ++ "/identity") b.elf
  for n in [0,42,32767,32768] do
    let some (_,worker) := (Immediate.binary n).compile Immediate.entry
      | throw (IO.userError "literal compilation failed")
    let code := optimized worker
    let some ⟨img,_⟩ := buildNumericImages code
      | throw (IO.userError "literal package failed")
    let ok := graphs code img (Immediate.graph img.aCfg.entry n)
    -- This graph only materializes one 16-bit immediate on Arm.
    unless ok == (n < 32768) do
      throw (IO.userError s!"unexpected literal graph result at {n}")
    if let [dir] := args then IO.FS.writeBinFile (dir ++ s!"/literal-{n}") img.elf
    if ok then
      runModels s!"constant {n}" 3 code img (Immediate.call n Lowering.Boxed.world)
        (tagScalar n.toUInt64)
