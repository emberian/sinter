/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64StackGraph
import Sinter.Assurance.X64Examples

/-! Exercise selected entries with three live stack words, a long
displacement, and a stack argument driving a conditional branch. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Assurance ZellicX86 Example
open Native.Incoming

private def distant : SinterModule :=
  {funcs := #[SinterFunc.ofSlots "last" 24 .i64
    (Array.replicate 24 .i64 ++ #[.tok]) #[⟨0,1,0,24,24⟩]
    #[.ret .i64 23 24] ((List.range 24).map Nat.toUInt16).toArray],entryFunc := 0}

private def exercise (m : SinterModule) (args : AbiWords) (steps : Nat) (answer : UInt64) : IO Unit := do
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "x86 emission failed")
  unless validate m code w && !Native.RegGraph.validate m code w do
    throw (IO.userError "expected an entry with live stack arguments")
  let off := w.funcs[m.entryFunc.toNat]!.entryOff
  if validate m (code.set! (off+4) (code[off+4]! ^^^ 8)) w then
    throw (IO.userError "mutated load displacement accepted")
  let load (sp : Addr) : Native.Loader.Layout :=
    ⟨xBase,code,code,off,args,#[sampleArena0],0,0x20000,sp⟩
  let some (.returned v _ _) := evalModule 20 m args #[sampleArena0]
    | throw (IO.userError "source evaluation failed")
  unless v == answer do throw (IO.userError "source mismatch")
  for sp in [0x30ff8,0xffff800000000008] do
    unless accessible sp (transfers m w) do throw (IO.userError "valid placement rejected")
    let (.running s,[],_) := ZellicX86.run profile quietOracle steps (load sp).state 3
      | throw (IO.userError "stopped before RET")
    unless s.cpu.rip == 0x100 && s.cpu.gpr.rsp == sp+8 && s.cpu.gpr.rax == v.toBitVec do
      throw (IO.userError "incorrect x86 return")
  let edge : Addr := 0x7ffffffffff8
  unless edge.canonical profile.feat.la57 && !accessible edge (transfers m w) do
    throw (IO.userError "missed noncanonical argument address")
  let (.done (.killed _ (.exception (.ss _))),_,_) :=
      ZellicX86.run profile quietOracle steps (load edge).state 3
    | throw (IO.userError "expected stack-segment exception")

def main : IO Unit := do
  exercise eightM eightArgs 7 42
  exercise eightM [5,4,3,2,1,0xffffffffffffffff,1,9] 7 9
  exercise sixM [0,1,2,3,4,0] 6 42
  exercise distant ((List.range 24).map Nat.toUInt64) 3 23
