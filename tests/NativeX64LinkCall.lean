/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64LinkTest

set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Assurance ZellicX86
open Native.LinkCall

private def exercise (m : SinterModule) (tail : Bool) : IO Unit := do
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "emission failed")
  let off := w.funcs[m.entryFunc.toNat]!.entryOff
  let verify := if tail then validate else validateDirect
  let field := off + (if tail then 11 else 9)
  unless verify m code w && !verify m (code.set! field (code[field]! ^^^ 1)) w do
    throw (IO.userError "bad relocation decision")
  for x in [0,1,37,0xffffffffffffffff] do
    let vs := #[sampleArena0]
    let some (.returned v _ sn) := evalModule 4 m [x] vs | throw (IO.userError "SSA failed")
    unless v == (if tail then x else x+1000) && sn.length == (if tail then 2 else 0) do
      throw (IO.userError "unexpected SSA result")
    for sp in [0x31008,0xffff800000000018] do
      let L : Native.Loader.Layout :=
        ⟨xBase,code,code,off,[x],vs,if tail then 8 else 16,0x20000,sp⟩
      let (.running s,[],_) := ZellicX86.run profile quietOracle (if tail then 7 else 11) L.state 5
        | throw (IO.userError "x86 stopped")
      unless s.cpu.rip == 0x100 && s.cpu.gpr.rsp == sp+8 && s.cpu.gpr.rax == v.toBitVec &&
          s.cpu.gpr.r15 == L.state.cpu.gpr.r15 do
        throw (IO.userError "incorrect x86 result, resume or restored state")

def main : IO Unit := do
  exercise Native.LinkCall.Example.backward true
  exercise Native.LinkCall.Example.ordinary false
