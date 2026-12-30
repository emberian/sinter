/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Backend.WasmEmit

open Sinter.Runtime Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object.Elf64Host

private def probe (n : String) (op : SinterSlot) (result := (4 : VReg)) : SinterFunc :=
  SinterFunc.ofSlots n 3 .i64 #[.i64,.i64,.i64,.tok,.i64,.tok,.tok]
    #[⟨0,3,0,3,3⟩] #[op,.atomicFence 6 .seqCst 5,.ret .i64 result 6] #[0,1,2]

private def probes : Array SinterFunc :=
  #[probe "load" (.atomicLoad64 4 5 .acquire 0 0 3 16),
    probe "store" (.atomicStore64 5 .seqCst 0 0 1 3 16) 1,
    probe "cas" (.atomicCas64 4 5 .acqRel 0 0 1 2 3 16)] ++
    (#[("add",AtomicRmwOp.add64),("sub",.sub64),("band",.and64),
       ("bor",.or64),("bxor",.xor64),("swap",.xchg64)]).map fun (n,op) =>
        probe n (.atomicRmw64 op 4 5 .acqRel 0 0 1 3 16)

private def checkSemantics : IO Unit := do
  let h := (mkFreshHeapArenas 256 64)[0]!
  let cases : List (Nat × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) :=
    [(0,8,0,0,8,8),(1,0,8,0,8,8),(2,8,7,99,8,8),(2,8,8,12,8,12),
     (3,12,3,0,12,15),(4,15,4,0,15,11),(5,11,6,0,11,2),(6,2,8,0,2,10),
     (7,10,12,0,10,6),(8,6,9,0,6,9)]
  for (idx,init,x,y,result,next) in cases do
    let m : SinterModule := { funcs := probes, entryFunc := idx.toUInt16 }
    let some (.returned r vs _) := evalModule 8 m [291,x,y] #[h.writeMasked .w64 48 0 init]
      | throw (IO.userError s!"atomic semantics trapped in probe {idx}")
    unless r == result && vs[0]!.readMasked .w64 true 48 0 == next do
      throw (IO.userError s!"wrong old or new word in probe {idx}")

def main (args : List String) : IO Unit := do
  checkSemantics
  let dir := args.headD "."
  let m : SinterModule := { funcs := runtimeFuncs ++ probes, entryFunc := 0 }
  for f in m.funcs do
    unless checkFuncWf m.funcs f do throw (IO.userError s!"invalid SSA {f.name}")
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  unless checkNativeModuleX64 m code w do throw (IO.userError "x86 certificate")
  let some (arm,aw) := Arm64.emitModuleArm64 m | throw (IO.userError "ARM emission")
  unless checkNativeModuleArm64 m arm aw do throw (IO.userError "ARM certificate")
  let exports : List ElfExport := (List.range m.funcs.size).map fun i =>
    let off := w.funcs[i]!.entryOff
    let stop := if i+1 < m.funcs.size then w.funcs[i+1]!.entryOff else code.size
    { name := m.funcs[i]!.name, codeOff := off, size := stop-off }
  let elf := writeHostElf64So exports code
  unless checkStandaloneHostElf64 elf do throw (IO.userError "ELF certificate")
  IO.FS.writeBinFile (dir ++ "/atomic.so") elf
  let names := probes.toList.zipIdx.map fun (f,i) => (f.name,i)
  let some wm := WasmEmit.emitWasmModule {funcs := probes, entryFunc := 0} names
    | throw (IO.userError "Wasm emission")
  let binary := Sinter.Object.WasmBinary.encodeWasmBinary wm
  let some parsed := Sinter.Frontend.Wasm.parseWasmBinary binary
    | throw (IO.userError "Wasm atomic binary parse")
  unless Sinter.Frontend.Wasm.validateWasmModule parsed do
    throw (IO.userError "Wasm atomic binary validation")
  IO.FS.writeBinFile (dir ++ "/atomic.wasm") binary
  IO.println s!"verified {m.funcs.size} functions x86={code.size} ARM={arm.size} Wasm probes={binary.size} bytes"
