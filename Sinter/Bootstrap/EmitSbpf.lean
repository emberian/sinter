/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.SbpfBootstrap

/-!
# Step 1 Standalone Native Binary & Concrete Certificate Emitter CLI (`Sinter.Bootstrap.EmitSbpf`)

1. Emits `libsinter_sbpf.so` (Linux x86-64), `libsinter_sbpf.dylib` (macOS ARM64), and the four
   sBPF version opcode tables (`arena1_v0..v3.bin`) to `OUTDIR`, checking both in-kernel binary
   verifiers (`checkNativeModuleX64`, `checkNativeModuleArm64`) and standalone container checks
   (`checkStandaloneHostElf64`, `checkStandaloneMachO64`).
2. When `--emit-cert-lean <PATH>` is passed, writes the concrete `ByteArray` machine-code &
   allocation witnesses into `Sinter.Bootstrap.SbpfCert` so `lean`, `con-ron --verified`, and
   `nanoda_bin` (`permitted_axioms: []`) certify the exact emitted machine bytes in seconds
   without trusting `leanc`, `clang`, or `emitModule*`!
-/

set_option autoImplicit false

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Bootstrap
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

private partial def chunkBytes (bs : List UInt8) : List (List UInt8) :=
  if bs.isEmpty then []
  else (bs.take 64) :: chunkBytes (bs.drop 64)

private def fmtByteList (bs : List UInt8) : String :=
  match chunkBytes bs with
  | [] => "[]"
  | chunks =>
    let strs := chunks.map fun c =>
      "([" ++ String.intercalate ", " (c.map fun b => toString b.toNat) ++ "] : List UInt8)"
    "(" ++ String.intercalate " ++ " strs ++ ")"

private def fmtByteArray (ba : ByteArray) : String :=
  "ByteArray.mk { toList := " ++ fmtByteList ba.data.toList ++ " }"

private def fmtValTy : ValTy → String
  | .i8         => "ValTy.i8"
  | .i16        => "ValTy.i16"
  | .i32        => "ValTy.i32"
  | .i64        => "ValTy.i64"
  | .f32        => "ValTy.f32"
  | .f64        => "ValTy.f64"
  | .v128       => "ValTy.v128"
  | .tok        => "ValTy.tok"
  | .shapeGuard => "ValTy.shapeGuard"

private def fmtSinterBlock (b : SinterBlock) : String :=
  "{ startOp := " ++ toString b.startOp.toNat ++
  ", endOp := " ++ toString b.endOp.toNat ++
  ", paramsOff := " ++ toString b.paramsOff.toNat ++
  ", paramsCnt := " ++ toString b.paramsCnt.toNat ++
  ", tokParam := " ++ toString b.tokParam.toNat ++ " }"

private def fmtSinterFunc (fn : SinterFunc) : String :=
  let blks := "([" ++ String.intercalate ", " (fn.blocks.toList.map fmtSinterBlock) ++ "] : List SinterBlock).toArray"
  let rtys := "([" ++ String.intercalate ", " (fn.regTypes.toList.map fmtValTy) ++ "] : List ValTy).toArray"
  "{ name := \"" ++ fn.name ++ "\"" ++
  ", numRegs := " ++ toString fn.numRegs.toNat ++
  ", arity := " ++ toString fn.arity.toNat ++
  ", retTy := " ++ fmtValTy fn.retTy ++
  ", numOps := " ++ toString fn.numOps.toNat ++
  ", opsSlab := " ++ fmtByteArray fn.opsSlab ++
  ", argsSlab := " ++ fmtByteArray fn.argsSlab ++
  ", blocks := " ++ blks ++
  ", regTypes := " ++ rtys ++ " }"

private def fmtSinterModule (m : SinterModule) : String :=
  let fns := "([" ++ String.intercalate ", " (m.funcs.toList.map fmtSinterFunc) ++ "] : List SinterFunc).toArray"
  "{ funcs := " ++ fns ++ ", entryFunc := " ++ toString m.entryFunc.toNat ++
  ", rodata := " ++ fmtByteArray m.rodata ++ " }"

private def fmtRegLoc (rl : RegLoc) : String :=
  match rl with
  | .physGpr p  => "RegLoc.physGpr " ++ toString p.toNat
  | .physSimd p => "RegLoc.physSimd " ++ toString p.toNat
  | .spill s    => "RegLoc.spill " ++ toString s.toNat
  | .spill128 s => "RegLoc.spill128 " ++ toString s.toNat
  | .erased     => "RegLoc.erased"

private def fmtPhysLoc (pl : PhysLoc) : String :=
  match pl with
  | .gpr r       => "PhysLoc.gpr " ++ toString r.toNat
  | .simd r      => "PhysLoc.simd " ++ toString r.toNat
  | .stackSlot d => "PhysLoc.stackSlot (" ++ toString d ++ ")"
  | .constVal v  => "PhysLoc.constVal " ++ toString v.toNat

private def fmtAllocPlan (ap : AllocPlan) : String :=
  let locsStr := "([" ++ String.intercalate ", " (ap.locs.toList.map fmtRegLoc) ++ "] : List RegLoc).toArray"
  let obsStr := "[" ++ String.intercalate ", " (ap.liveAtObs.map fun (oid, bid, pc, lr) =>
    let lrStr := "[" ++ String.intercalate ", " (lr.map fun (vr, rl) =>
      "(" ++ toString vr.toNat ++ ", " ++ fmtRegLoc rl ++ ")") ++ "]"
    "(" ++ toString oid.toNat ++ ", " ++ toString bid.toNat ++ ", " ++ toString pc.toNat ++ ", " ++ lrStr ++ ")") ++ "]"
  "{ numPhysUsed := " ++ toString ap.numPhysUsed.toNat ++
  ", numSimdUsed := " ++ toString ap.numSimdUsed.toNat ++
  ", numSpills := " ++ toString ap.numSpills.toNat ++
  ", numSpill128 := " ++ toString ap.numSpill128.toNat ++
  ", locs := " ++ locsStr ++
  ", liveAtObs := " ++ obsStr ++ " }"

private def fmtObsEntry (oe : ObserveEntry) : String :=
  let lmStr := "([" ++ String.intercalate ", " (oe.liveMap.toList.map fun (vr, pl) =>
    "(" ++ toString vr.toNat ++ ", " ++ fmtPhysLoc pl ++ ")") ++ "] : List (VReg × PhysLoc)).toArray"
  "{ obsId := " ++ toString oe.obsId.toNat ++
  ", blockId := " ++ toString oe.blockId.toNat ++
  ", opIdx := " ++ toString oe.opIdx.toNat ++
  ", nativeOff := " ++ toString oe.nativeOff.toNat ++
  ", liveMap := " ++ lmStr ++ " }"

private def fmtX64Witness (w : X64.X64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    let sfStr := "([" ++ String.intercalate ", " (fw.shortFlags.toList.map fun (a, b) =>
      "(" ++ toString a ++ ", " ++ toString b ++ ")") ++ "] : List (Bool × Bool)).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++
    ", shortFlags := " ++ sfStr ++ " }") ++ "] : List X64.X64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

private def fmtArm64Witness (w : Arm64.Arm64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++ " }") ++ "] : List Arm64.Arm64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

private def renderCertLean (x64Code : ByteArray) (x64Wit : X64.X64ModWitness)
    (armCode : ByteArray) (armWit : Arm64.Arm64ModWitness) : String :=
  let x64Off0 := x64Wit.funcs[0]!.entryOff
  let x64Off1 := x64Wit.funcs[1]!.entryOff
  let armOff0 := armWit.funcs[0]!.entryOff
  let armOff1 := armWit.funcs[1]!.entryOff
  "/- SPDX-License-Identifier: AGPL-3.0-only -/\n" ++
  "import Sinter.Bootstrap.SbpfBootstrap\n\n" ++
  "set_option autoImplicit false\n" ++
  "set_option maxRecDepth 131072\n" ++
  "set_option maxHeartbeats 16000000\n\n" ++
  "namespace Sinter.Bootstrap\n\n" ++
  "open Sinter.Ir Sinter.Backend Sinter.Cert\n" ++
  "open Sinter.Object.Elf64Host Sinter.Object.MachO64Host\n\n" ++
  "def step1CertifiedModule : SinterModule :=\n  " ++ fmtSinterModule machStep1Module ++ "\n\n" ++
  "def step1X64Code : ByteArray :=\n  " ++ fmtByteArray x64Code ++ "\n\n" ++
  "def step1X64Wit : X64.X64ModWitness :=\n  " ++ fmtX64Witness x64Wit ++ "\n\n" ++
  "def step1LinuxSo : ByteArray :=\n  writeHostElf64So (step1ElfExports " ++
    toString x64Off0 ++ " " ++ toString x64Off1 ++ " " ++ toString x64Code.size ++ ") step1X64Code\n\n" ++
  "def step1Arm64Code : ByteArray :=\n  " ++ fmtByteArray armCode ++ "\n\n" ++
  "def step1Arm64Wit : Arm64.Arm64ModWitness :=\n  " ++ fmtArm64Witness armWit ++ "\n\n" ++
  "def step1MacosDylib : ByteArray :=\n  writeHostMachO64Dylib \"@rpath/libsinter_sbpf.dylib\" (step1MachOExports " ++
    toString armOff0 ++ " " ++ toString armOff1 ++ ") step1Arm64Code\n\n" ++
  "/-- Concrete x86-64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep1_x64_binary_certified :\n" ++
  "    (checkNativeModuleX64 step1CertifiedModule step1X64Code step1X64Wit &&\n" ++
  "     decide (step1X64Code.size > 200)) = true := rfl\n\n" ++
  "theorem machStep1_x64_so_header_certified :\n" ++
  "    ZellicX86.elfMagic (rdByte step1LinuxSo) = true ∧\n" ++
  "    (ZellicX86.ElfHeader.read (rdByte step1LinuxSo)).type = ZellicX86.ET_DYN ∧\n" ++
  "    (ZellicX86.ElfHeader.read (rdByte step1LinuxSo)).machine = ZellicX86.EM_X86_64 :=\n" ++
  "  ⟨writeHostElf64So_elfMagic _ _ _, (writeHostElf64So_type_machine _ _ _).1, (writeHostElf64So_type_machine _ _ _).2.1⟩\n\n" ++
  "/-- Concrete AArch64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep1_arm64_binary_certified :\n" ++
  "    (checkNativeModuleArm64 step1CertifiedModule step1Arm64Code step1Arm64Wit &&\n" ++
  "     decide (step1Arm64Code.size > 200)) = true := rfl\n\n" ++
  "theorem machStep1_arm64_dylib_header_certified :\n" ++
  "    let bs := step1MacosDylib.data.toList\n" ++
  "    rdU32List bs 0 = MH_MAGIC_64 ∧ rdU32List bs 4 = CPU_TYPE_ARM64 ∧ rdU32List bs 12 = MH_DYLIB :=\n" ++
  "  writeHostMachO64Dylib_header _ _ _\n\n" ++
  "#trjitt_verify_axioms machStep1_x64_binary_certified\n" ++
  "#trjitt_verify_axioms machStep1_x64_so_header_certified\n" ++
  "#trjitt_verify_axioms machStep1_arm64_binary_certified\n" ++
  "#trjitt_verify_axioms machStep1_arm64_dylib_header_certified\n\n" ++
  "end Sinter.Bootstrap\n"

def main (args : List String) : IO UInt32 := do
  let outDir := args.headD "."
  IO.FS.createDirAll outDir
  match buildStep1LinuxSo, buildStep1MacosDylib with
  | some (so, x64Code, x64Wit), some (dylib, armCode, armWit) =>
    unless checkNativeModuleX64 machStep1Module x64Code x64Wit do
      IO.eprintln "FAIL: checkNativeModuleX64 rejected machStep1Module"
      return 1
    unless checkStandaloneHostElf64 so do
      IO.eprintln "FAIL: checkStandaloneHostElf64 rejected libsinter_sbpf.so"
      return 1
    unless checkNativeModuleArm64 machStep1Module armCode armWit do
      IO.eprintln "FAIL: checkNativeModuleArm64 rejected machStep1Module"
      return 1
    unless checkStandaloneMachO64 dylib do
      IO.eprintln "FAIL: checkStandaloneMachO64 rejected libsinter_sbpf.dylib"
      return 1
    IO.FS.writeBinFile s!"{outDir}/libsinter_sbpf.so" so
    IO.FS.writeBinFile s!"{outDir}/libsinter_sbpf.dylib" dylib
    IO.FS.writeBinFile s!"{outDir}/arena1_v0.bin" (SbpfVer.buildArena1Bytes .v0)
    IO.FS.writeBinFile s!"{outDir}/arena1_v1.bin" (SbpfVer.buildArena1Bytes .v1)
    IO.FS.writeBinFile s!"{outDir}/arena1_v2.bin" (SbpfVer.buildArena1Bytes .v2)
    IO.FS.writeBinFile s!"{outDir}/arena1_v3.bin" (SbpfVer.buildArena1Bytes .v3)
    match args with
    | [_, "--emit-cert-lean", certPath] =>
      IO.FS.writeFile certPath (renderCertLean x64Code x64Wit armCode armWit)
      IO.println s!"EMITTED concrete binary certificate module {certPath}"
    | _ => pure ()
    IO.println s!"EMITTED libsinter_sbpf.so ({so.size} B, x64 code {x64Code.size} B, {x64Wit.observeTable.size} ObservePts)"
    IO.println s!"EMITTED libsinter_sbpf.dylib ({dylib.size} B, arm64 code {armCode.size} B, {armWit.observeTable.size} ObservePts)"
    return 0
  | _, _ =>
    IO.eprintln "FAIL: emitModule failed on machStep1Module"
    return 1
