/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanCursor
import Sinter.Object.Elf64Exe
import Sinter.Runtime.Allocator

set_option autoImplicit false
open Sinter.Frontend Sinter.Frontend.OleanPlugin

namespace Sinter.Object.NativePortsTest

private def checked {α : Type} (x : Except OleanDecodeError α) : IO α :=
  match x with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

def benchmark (mode : String) (paths : List String) : IO Unit := do
  let root := KName.mkSimple "main"
  let t ← IO.monoNanosNow
  let inputs ← paths.toArray.mapM fun (p : String) => do
    let bin ← IO.FS.readBinFile p
    let mut siblings := #[]
    if mode.endsWith "-parts" && (← hasCompanions p) then
      siblings := #[← IO.FS.readBinFile (p ++ ".server"), ← IO.FS.readBinFile (p ++ ".private")]
    pure ({bin,siblings} : Cursor.Input)
  let bins := inputs.toList.map (·.bin)
  let t0 ← IO.monoNanosNow
  let mut indexed := 0
  let mut decoded := 0
  let mut t1 := t0
  let env ← if mode.startsWith "eager" then do
      let mut envs := []
      for src in inputs do
        let m ← checked (match src.siblings.toList with
          | [b,c] => decodeOleanParts src.bin b c
          | _ => decodeOleanModuleData src.bin)
        indexed := indexed + m.constCount
        envs := m.kenv :: envs
      decoded := indexed
      pure (mergeKEnvs envs.reverse)
    else if mode == "graph" then do
      let c ← checked (decodeOleanCone bins [root])
      indexed := c.indexed
      decoded := c.decoded
      pure c.kenv
    else do
      let f ← checked (OleanForest.build inputs (mode != "bare"))
      t1 ← IO.monoNanosNow
      let c ← checked (pullReachableCone f [root] true)
      indexed := c.indexed
      decoded := c.decoded
      pure c.kenv
  let t2 ← IO.monoNanosNow
  unless (env.findDecl? root).isSome do throw (IO.userError "missing root")
  IO.println s!"{mode} files={paths.length} indexed={indexed} decoded={decoded} decls={env.decls.length} io_ns={t0-t} index_ns={t1-t0} pull_ns={t2-t1} total_ns={t2-t0}"


open NativePorts Sinter.Backend Sinter.Ir Sinter.Runtime Sinter.Perceus
open OleanTestBuilder

/- #tooth. A bad root is rejected even when the rest of the
ModuleData is well formed. -/
set_option maxRecDepth 16384 in
theorem tooth_corrupt_root :
    let bad := encodeOleanV4Header {smallHeader with rootObjectPtr := smallHeader.baseAddr + 96}
    (Cursor.view (bad ++ smallOlean.extract 104 smallOlean.size)).isOk = false := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem tooth_overlap :
    let xs : DebugSym.Symbols := #[("a",0,12), ("b",8,8)]
    DebugSym.validRanges xs 4096 16 = false ∧
    (DebugSym.emitMachO64Symtab xs 8192 4096 16).isNone = true := by decide +kernel

theorem tooth_bad_pointer :
    let r : OleanRegion := {bin := smallOlean,hdr := smallHeader}
    let p := smallHeader.baseAddr + 4096
    Cursor.offset r p 16 = none ∧
    (r.readCtor p "ConstantInfo").isOk = false := by decide +kernel

theorem tooth_segment :
    Darwin.alignedSegment (Darwin.base+16384) 16384 16384 = true ∧
    Darwin.alignedSegment (Darwin.base+16388) 16384 16384 = false ∧
    Darwin.alignedSegment (Darwin.base+16384) 4096 16384 = false := by decide +kernel

open AllocBuildM in
private def processCall (op : ProcessOp) (a b : VReg) : AllocBuildM VReg := do
  callI64 runtimeProcessIdx [← constI64 op.code.toUInt64,a,b]

-- Compile this client with the actual allocator, finalizer and port.
-- Its three arguments are a message, a small decimal Nat and a path.
open AllocBuildM in
private def demo := buildProc "packed_example" 1 do
  let entry ← reserveBlock [.i64]
  let good ← reserveBlock
  let bad ← reserveBlock
  enterBlock entry
  let args := entry.params[0]!
  let msg ← load64 0 args 8
  let tail ← load64 0 args 16
  let digits ← load64 0 tail 8
  let path ← load64 0 (← load64 0 tail 16) 8
  let z ← constI64 0
  let now ← processCall .nanos z z
  let n ← processCall .parseNat digits z
  let len ← processCall .length msg z
  let dec ← processCall .decimal n z
  let suffix ← processCall .decimal len z
  let both ← processCall .append msg suffix
  let ok ← processCall .writeFile path both
  endBrCond (← alu .and64 now ok) good [] bad []
  enterBlock good
  let data ← processCall .readFile path z
  let handle ← processCall .openHandle path (← constI64 1)
  let line ← processCall .getLine handle z
  let rest ← processCall .readHandle handle (← constI64 33)
  let eof ← processCall .isEof handle z
  let stat ← processCall .metadata path z
  let binary ← processCall .readBinFile path z
  let stream ← constI64 3
  let _ ← processCall .write stream data
  let _ ← processCall .writeBytes stream dec
  let result ← callI64 procAllocIdx [z, ← constI64 1]
  let hdr ← load64 0 data
  let tag ← aluI .and64 (← aluI .lshr64 hdr 32) 65535
  let valid ← cmp .eq tag (← constI64 byteArrayTag.toUInt64)
  let bytes ← load64 0 binary 8
  let valid ← alu .and64 valid (← cmp .eq bytes (← load64 0 stat 24))
  let valid ← alu .and64 valid (← cmp .eq eof (← constI64 3))
  let read ← alu .add64 (← load64 0 line 8) (← load64 0 rest 8)
  let valid ← alu .and64 valid (← cmp .eq read bytes)
  store64 0 result (← sel valid (← constI64 1) (← constI64 3)) 8
  for val in [args,dec,suffix,both,data,handle,line,rest,stat,binary] do
    let _ ← callI64 procDropLazyIdx [val]
  endRet result
  enterBlock bad
  endTrap 7

open AllocBuildM in
private def dynamicPort := buildProc "dynamic" 1 do
  let entry ← reserveBlock [.i64]
  enterBlock entry
  let arg := entry.params[0]!
  endRet (← callI64 runtimeProcessIdx [arg,arg,arg])

#guard
  let port := runtimeProcessIdx.toNat
  let m : SinterModule := {funcs := #[demo], entryFunc := 0}
  let dynamic := {m with funcs := #[dynamicPort]}
  let full := X64Asm.linuxPort
  full.isSome && X64Asm.slicePort 0x3fffffff == full &&
    (X64Asm.linuxPortFor m port true).any (fun code => full.any (code.length < ·.length)) &&
    (Opt.RuntimeSlice.processSelectors dynamic port false).isNone &&
    X64Asm.linuxPortFor dynamic port false == full

def sampleLinux : Option (ByteArray × DebugSym.Symbols) := do
  let port ← X64Asm.linuxPort
  let m : SinterModule := {funcs := processRuntime.push demo, entryFunc := processRuntime.size.toUInt16}
  if wf : checkModuleWf m = true then
    let (code,w) ← X64.emitProcessX64 m wf port
    let pos := fun (i : UInt16) => w.funcs[i.toNat]!.entryOff
    let cfg : Elf64Exe.Launch := {
      arity := 1, output := .io false, entry := pos m.entryFunc,
      drop := pos procDropLazyIdx, drain := pos procDrainDropsIdx, add := 0, mul := 0,
      process := some ⟨pos runtimeProcessIdx,pos ArrayLayout.alloc,pos ArrayLayout.prepare,pos procAllocIdx⟩ }
    let names : DebugSym.Symbols := m.funcs.mapIdx fun i f =>
      let off := w.funcs[i]!.entryOff
      let next := ((w.funcs[i+1]?).map (·.entryOff)).getD code.size
      (f.name,off.toUInt64,(next-off).toUInt64)
    let image ← Elf64Exe.writeWithSymbols cfg code names
    let stub ← X64Asm.start cfg
    let expected := names.map fun (n,o,l) => (n,o + (Elf64Exe.base+Elf64Exe.codeOff).toUInt64,l)
    return (image,expected.push ("_start",(Elf64Exe.base+Elf64Exe.startOff).toUInt64,stub.size.toUInt64))
  else failure

private def expect (p : Bool) (msg : String) : IO Unit := do
  unless p do throw (IO.userError msg)

private def run (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output {cmd,args}
  expect (out.exitCode == 0) s!"{cmd} exited {out.exitCode} {out.stderr}"
  return out.stdout

private def hex (n : UInt64) : String :=
  let digits := (String.ofList (Nat.toDigits 16 n.toNat)).toLower
  String.ofList (List.replicate (16 - digits.length) '0') ++ digits

-- A genuine TheoremVal with a deliberately invalid proof pointer.
private def unreadableProof : ByteArray :=
  let b : Buf := {}
  let (nm,b) := b.emitNameStr 1 "proof"
  let (ty,b) := b.emitCtor 3 [1] (List.replicate 8 0)
  let (cv,b) := b.emitCtor 0 [nm,1,ty]
  let (tv,b) := b.emitCtor 0 [cv,0,1]
  let (ci,b) := b.emitCtor 2 [tv]
  let (empty,b) := b.emitArray []
  let (names,b) := b.emitArray [nm]
  let (infos,b) := b.emitArray [ci]
  let (root,b) := b.emitCtor 0 [empty,names,infos,empty,empty,1,1] (List.replicate 8 0)
  b.finalize root

private def testCursor : IO Unit := do
  let forest ← checked (OleanForest.ofBuffers #[samplePluginOleanV4])
  let env ← checked (pullReachableKEnv forest [.mkStr2 "Mach" "bump"])
  let ref ← checked (decodeOleanToKEnv samplePluginOleanV4)
  expect (decide (env = ref)) "different environment"
  let f ← checked (OleanForest.ofBuffers #[unreadableProof])
  let result ← checked (pullReachableKEnv f [.mkSimple "proof"])
  expect (!(decodeOleanToKEnv unreadableProof).isOk) "proof control"
  let [.axiomDecl _ [] (.sort .zero)] := result.decls | throw (IO.userError "proof signature")
  let cone ← checked (pullReachableCone f [.mkSimple "proof"] true)
  expect (cone.operational.erasedTheorems == [.mkSimple "proof"]) "lost theorem provenance"
  let carrier := {f with edges := f.edges.insert (.mkSimple "slow") [.mkSimple "proof"]
                         witnesses := f.witnesses.insert (.mkSimple "slow") [.mkSimple "proof"]}
  expect (!(pullReachableCone carrier [.mkSimple "slow",.mkSimple "proof"] true).isOk)
    "an active rewrite must read the proof, even after a signature hit"
  let f ← checked (OleanForest.ofBuffers #[sampleFullOleanV4] true)
  let env ← checked (pullReachableKEnv f [.mkSimple "slowBump",.mkSimple "extAdd",.mkSimple "Token"])
  let some (.defn _ _ _ _ (some sym)) := env.findDecl? (.mkSimple "extAdd")
    | throw (IO.userError "missing extern")
  expect (sym == "lean_nat_add" && (env.findRec? (.mkStr2 "Token" "rec")).isSome) "extension or block"
  let [rule] := f.files.toList.flatMap (·.candidates) | throw (IO.userError "missing rule")
  let accepted ← checked (f.matchesSignature env rule)
  expect (!accepted && env.csimpRules.isEmpty && (env.findDecl? rule.proofThm).isSome) "unchecked rule"
  for (bin,name) in [(outOfWindowPtrOlean,"oob"),(twoCycleExprOlean,"cyc"),(unalignedPtrOlean,"unaligned")] do
    let f ← checked (OleanForest.ofBuffers #[bin])
    expect (pullReachableKEnv f []).isOk "unreachable value"
    expect (!(pullReachableKEnv f [.mkSimple name]).isOk) "malformed value"

def verify (dir : String) : IO Unit := do
  testCursor
  let output := dir ++ "/packed"
  let path := dir ++ "/message"
  let some (img,expected) := sampleLinux | throw (IO.userError "Linux image")
  IO.FS.writeBinFile output img
  IO.setAccessRights output {user := {read := true,write := true,execution := true}}
  let syms ← run "nm" #["-S",output]
  let rows := syms.splitOn "\n"
  expect (rows.length == expected.size+1) "symbol count"
  for (name,addr,size) in expected do
    expect (rows.contains s!"{hex addr} {hex size} T {name}") s!"symbol mismatch {name}"
  let elf ← run "readelf" #["-Ws",output]
  let dis ← run "objdump" #["-d",output]
  expect (elf.contains "packed_example" && dis.contains "<mach_process>:" &&
    dis.contains "<_start>:" && !dis.contains "(bad)") "ELF inspection"
  let result ← run output #["héλ🙂","00123",path]
  expect (result == "héλ🙂4123" && (← IO.FS.readFile path) == "héλ🙂4") s!"process result {result}"
  for msg in ["", "line\nnext", String.ofList (List.replicate 8193 'a')] do
    let out ← run output #[msg,"000",path]
    expect (out == msg ++ toString msg.length ++ "0") "line, empty or growing file"
  let ret := (X64.encRet ++ X64.encRet).write (CodeBuf.empty 2)
  -- A folded private entry may point back across a different procedure.
  let m : SinterModule := { funcs := #[{demo with name := "internal"}, {demo with name := "api"},
                                     {demo with name := "alias"}], entryFunc := 1 }
  let syms := DebugSym.procedures m #[0,1,0] ret.size
  expect (syms == #[("internal",0,1),("api",1,1),("alias",0,1)]) "folded procedure extents"
  expect (!DebugSym.validRanges #[("a",0,1),("b",0,2)] 0 2) "unequal aliases"
  let some so := DebugSym.hostElf [⟨"api",1,1⟩] ret.bytes syms
    | throw (IO.userError "shared object symbols")
  IO.FS.writeBinFile (dir ++ "/host.so") so
  let nm ← run "nm" #["-S",dir ++ "/host.so"]
  expect (nm.contains " T api" && nm.contains " T internal" && nm.contains " T alias") "host ELF symbols"
  IO.println s!"ELF bytes={img.size} symbols={expected.size} output={result}"
  let code := (Arm64.encMovImm64 0 42 ++ Encoding.word Arm64.encRet).write (CodeBuf.empty 8)
  let some mach := writeStandaloneMachO64Exe code.bytes #[("_answer",0,8)]
    | throw (IO.userError "Mach-O image")
  expect (!Darwin.check (mach.set! 296 1)) "unaligned __DATA"
  expect (!Darwin.check (mach.set! 804 1)) "signature extent"
  let some dylib := DebugSym.hostMach "host.dylib" [⟨"api",0⟩] code.bytes #[("_internal",4,4)]
    | throw (IO.userError "dylib symbols")
  expect (MachO64Host.checkStandaloneMachO64Direct dylib) "host Mach-O"
  IO.FS.writeBinFile (dir ++ "/host.dylib") dylib
  IO.FS.writeBinFile (dir ++ "/answer") mach
  IO.println s!"Mach-O bytes={mach.size} slots={Darwin.slots (DebugSym.u32 mach 800)}"
end Sinter.Object.NativePortsTest
