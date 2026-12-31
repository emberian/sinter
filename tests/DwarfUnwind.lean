/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Exe
import Sinter.Runtime.ProcBuilder
import Sinter.Cert.CheckNative

/-! Run with an optional output path to retain the recursive Linux
fixture. It has two non-tail calls, two exits and live callee saves. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Runtime.AllocBuildM
open Sinter.Object Sinter.Object.Elf64Exe

private def tree := buildProc "Dwarf.tree" 1 do
  let entry ← reserveBlock [.i64]
  let leaf ← reserveBlock
  let node ← reserveBlock [.i64]
  enterBlock entry
  let n := entry.params.head!
  endBrCond (← cmp .eq n (← constI64 0)) leaf [] node [n]
  enterBlock leaf
  endRet (← constI64 1)
  enterBlock node
  let k ← aluI .sub64 node.params.head! 1
  let a ← callI64 0 [k]
  let b ← callI64 0 [k]
  endRet (← alu .add64 a b)

private def root := buildProc "Dwarf.root" 0 do
  enterBlock (← reserveBlock)
  let n ← callI64 0 [← constI64 25]
  endRet (← aluI .add64 n 1)

private def cleanup := buildProc "Dwarf.cleanup" 0 do
  enterBlock (← reserveBlock)
  endRet (← constI64 1)

private def require (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

private def corrupt (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

open DwarfUnwind in
private def checkTables : IO Unit := do
  let a : Procedure := ⟨0x401000,16,⟨#[]⟩⟩
  let b := {a with pc := a.pc+16}
  let ps := #[a,b]
  let va := 0x402000
  let some t := DwarfUnwind.emit va ps | throw (IO.userError "adjacent procedures")
  require ((DwarfUnwind.emit va #[b,a]).isNone && (DwarfUnwind.emit va #[a,a]).isNone &&
    (DwarfUnwind.emit va #[a,{b with pc := b.pc-1}]).isNone &&
    (DwarfUnwind.emit va #[{a with size := 0}]).isNone &&
    (DwarfUnwind.emit (va+1) ps).isNone &&
    (DwarfUnwind.emit (2^34) ps).isNone) "accepted malformed ranges"
  for i in [0,4,8,12,16,20,24] do
    require (!valid va ps {t with header := corrupt t.header i}) "corrupt search entry"
  for i in [8,24,28,32,36,40,41,47,t.frames.size-1] do
    require (!valid va ps {t with frames := corrupt t.frames i}) "corrupt frame record"

-- A tag test admits an early return when block 1 precedes block 2.
-- Force a real RBP frame and keep the argument in RSI, so reversing
-- these successors exercises the placement guard on the delayed setup.
private def tagged := buildProc "Dwarf.tagged" 1 do
  let entry ← reserveBlock [.i64]
  let leaf ← reserveBlock
  let node ← reserveBlock
  enterBlock entry
  let n := entry.params.head!
  endBrCond (← aluI .and64 n 1) leaf [] node []
  enterBlock leaf
  endRet (← constI64 1)
  enterBlock node
  endRet (← aluI .add64 n 2)

private def checkPlacement : IO Unit := do
  for (ids,delayed) in [(#[0,1,2],true),(#[0,2,1],false)] do
    let fn := {tagged with nativeOrder := ids}
    let m : SinterModule := {funcs := #[fn], entryFunc := 0}
    let some d := decodeNative fn | throw (IO.userError "tagged decoder")
    let a := allocateDecl fn d true
    let param := (entryFormals fn).head!
    let a := {a with numSpills := 1, locs := a.locs.set! param.toNat (.physGpr 4)}
    let some t := plannedTemplate true m fn d a | throw (IO.userError "tagged template")
    require ((t.blocks[0]! == (heapEntry 1).length) == delayed &&
      decide (t.blocks[1]! < t.blocks[2]!) == delayed) "wrong setup placement"
    let xs := DebugSym.procedures m #[0] t.buf.size
    let some (ps,_) := DwarfUnwind.layout m ⟨#[t.witness],#[]⟩ t.buf.bytes xs true false 0x401000 {} 0
      | throw (IO.userError "placed CFI")
    require (ps.size == 1 && ps[0]!.cfi.data.toList.contains 0x86 &&
      (DwarfUnwind.emit 0x402000 ps).isSome) "missing RBP frame"
  IO.println "PASS regular and delayed frame placement"

-- GNU strip rewrites the program header table at offset 64. If the table
-- overlaps .text, it can move the stub without moving the entry address.
private def checkStrip (img : ByteArray) (limit : Nat) : IO Unit := do
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do return
  IO.FS.withTempDir fun dir => do
    let exe := dir / "tree"
    let stripped := dir / "tree.stripped"
    IO.FS.writeBinFile exe img
    IO.setAccessRights exe {user := {read := true,write := true,execution := true}}
    let _ ← IO.Process.run {cmd := "strip", args := #["--strip-all","-o",stripped.toString,exe.toString]}
    let copy ← IO.FS.readBinFile stripped
    require (copy.size < img.size && DebugSym.u64 copy 24 == base + startOff &&
      copy.extract startOff limit == img.extract startOff limit) "strip changed launch or payload"
    for path in [exe,stripped] do
      let out ← IO.Process.run {cmd := path.toString}
      require (out == "16777216\n") s!"unexpected result from {path}: {out}"
    IO.println "PASS original and stripped recursive ELF"

def main (args : List String) : IO Unit := do
  checkTables
  checkPlacement
  require (probeOffsets 4088 == [] && probeOffsets 4096 == [4096] &&
    probeOffsets 8200 == [4096,8192,8200]) "probe spacing"
  let large := {linearScanAlloc cleanup 10 with numSpills := 1024}
  let (_,saves,_,bytes) := (replayFrame cleanup large false).2
  let setup := encPush rbp ++ encMov64rr rbp rsp ++ saves.encode encPush ++ encLoad64Disp rax rsp (-4096) ++
    encLoad64Disp rax rsp (-8192) ++ encLoad64Disp rax rsp (-(bytes : Int)) ++
    encGrp1Imm true 5 rsp bytes
  require (bytes > 8192 && (emitPrologue cleanup large).view.take setup.length == setup.view)
    "large procedure skipped a probe"
  let m : SinterModule := {funcs := #[tree,root,cleanup], entryFunc := 1}
  let some (code,w) := emitModuleX64 m | throw (IO.userError "recursive emission")
  require (Sinter.Cert.checkNativeModuleX64 m code w) "native replay"
  let pos := fun (i : Nat) => w.funcs[i]!.entryOff
  let cfg : Launch := ⟨0,.scalar,pos 1,pos 2,pos 2,pos 2,pos 2,none,false⟩
  let xs := DebugSym.procedures m (w.funcs.map (·.entryOff)) code.size
  let src : DebugSym.Sources := [("Dwarf.tree",("tests/DwarfUnwind.lean",12)),
    ("Dwarf.root",("tests/DwarfUnwind.lean",27)),("Dwarf.cleanup",("tests/DwarfUnwind.lean",32))]
    |>.foldl (fun (m : DebugSym.Sources) (n,l) => m.insert n l) {}
  let some img := writeWithDebug cfg code xs m w false src | throw (IO.userError "ELF layout")
  let ph := DebugSym.u64 img 32
  require (DebugSym.u32 img (ph+168) == gnuEhFrame.toNat &&
    img.extract codeOff (codeOff+code.size) == code) "program header or code changed"
  checkStrip img (codeOff+code.size)
  if let path :: _ := args then IO.FS.writeBinFile path img
  if let _ :: probe :: _ := args then
    IO.FS.writeBinFile probe ((encStackAlloc bytes).write .empty).bytes
  IO.println s!"PASS recursive ELF with {xs.size} procedures and {bytes} byte probe fixture"
