/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Runtime.IncineratorLaws
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host

set_option autoImplicit false
namespace Sinter.Bootstrap.IncineratorBench
open Sinter.Runtime Sinter.Ir AllocBuildM

/-- Postorder, with exactly n nodes. A leaf can use the short layout.
    The final raw word contains the subtree size. Return the sole root. -/
def tree : SinterFunc :=
  buildProc "bench_tree" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let test ← reserveBlock
    let leaf ← reserveBlock
    let branch ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let n := entry.params[0]!
    let compact := entry.params[1]!
    let one ← constI64 1
    endBrCond n test [] done []
    enterBlock test
    let prev ← aluI .sub64 n 1
    endBrCond (← alu .and64 compact (← cmp .eq n one)) leaf [] branch []
    enterBlock leaf
    let p ← callI64 procAllocIdx [one,← constI64 256]
    store64 0 p n 8
    endRet (← callI64 procPromoteSharedIdx [p])
    enterBlock branch
    obs 201
    let self := runtimeFuncs.size.toUInt16
    let left ← callI64 self [← aluI .lshr64 prev 1,compact]
    let right ← callI64 self [← aluI .lshr64 n 1,compact]
    let q ← callI64 procAllocIdx [one,← constI64 258]
    store64 0 q left 8
    store64 0 q right 16
    store64 0 q n 24
    endRet (← callI64 procPromoteSharedIdx [q])
    enterBlock done
    endRet one

/-- A unary tree needs just one pointer. Also exercise the same loop
    at stride 128, touching both ends of every cell. -/
def chain (wide : Bool) : SinterFunc :=
  buildProc (if wide then "bench_wide" else "bench_chain") 1 do
    let entry ← reserveBlock [.i64]
    let loop ← reserveBlock [.i64,.i64]
    let body ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let one ← constI64 1
    let layout ← constI64 (if wide then 3585 else 1)
    endBr loop [entry.params[0]!,one]
    enterBlock loop
    obs 202
    let n := loop.params[0]!
    let prev := loop.params[1]!
    endBrCond n body [] done []
    enterBlock body
    let p ← callI64 procAllocIdx [one,layout]
    store64 0 p prev 8
    if wide then store64 0 p n 120
    let head ← callI64 procPromoteSharedIdx [p]
    endBr loop [← aluI .sub64 n 1,head]
    enterBlock done
    endRet prev

/-- Doubly linked ring of n>0 nodes. The raw word deliberately holds
    an address. Following that word retains the dead component. -/
def ring : SinterFunc :=
  buildProc "bench_ring" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let loop ← reserveBlock [.i64,.i64]
    let body ← reserveBlock
    let close ← reserveBlock
    enterBlock entry
    let one ← constI64 1
    let layout ← constI64 258
    let raw := entry.params[1]!
    let root ← callI64 procAllocIdx [one,layout]
    store64 0 root raw 24
    endBr loop [entry.params[0]!,root]
    enterBlock loop
    obs 203
    let left := loop.params[0]!
    let prev := loop.params[1]!
    endBrCond (← cmp .ugt left one) body [] close []
    enterBlock body
    let p ← callI64 procAllocIdx [one,layout]
    store64 0 p prev 8
    store64 0 p raw 24
    store64 0 prev p 16
    let _ ← callI64 procPromoteSharedIdx [prev]
    endBr loop [← aluI .sub64 left 1,p]
    enterBlock close
    store64 0 prev root 16
    store64 0 root prev 8
    let _ ← callI64 procPromoteSharedIdx [prev]
    endRet root

/-- One mutator's sequence of real barrier calls, runnable on another
    OS thread while the collector budget loop is marking. -/
def writes : SinterFunc :=
  buildProc "bench_writes" 4 do
    let entry ← reserveBlock [.i64,.i64,.i64,.i64]
    let loop ← reserveBlock [.i64]
    let body ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    endBr loop [entry.params[3]!]
    enterBlock loop
    obs 204
    let i := loop.params[0]!
    endBrCond i body [] done []
    enterBlock body
    let value ← sel (← aluI .and64 i 1) entry.params[1]! entry.params[2]!
    let _ ← callI64 procBarrierIdx [entry.params[0]!,value]
    endBr loop [← aluI .sub64 i 1]
    enterBlock done
    endRet i

/-- A single-domain epoch without explicit roots. -/
def collect : SinterFunc :=
  buildProc "bench_collect" 0 do
    let entry ← reserveBlock
    let loop ← reserveBlock
    let done ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let one ← constI64 1
    let budget ← constI64 4096
    endBr loop []
    enterBlock loop
    obs 205
    let phase ← callI64 procTickIdx [z,one,← load64 0 z offEpoch,budget]
    endBrCond phase loop [] done []
    enterBlock done
    endRet (← load64 0 z offFreeSegPool)

def benchModule : SinterModule :=
  { funcs := runtimeFuncs ++ #[tree,chain false,chain true,ring,writes,collect], entryFunc := 0 }

end Sinter.Bootstrap.IncineratorBench

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object.Elf64Host Sinter.Bootstrap.IncineratorBench

def main (args : List String) : IO UInt32 := do
  let m := benchModule
  for f in m.funcs do
    unless checkFuncWf m.funcs f do throw (IO.userError s!"invalid SSA in {f.name}")
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  unless checkNativeModuleX64 m code w do
    let mut layout : NativeLayout := {}
    for i in [:m.funcs.size] do
      let f := m.funcs[i]!
      unless checkAllocNonAliasing f w.funcs[i]!.alloc 10 12 do
        throw (IO.userError s!"invalid register assignment in {f.name}")
      let some next := layoutX64Step m w layout i
        | throw (IO.userError s!"invalid code layout in {f.name}")
      layout := next
    throw (IO.userError "native certificate mismatch")
  let exports : List ElfExport := (List.range m.funcs.size).map fun i =>
    let off := w.funcs[i]!.entryOff
    let stop := if i+1 < m.funcs.size then w.funcs[i+1]!.entryOff else code.size
    { name := m.funcs[i]!.name, codeOff := off, size := stop-off }
  let elf := writeHostElf64So exports code
  unless checkStandaloneHostElf64 elf do throw (IO.userError "invalid standalone ELF")
  IO.FS.writeBinFile (args.headD "libincinbench.so") elf
  IO.println s!"x86-64 verified {m.funcs.size} functions, {code.size} bytes"
  return 0
