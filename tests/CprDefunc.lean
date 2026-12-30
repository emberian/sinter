-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator
import Sinter.Backend.RuntimeCache
import Sinter.Cert.CheckNative

open Sinter.Frontend Sinter.Ir Sinter.Perceus Sinter.Runtime

-- Two simultaneously live results, the second overwriting the first
-- result's scratch. Both payloads contain high-bit raw words.
private def pair : AnfFunDecl := {
  name := "pair", params := [(0,.owned)]
  body := .letVal 1 (.ctorBox 0 [.var 0,.var 0]) (.ret (.var 1))
  layout := {wide := [0], rawCounts := [(1,2)]} }

private def nested : AnfFunDecl := {
  name := "nested", params := []
  body := .letVal 0 (.directCall 1 [.scalar 0x8000000000000005]) <|
    .letVal 1 (.directCall 1 [.scalar 9]) <|
    .letVal 2 (.projField 1 1) <|
    .cases 0 [.mk 0 false [3,4] <|
      .letVal 5 (.prim .add (.var 2) (.var 4)) (.ret (.var 5))] none
  layout := {wide := [2,3,4,5], rawReads := [2,3,4], wideResult := true} }

-- One edge stores an owned reference twice and returns just one copy.
-- The other discards the object and leaves a pending drop.
private def choice : AnfFunDecl := {
  name := "choice", params := [(0,.owned),(1,.owned)]
  body := .ifScalar (.var 0)
    (.letVal 2 (.ctorBox 1 [.var 1,.var 1]) (.ret (.var 2)))
    (.ret (.scalar 0)) }

private def choose : AnfFunDecl := {
  name := "choose", params := [(0,.owned)]
  body := .letVal 5 (.ctorBox 0 [.var 0]) <|
    .letVal 1 (.ctorBox 0 [.var 5]) <|
    .letVal 2 (.directCall 1 [.var 0,.var 1]) <|
    .cases 2 [.mk 0 true [] (.ret (.scalar 42)),
      .mk 1 false [3,4] (.ret (.var 4))] none }

private def clos : AnfModule :=
  let k : AnfFunDecl := {
    name := "add", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2))}
  let run : AnfFunDecl := {
    name := "run", params := [(0,.owned)]
    body := .letVal 1 (.applyN (.var 0) [.scalar 2]) (.ret (.var 1))}
  let entry : AnfFunDecl := {
    name := "root", params := []
    body := .letVal 0 (.mkPap 1 2 [.scalar 40]) (.tailCall 2 [.var 0])}
  ⟨[entry,k,run],0⟩

-- The same physical word is an owned field in one arm and unscanned
-- in another. The last arm fills the entire result area.
private def four : AnfModule :=
  let reply : AnfFunDecl := {
    name := "reply", params := [(0,.owned)]
    body := .cases 0 [
      .mk 0 true [] (.ret (.scalar 0)),
      .mk 1 true [] (.letVal 1 (.ctorBox 1 [.var 0]) (.ret (.var 1))),
      .mk 2 true [] (.letVal 2 (.ctorBox 2 [.scalar 1280]) (.ret (.var 2))),
      .mk 3 true [] (.letVal 3 (.ctorBox 3 [.scalar 5,.scalar 6,.scalar 7,.scalar 8,
        .scalar 0x8000000000000009]) (.ret (.var 3)))] none
    layout := {rawCounts := [(2,1),(3,5)]} }
  let use : AnfFunDecl := {
    name := "use", params := [(0,.owned)]
    body := .letVal 1 (.directCall 1 [.var 0]) <|
      .cases 1 [.mk 0 true [] (.ret (.scalar 42)),
        .mk 1 false [2] (.ret (.var 2)), .mk 2 false [3] (.ret (.var 3)),
        .mk 3 false [4,5,6,7,8] (.ret (.var 8))] none
    layout := {wide := [3,4,5,6,7,8], rawReads := [3,4,5,6,7,8], wideResult := true} }
  ⟨[use,reply],0⟩

private def indirect (escaped : Bool) : AnfModule :=
  let entry : AnfFunDecl := {
    name := "root", params := []
    body := .letVal 0 (.mkPap 1 2 [.scalar 40]) <|
      .letVal 1 (.ctorBox 1 [.var 0]) <|
      .letVal 2 (.directCall 2 [.var 1]) <|
      if escaped then .ret (.var 1) else .ret (.var 2) }
  let run : AnfFunDecl := {
    name := "run", params := [(0,.owned)]
    body := .cases 0 [.mk 1 false [1] <|
      .letVal 2 (.applyN (.var 1) [.scalar 1]) <|
      .letVal 3 (.prim .add (.var 2) (.scalar 1)) (.ret (.var 3))] none }
  ⟨[entry,clos.funcs[1]!,run],0⟩

-- Moving both fields into a residual arity-two closure should detach
-- the parent. Borrowing across the call loses that reuse opportunity.
private def reuse : AnfModule :=
  let entry : AnfFunDecl := {
    name := "entry", params := [(0,.owned)]
    body := .letVal 1 (.ctorBox 7 [.var 0,.scalar 1]) (.tailCall 1 [.var 1]) }
  let run : AnfFunDecl := {
    name := "run", params := [(0,.owned)]
    body := .cases 0 [.mk 7 false [1,2] <|
      .letVal 3 (.mkPap 2 4 [.var 1,.var 2]) <|
      .letVal 4 (.applyN (.var 3) [.scalar 1,.scalar 0]) (.ret (.var 4))] none }
  let k : AnfFunDecl := {
    name := "invoke", params := [(0,.owned),(1,.owned),(2,.owned),(3,.owned)]
    body := .letVal 4 (.prim .add (.var 0) (.var 1)) <|
      .letVal 5 (.prim .add (.var 4) (.var 2)) (.ret (.var 5)) }
  ⟨[entry,run,k],0⟩

private def compile (m : AnfModule) : SinterModule :=
  let rc := perceusCompileModule (inferBorrowsModule (CprUnbox.run m)) (eraseScalarRc := true)
  lowerAnfToSinterModule rc runtimeFuncs 512 Scalar.fuse Tmc.eligible

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

-- Compile a real worker/wrapper through the heap ABI, with the complete
-- runtime prefix. Require both relocated images to pass native replay.
open Sinter.Backend Sinter.Cert in
private def checkTemplates : IO Unit := do
  let anf := inferBorrowsModule (CprUnbox.run ⟨[nested,pair],0⟩)
  let heap : HeapProgram := ⟨_, .anf anf⟩
  let n := runtimeFuncs.size
  check (heap.ir.funcs.size == n + 3) "missing template product worker"
  let some p := Sinter.Opt.pruneUnreachableRuntime n (List.range n) heap.ir
    | throw (IO.userError "link CPR runtime")
  let some users := prepareSuffix heap.ir p | throw (IO.userError "decode CPR suffix")
  let some x := runtimeCache.x64 p true | throw (IO.userError "x64 CPR template")
  let some a := runtimeCache.arm p true | throw (IO.userError "Arm64 CPR template")
  let some (xb,xw) := X64.prepareSpliced (.inr heap) users x | throw (IO.userError "x64 CPR splice")
  let some (ab,aw) := Arm64.prepareSpliced (.inr heap) users a | throw (IO.userError "Arm64 CPR splice")
  let some (xf,_) := X64.emitHeapX64 heap | throw (IO.userError "x64 CPR fresh")
  let some (af,_) := Arm64.emitHeapArm64 heap | throw (IO.userError "Arm64 CPR fresh")
  check (xf.data == xb.data && checkHeapX64 heap xb xw) "x64 CPR bytes or replay"
  check (af.data == ab.data && checkHeapArm64 heap ab aw) "Arm64 CPR bytes or replay"
  IO.println s!"CPR images and certificates passed (x64 {xb.size} B, Arm64 {ab.size} B)"

def main : IO Unit := do
  checkTemplates
  let views := mkFreshHeapArenas 4096 128
  let m := compile ⟨[nested,pair],0⟩
  check (checkModuleWf m && m.funcs.size == runtimeFuncs.size + 3) "missing product worker"
  let some (.returned n mem _) := evalModule 5000 m [] views | throw (IO.userError "nested")
  check (n == 0x800000000000000e && mem[0]!.readMasked .w64 true 0 offAllocCount == 0)
    "nested raw product"
  let wrapper := {m with entryFunc := (runtimeFuncs.size+1).toUInt16}
  let some (.returned p mem _) := evalModule 5000 wrapper [0xffffffffffffffff] views
    | throw (IO.userError "wrapper")
  check (mem[0]!.readMasked .w64 true p 16 == 0xffffffffffffffff &&
    mem[0]!.readMasked .w64 true 0 offAllocCount == 1) "boxed external product"
  let m := compile ⟨[choose,choice],0⟩
  check (checkModuleWf m && m.funcs.size == runtimeFuncs.size + 3) "missing sum worker"
  let some (.returned obj mem _) := evalModule 5000 m [tagScalar 1] views
    | throw (IO.userError "duplicate")
  check (mem[0]!.readMasked .w64 true 0 offAllocCount == 2 &&
    mem[0]!.readMasked .w32 true obj 0 == 1) "owned duplicate"
  let some (.returned unit mem _) := evalModule 5000 m [tagScalar 0] views
    | throw (IO.userError "none")
  check (unit == tagScalar 42 && mem[0]!.readMasked .w64 true 0 offWorkHead == 1) "discard"
  let some (.returned _ mem _) := evalModule 5000 m [tagScalar 1] mem
    | throw (IO.userError "pending")
  let some (.returned steps _ _) := evalModule 5000 allocatorModule [20] mem
    | throw (IO.userError "drain")
  check (steps == 1) "scratch clobbered pending drop"
  let sum := compile four
  check (checkModuleWf sum && sum.funcs.size == runtimeFuncs.size + 3) "missing four-arm worker"
  let results : List UInt64 := [42,1,1280,0x8000000000000009]
  for (expected,i) in results.zipIdx do
    let some (.returned v mem _) := evalModule 5000 sum [tagScalar i.toUInt64] views
      | throw (IO.userError "four arms")
    check (v == expected && mem[0]!.readMasked .w64 true 0 offAllocCount == 0) s!"arm {i}"
  check (match evalModule 5000 sum [tagScalar 3] (mkFreshHeapArenas 4096 32) with
    | some (.trapped 12 ..) => true | _ => false) "short work view"
  let opt := Defunc.run clos [0]
  check (!LowerM.modHasApplyN opt && evalPureModule 40 opt [] == some (.scalar 42)) "closed PAP"
  check (LowerM.modHasApplyN (Defunc.run clos [0,2])) "open PAP"
  let record := Defunc.run (indirect false) [0]
  check (!LowerM.modHasApplyN record && evalPureModule 40 record [] == some (.scalar 42))
    "closure field and non-tail apply"
  check (LowerM.modHasApplyN (Defunc.run (indirect true) [0])) "exported closure field"
  let some converted := Defunc.prepare? reuse [0] 512 | throw (IO.userError "arity two")
  let owned := inferBorrowsModule converted true
  let ir := lowerAnfToSinterModule (perceusCompileModule owned true) runtimeFuncs
  let some (.returned value mem _) := evalModule 5000 ir [tagScalar 40] views
    | throw (IO.userError "closure reuse")
  check (checkModuleWf ir && value == tagScalar 42 && !LowerM.modHasApplyN converted &&
    mem[0]!.readMasked .w64 true 0 offAllocCount == 1 &&
    mem[0]!.readMasked .w64 true 0 offReuseCount > 0) "closure carrier was borrowed"
  IO.println "CPR and closure checks passed"
