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
  body := .letVal 1 (.ctorBox 0 [.var 0,.var 0]) (.ret (.var 1)) (.scannedPtr 2)
  signature := .words [0] }

private def nested : AnfFunDecl := {
  name := "nested", params := []
  body := .letVal 0 (.directCall 1 [.scalar 0x8000000000000005]) <|
    .letVal 1 (.directCall 1 [.scalar 9]) <|
    .letVal 2 (.projField 1 1) (
    .cases 0 [.mk 0 false [3,4] <|
      .letVal 5 (.prim .add (.var 2) (.var 4)) (.ret (.var 5)) (.rawWord 64)] none) (.rawWord 64)
  signature := {result := .rawWord 64, slots := [(3,.rawWord 64,true),(4,.rawWord 64,true)]} }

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
      .mk 2 true [] (.letVal 2 (.ctorBox 2 [.scalar 1280]) (.ret (.var 2)) (.scannedPtr 1)),
      .mk 3 true [] (.letVal 3 (.ctorBox 3 [.scalar 5,.scalar 6,.scalar 7,.scalar 8,
        .scalar 0x8000000000000009]) (.ret (.var 3)) (.scannedPtr 5))] none }
  let use : AnfFunDecl := {
    name := "use", params := [(0,.owned)]
    body := .letVal 1 (.directCall 1 [.var 0]) <|
      .cases 1 [.mk 0 true [] (.ret (.scalar 42)),
        .mk 1 false [2] (.ret (.var 2)), .mk 2 false [3] (.ret (.var 3)),
        .mk 3 false [4,5,6,7,8] (.ret (.var 8))] none
    signature := {result := .rawWord 64, slots := [3,4,5,6,7,8].map (·,.rawWord 64,true)} }
  ⟨[use,reply],0⟩

-- Product primary becomes payload lane zero on the tagged forwarding edge.
private def forwarded : AnfModule :=
  let producer : AnfFunDecl := {
    name := "product", params := []
    body := .letVal 0 (.ctorBox 7 [.scalar 0x800000000000000b]) (.ret (.var 0)) (.scannedPtr 1) }
  let relay : AnfFunDecl := {
    name := "relay", params := [(0,.owned)]
    body := .ifScalar (.var 0) (.tailCall 2 []) (.ret (.scalar 0)) }
  let caller : AnfFunDecl := {
    name := "caller", params := [(0,.owned)]
    body := .letVal 1 (.directCall 1 [.var 0]) <|
      .cases 1 [.mk 0 true [] (.ret (.scalar 12)), .mk 7 false [2] (.ret (.var 2))] none
    signature := {slots := [(2,.rawWord 64,true)], result := .rawWord 64} }
  ⟨[caller,relay,producer],0⟩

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
  let workers := (CprUnbox.lower? (CprUnbox.run m)).getD m
  let rc := perceusCompileModule (inferBorrowsModule workers) (eraseScalarRc := true)
  lowerAnfToSinterModule rc runtimeFuncs 512 Scalar.fuse Tmc.eligible

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

-- A growing edge must allocate stack arguments. The next call may reuse
-- them in place. Rotate a raw word between the two ends of that area.
private def stackArgs (n : Nat) : AnfModule :=
  let ps := List.range n
  let params := ps.map (·,BorrowMode.owned)
  let shape := FieldLayout.words (ps.drop 5) true
  let xs := ps.map fun i => AnfAtom.scalar (0x8000000000000000 + i.toUInt64)
  let order := (ps.take 5) ++ (ps.drop 5).reverse
  ⟨[{name := "grow", params := [], body := .tailCall 1 xs, signature := .words [] true},
    {name := "reverse", params, body := .tailCall 2 (order.map AnfAtom.var), signature := shape},
    {name := "sixth", params, body := .ret (.var 5), signature := shape}], 0⟩

private def checkCalls : IO Unit := do
  let views := mkFreshHeapArenas 4096 128
  for n in [6:17] do
    let m := lowerAnfToSinterModule (stackArgs n) runtimeFuncs 0
    let first := m.funcs[runtimeFuncs.size]!.decodeAllSlots.getD []
    let next := m.funcs[runtimeFuncs.size+1]!.decodeAllSlots.getD []
    check (checkModuleWf m &&
      first.any (fun | .call _ _ _ _ _ k _ => k.toNat == n | _ => false) &&
      next.any (fun | .tailCall _ _ k _ => k.toNat == n | _ => false)) s!"arity {n}"
    let some (.returned v mem _) := evalModule 5000 m [] views | throw (IO.userError "stack call")
    check (v == 0x8000000000000000 + (n-1).toUInt64 &&
      mem[0]!.readMasked .w64 true 0 offAllocCount == 0) s!"raw argument {n}"
  let body := (List.range 800).foldl (fun e x =>
    AnfExp.letVal x (.atom (.scalar x.toUInt64)) e .tagged63) (.ret (.var 0))
  let deep : AnfModule := ⟨[{name := "deep", params := [], body}], 0⟩
  let code := lowerAnfToSinterModule deep #[] 0
  let some (.returned v _ _) := evalModule 4000 code [] #[] | throw (IO.userError "deep")
  check (checkModuleWf code && v == tagScalar 0) "zero budget"
  let expand : LowerM.PrefixLowering := fun e => pure (.letVal 0 (.atom (.scalar 1)) e,none)
  let one : AnfModule := ⟨[{name := "expand", params := [], body := .ret (.scalar 0)}], 0⟩
  check (!checkModuleWf (lowerAnfToSinterModule one #[] 0 expand)) "unbounded prefix hook"

-- Eliminating a known constructor turns its case binder into a copy.
-- The copy still carries a floating-point payload, including the sign bit.
private def checkCaseCopy : IO Unit := do
  let d : AnfFunDecl := {
    name := "unpack_float", params := [(0,.owned)]
    body := .letVal 1 (.ctorBox 0 [.var 0])
      (.cases 1 [.mk 0 false [2] (.ret (.var 2))] none) (.scannedPtr 1)
    signature := { slots := [(0,.f64,false),(2,.f64,true)], result := .f64 } }
  let out := lowerEntries ⟨[d],0⟩ [("unpack_float",0)] false runtimeFuncs 512
  check (checkModuleWf out.ssa) "floating-point case copy WF"
  for bits in ([0x3ff0000000000000, 0xbff0000000000000] : List UInt64) do
    let some (.returned v _ _) := evalModule 512 out.ssa [bits] (mkFreshHeapArenas 4096 128)
      | throw (IO.userError "floating-point case copy trapped")
    check (v == bits) "floating-point case copy changed the payload"

def main : IO Unit := do
  checkCaseCopy
  checkCalls
  let workers := CprUnbox.run ⟨[nested,pair],0⟩
  check (evalPureModule 64 workers [] == some (.scalar 0x800000000000000e)) "logical product"
  let some lowered := CprUnbox.lower? workers | throw (IO.userError "product ABI")
  let rc := perceusCompileModule (inferBorrowsModule lowered)
  match evalRcExp 256 rc.funcs {} {} [] rc.funcs[0]!.body with
  | .ok (.scalar v,h) =>
    check (v == 0x800000000000000e && h.freshAllocs == 0) "owned product"
  | _ => throw (IO.userError "RC snapshot")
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
  let mixed := compile forwarded
  check (checkModuleWf mixed && mixed.funcs.size == runtimeFuncs.size + 5) "forwarding workers"
  for (expected,i) in ([12,0x800000000000000b] : List UInt64).zipIdx do
    let some (.returned v mem _) := evalModule 5000 mixed [tagScalar i.toUInt64] views
      | throw (IO.userError "forwarded arm")
    check (v == expected && mem[0]!.readMasked .w64 true 0 offAllocCount == 0) "product to sum"
  let sum := compile four
  check (checkModuleWf sum && sum.funcs.size == runtimeFuncs.size + 3) "missing four-arm worker"
  let results : List UInt64 := [42,1,1280,0x8000000000000009]
  for (expected,i) in results.zipIdx do
    let some (.returned v mem _) := evalModule 5000 sum [tagScalar i.toUInt64] views
      | throw (IO.userError "four arms")
    check (v == expected && mem[0]!.readMasked .w64 true 0 offAllocCount == 0) s!"arm {i}"
  check (match evalModule 5000 sum [tagScalar 3] (mkFreshHeapArenas 4096 32) with
    | some (.trapped 12 ..) => true | _ => false) "short work view"
  let labels := [(2,1),(1,1)]
  check (evalPureRhs 8 clos.funcs [] (.papData 1 labels 2 [.scalar 41]) ==
    some (.pap 1 2 [.scalar 41])) "closure table index"
  check ((evalPureRhs 8 clos.funcs [] (.papData 2 labels 2 [.scalar 41])).isNone &&
    (evalPureRhs 8 clos.funcs [] (.papData 0 labels 2 [])).isNone)
    "invalid closure label or width"
  let opt := Defunc.run clos [0]
  check (!LowerM.modHasApplyN opt && evalPureModule 40 opt [] == some (.scalar 42) &&
    evalPureModule 40 (Defunc.lower opt) [] == some (.scalar 42)) "closed PAP"
  check (LowerM.modHasApplyN (Defunc.run clos [0,2])) "open PAP"
  let record := Defunc.run (indirect false) [0]
  check (!LowerM.modHasApplyN record && evalPureModule 40 record [] == some (.scalar 42))
    "closure field and non-tail apply"
  check (LowerM.modHasApplyN (Defunc.run (indirect true) [0])) "exported closure field"
  let some converted := Defunc.prepare? reuse [0] 512 | throw (IO.userError "arity two")
  let owned := inferBorrowsModule (Defunc.lower converted) true
  let ir := lowerAnfToSinterModule (perceusCompileModule owned true) runtimeFuncs
  let some (.returned value mem _) := evalModule 5000 ir [tagScalar 40] views
    | throw (IO.userError "closure reuse")
  check (checkModuleWf ir && value == tagScalar 42 && !LowerM.modHasApplyN converted &&
    mem[0]!.readMasked .w64 true 0 offAllocCount == 1 &&
    mem[0]!.readMasked .w64 true 0 offReuseCount > 0) "closure carrier was borrowed"
  IO.println "CPR and closure checks passed"
