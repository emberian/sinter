/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout
import Sinter.Perceus.RecordUpdate
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host

open Sinter.Perceus Sinter.Runtime Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object.Elf64Host

private def grow : AnfFunDecl := {
  name := "grow", params := [(0,.owned)]
  body := .cases 0 [.mk 2 false [1,2]
    (.letVal 4 (.ctorBox 3 [.var 1,.var 2,.scalar 19]) (.ret (.var 4)) (.scannedPtr 1))] none }

private def shrink : AnfFunDecl := {
  name := "shrink", params := [(0,.owned)], signature := .reads [3]
  body := .cases 0 [.mk 3 false [1,2,3]
    (.letVal 4 (.ctorBox 2 [.var 1,.var 2]) (.ret (.var 4)))] none }

private def consume : AnfFunDecl := {
  name := "consume", params := [(0,.owned)], signature := .reads [3]
  body := .cases 0 [.mk 3 false [1,2,3] (.ret (.var 1))] none }

private def spine : AnfFunDecl := {
  name := "spine", params := [(0,.owned)], signature := .scalars [0]
  body := .ifScalar (.var 0)
    (.letVal 1 (.prim .sub (.var 0) (.scalar 1))
      (.letVal 2 (.directCall 3 [.var 1])
        (.letVal 3 (.ctorBox 8 [.var 0,.var 2])
          (.letVal 4 (.ctorBox 9 [.var 3,.var 0]) (.ret (.var 4))))))
    (.tailCall 4 [.var 0]) }

private def baseCase : AnfFunDecl := {
  name := "finish", params := [(0,.owned)], body := .ret (.var 0) }

private def reader : AnfFunDecl := {
  name := "readSecond", params := [(0,.borrowed)]
  body := .letVal 1 (.projField 0 1) (.ret (.var 1)) }

private def temporary (pap : Bool) : AnfFunDecl := {
  name := if pap then "localPap" else "localCtor", params := [(0,.owned)]
  body := .letVal 1 (if pap then .mkPap 8 2 [.var 0] else .ctorBox 6 [.scalar 7,.var 0])
    (.tailCall 5 [.var 1]) }

private def target : AnfFunDecl := {
  name := "target", params := [(0,.owned),(1,.owned)], body := .ret (.var 0) }

-- The sibling is first read at the common exit. The recursive join must
-- carry the array through the loop without retaining the original parent.
private def pushRecord : AnfFunDecl :=
  let finish := AnfExp.letVal 8 (.projField 0 1) <|
    .letVal 9 (.ctorBox 2 [.var 7,.var 8]) (.ret (.var 9))
  let step := AnfExp.letVal 5 (.arrayPushCow 3 (.var 4)) <|
    .letVal 6 (.prim .sub (.var 4) (.scalar 1)) <|
    .ifScalar (.var 6) (.jmp 1 [.var 5,.var 6]) (.jmp 0 [.var 5])
  let body := AnfExp.letVal 2 (.projField 0 0) <|
    .jp 0 [7] finish <| .ifScalar (.var 1)
      (.jp 1 [3,4] step (.jmp 1 [.var 2,.var 1])) (.jmp 0 [.var 2])
  { name := "pushRecord", params := [(0,.owned),(1,.owned)]
    body := RecordUpdate.openRecord 0 2 [10,11] body }

private def arrays : List AnfFunDecl :=
  [{name := "popOwned", params := [(0,.owned)]
    body := .letVal 1 (.runtimeCall .arrayPop [.var 0]) (.ret (.var 1))},
   {name := "swapAndSize", params := [(0,.owned)]
    body := .letVal 1 (.arraySwapCow 0 (.scalar 0) (.scalar 1)) <|
      .letVal 2 (.arrayLen 0) <|
      .letVal 3 (.arrayPushCow 1 (.var 2)) (.ret (.var 3))},
   {name := "saveOld", params := [(0,.owned)]
    body := .letVal 1 (.arraySetCow 0 (.scalar 0) (.scalar 7)) <|
      .letVal 2 (.arraySetCow 1 (.scalar 1) (.scalar 8)) <|
      .letVal 3 (.arrayGet 0 (.scalar 0)) <|
      .letVal 4 (.arrayPushCow 2 (.var 3)) (.ret (.var 4))},
   {name := "constantArray", params := []
    body := .letVal 0 (.ctorBox 3 [.scalar 9]) <|
      .letVal 1 (.mkArray [.var 0,.scalar 4]) (.ret (.var 1))}]

-- Late projection in an exhaustive arm. Only the first child needs a
-- reset. Its sibling must survive both the fast and shared-parent paths.
private def updateChild : AnfFunDecl :=
  let arm := AnfExp.letVal 4 (.ctorBox 6 [.var 3]) <|
    .letVal 5 (.projField 0 1) <|
    .letVal 6 (.ctorBox 2 [.var 4,.var 5]) (.ret (.var 6))
  {name := "updateChild", params := [(0,.owned)]
   body := .letVal 1 (.projField 0 0) (.cases 1 [.mk 5 false [3] arm] none)}

private def readTwice (shadow : Bool) : AnfFunDecl :=
  let exit := AnfExp.letVal 7 (.ctorBox 6 [.var 6]) (.ret (.var 7))
  let again := AnfExp.letVal 4 (.projField 0 0) <|
    .cases 4 [.mk 5 false [5] (.jmp 8 [.var 5])] none
  let arm := AnfExp.jp 8 [6] exit
    (if shadow then .letVal 3 (.atom (.scalar 999)) again else again)
  {name := if shadow then "shadowPayload" else "readTwice", params := [(0,.owned)]
   body := .letVal 1 (.projField 0 0) (.cases 1 [.mk 5 false [3] arm] none)}

-- Only the selected branch can consume the child. The other branch
-- still returns the original parent with its original edge.
private def conditionalChild : AnfFunDecl :=
  let exit := AnfExp.letVal 7 (.ctorBox 6 [.var 6]) (.ret (.var 7))
  let use := AnfExp.jp 8 [6] exit <|
    .letVal 8 (.atom (.scalar 0)) <|
    .letVal 4 (.projField 0 0) <|
    .cases 4 [.mk 5 false [5] (.jmp 8 [.var 5])] none
  {name := "conditionalChild", params := [(0,.owned)]
   body := .letVal 1 (.projField 0 0) <|
     .cases 1 [.mk 5 false [3] (.ifScalar (.var 3) use (.ret (.var 0)))] none}

private def passSum : AnfFunDecl :=
  let branch := AnfExp.cases 2 [.mk 0 true [] (.jmp 2 [.scalar 9]),
    .mk 1 false [3] (.jmp 2 [.var 3])] none
  let use := AnfExp.jp 2 [4] (.ret (.var 4)) branch
  {name := "passSum", params := [(0,.owned),(1,.owned)]
   body := .jp 1 [2] use (.ifScalar (.var 0)
     (.letVal 5 (.ctorBox 1 [.var 1]) (.jmp 1 [.var 5])) (.jmp 1 [.scalar 0]))}

private def pushRow (fallback : Option UInt64) : AnfFunDecl :=
  {name := if fallback.isSome then "pushRowDefault" else "pushRow"
   params := [(0,.owned),(1,.owned)]
   body := .letVal 2 (.arrayGet 0 (.var 1) fallback) <|
     .letVal 3 (.arrayPushCow 2 (.scalar 6)) <|
     .letVal 4 (.arraySetCow 0 (.var 1) (.var 3)) (.ret (.var 4))}

private def nested : List AnfFunDecl :=
  [pushRow none, pushRow (some 0),
   -- The callee at index 8 returns its first argument. Observe that
   -- result even when the restoring set has no slot to write.
   {name := "readDefault", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.arrayGet 0 (.var 1) (some 23)) <|
      .letVal 3 (.directCall 8 [.var 2,.scalar 0]) <|
      .letVal 4 (.arraySetCow 0 (.var 1) (.var 3)) <|
      .letVal 5 (.ctorBox 0 [.var 3,.var 4]) (.ret (.var 5))},
   {name := "pushCodepoint", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.runtimeCall (.bytes .pushChar) [.var 0,.var 1]) (.ret (.var 2))},
   {name := "blankBytes", params := []
    body := .letVal 0 (.runtimeCall (.literal []) []) (.ret (.var 0))},
   {name := "lowProduct", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.runtimeCall (.numeric .mulModBarrett)
      [.var 0,.var 1,.scalar (2^62),.scalar 4,.scalar 0]) (.ret (.var 2))},
   {name := "largeProduct", params := []
    body := .letVal 0 (.runtimeCall (.natLiteral (2^80 + 17)) []) <|
      .letVal 1 (.runtimeCall (.numeric .mulModBarrett)
        [.var 0,.scalar 3,.scalar (2^32),.scalar (2^32),.scalar 0]) (.ret (.var 1))},
   {name := "boxedNat", params := []
    body := .letVal 0 (.runtimeCall (.natLiteral (2^80 + 17)) []) (.ret (.var 0))},
   {name := "zeroOffsets", params := [(0,.owned)]
    body := .letVal 1 (.atom (.scalar 0)) <|
      .letVal 2 (.runtimeCall (.numeric .add) [.var 1,.var 0]) <|
      .letVal 3 (.atom (.scalar 0)) <|
      .letVal 4 (.runtimeCall (.numeric .add) [.var 2,.var 3]) <|
      .letVal 5 (.atom (.scalar 0)) <|
      .letVal 6 (.runtimeCall (.numeric .sub) [.var 4,.var 5]) (.ret (.var 6))},
   {name := "fromZero", params := [(0,.owned)]
    body := .letVal 1 (.atom (.scalar 0)) <|
      .letVal 2 (.runtimeCall (.numeric .sub) [.var 1,.var 0]) (.ret (.var 2))},
   {name := "keepLength", params := [(0,.owned)]
    body := .letVal 1 (.arrayGet 0 (.scalar 0)) <|
      .letVal 2 (.arrayGet 0 (.scalar 0)) <|
      .letVal 3 (.arrayPushCow 2 (.scalar 6)) <|
      .letVal 4 (.arrayLen 1) <|
      .letVal 5 (.arraySetCow 0 (.scalar 0) (.var 3)) <|
      .letVal 6 (.ctorBox 0 [.var 4,.var 5]) (.ret (.var 6))},
   {name := "readSibling", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.arrayGet 0 (.scalar 0)) <|
      .letVal 3 (.arrayGet 0 (.var 1)) <|
      .letVal 4 (.arrayLen 3) <|
      .letVal 5 (.arrayPushCow 2 (.var 4)) <|
      .letVal 6 (.arrayGet 0 (.var 1)) <|
      .letVal 7 (.arraySetCow 0 (.scalar 0) (.var 5)) <|
      .letVal 8 (.arrayLen 6) <|
      .letVal 9 (.ctorBox 0 [.var 8,.var 7]) (.ret (.var 9))},
   {name := "writeElsewhere", params := [(0,.owned)]
    body := .letVal 1 (.arrayGet 0 (.scalar 0)) <|
      .letVal 2 (.arrayPushCow 1 (.scalar 6)) <|
      .letVal 3 (.arraySetCow 0 (.scalar 1) (.var 2)) (.ret (.var 3))}]

-- Evaluate the scheduled declaration itself. Count the clear, inner
-- push and restore. A shared outer array must preserve its entire row.
private def runNested (owners : Nat) (old : UInt64) :=
  let d := perceusCompileDecl [] nested[0]! 32 true
  evalRcExp 32 [] {cells := #[.live 1 (.array [.scalar old]), .live owners (.array [.ptr 0])]}
    {owned := [(0,.ptr 1),(1,.scalar 0)]} [] d.body

set_option maxRecDepth 16384 in
example (old : UInt64) :
    runNested 1 old = .ok (.ptr 1, {cells := #[
      .live 1 (.array [.scalar old,.scalar 6]), .live 1 (.array [.ptr 0])], reuseHits := 3}) ∧
    runNested 2 old = .ok (.ptr 2, {freshAllocs := 2, reuseHits := 1, cells := #[
      .live 1 (.array [.scalar old]), .live 1 (.array [.ptr 0]),
      .live 1 (.array [.ptr 3]), .live 1 (.array [.scalar old,.scalar 6])]}) := by
  exact ⟨rfl,rfl⟩

private def src : AnfModule :=
  ⟨[grow,shrink,consume,spine,baseCase,reader,temporary false,temporary true,target,pushRecord,
    updateChild,readTwice false,readTwice true,conditionalChild,passSum] ++ arrays ++ nested,0⟩

private def rc := perceusCompileModule src true

set_option maxRecDepth 16384 in
example : Tmc.eligible 3 rc.funcs[3]! &&
    !(tmcSite? {} 2 (.letVal 3 (.ctorBox 1 [.var 2,.var 2]) (.ret (.var 3)))).isSome &&
    !(tmcSite? {slots := [(3,.scannedPtr 1,false)]} 2 (.letVal 3 (.ctorBox 1 [.var 2]) (.ret (.var 3)))).isSome &&
    !(tmcSite? {} 2 (.letVal 3 (.ctorBox 1 [.var 2])
      (.letVal 4 (.ctorBox 2 [.var 3,.var 2]) (.ret (.var 4))))).isSome := by decide +kernel

example :
    let box := AnfRhs.ctorBox 6 [.scalar 7,.var 0]
    let call := AnfExp.letVal 2 (.directCall 0 [.var 1]) (.drop 1 (.ret (.var 2)))
    LowerM.frameEligible #[reader] 1 box call &&
    !LowerM.frameEligible #[{reader with body := .dup 0 (.ret (.var 0))}] 1 box call &&
    !LowerM.frameEligible #[target] 1 box call &&
    !LowerM.frameEligible #[] 1 box (.ret (.var 1)) &&
    !LowerM.frameEligible #[] 1 box (.letVal 2 (.mkArray [.var 1]) (.drop 1 (.ret (.var 2)))) := by
  decide +kernel

-- Exercise actual machine argument moves, including reversals which
-- would corrupt the incoming area with sequential overlapping stores.
private def stackCalls (offset n : Nat) : List AnfFunDecl :=
  let ps := List.range n
  let params := ps.map (·,BorrowMode.owned)
  let signature := FieldLayout.words ps true
  let xs := ps.map fun i => AnfAtom.scalar (0x8000000000000000 + i.toUInt64)
  let order := (ps.take 5) ++ (ps.drop 5).reverse
  [{name := s!"stack{n}", params := [], body := .tailCall (offset+1) xs,
    signature := .words [] true},
   {name := s!"reverse{n}", params, signature,
    body := .letVal n (.directCall (offset+2) (order.map AnfAtom.var)) (.ret (.var n)) (.rawWord 64)},
   {name := s!"sixth{n}", params, signature, body := .ret (.var 5)}]

def main (args : List String) : IO Unit := do
  let calls := (List.range 11).flatMap fun i => stackCalls (rc.funcs.length + 3*i) (i+6)
  let m := Tmc.lower {rc with funcs := rc.funcs ++ calls} runtimeFuncs
  for i in [0:11] do
    let f := m.funcs[runtimeFuncs.size + rc.funcs.length + 3*i + 1]!
    unless (f.decodeAllSlots.getD []).any (fun
      | .tailCall _ _ n _ => n.toNat == i+6 | _ => false) do
      throw (IO.userError s!"lost stack tail call in {f.name}")
  for f in m.funcs do
    unless checkFuncWf m.funcs f do throw (IO.userError s!"invalid SSA {f.name}")
  for i in [0,1,2,3] do
    let f := m.funcs[runtimeFuncs.size+i]!
    let some ops := f.decodeAllSlots | throw (IO.userError "slot decoding failed")
    if i == 2 then
      unless ops.any (fun | .call _ _ _ f .. => f == runtimeFreeShellIdx | _ => false) &&
          ops.any (fun | .sliceStore .w64 _ 0 _ _ _ d => d == offLease | _ => false) &&
          !ops.any (fun
            | .sliceStore .w64 _ 0 _ _ _ d => d == offSummary || d == offNonFullSummary || d == offNext
            | _ => false) do
        throw (IO.userError "shell release must outline bitmap and link updates")
    for op in ops do
      if let .call _ _ _ callee .. := op then
        if callee == runtimeReuseAllocIdx || callee.toNat == runtimeFuncs.size+i then
          throw (IO.userError s!"unexpected helper or self call in {f.name}")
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
  IO.FS.writeBinFile (args.headD "build/reuse.so") elf
  IO.println "PASS Perceus SSA, x86-64 and ARM64 certificates"
