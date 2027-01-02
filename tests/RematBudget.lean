/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLower
import Sinter.Cert.CheckNative
import Sinter.Runtime.ProcBuilder
import Sinter.Object.Elf64Host

/-! Run with `lake env lean --run tests/RematBudget.lean`.
    With a directory argument, also save the verified X64 test images. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Runtime.AllocBuildM Sinter.Object.Elf64Host

private def callee := buildProc "inc" 1 do
  let entry ← reserveBlock [.i64]
  enterBlock entry
  endRet (← aluI .add64 entry.params.head! 1)

private def sample (n : Nat) (wide : Bool) (moveOnly : Bool := false) := buildProc "probe" 1 do
  let entry ← reserveBlock [.i64]
  enterBlock entry
  if wide then discard <| freshReg .v128
  let mut a := entry.params.head!
  let mut xs := #[]
  for i in [:n] do
    let x ← constI64 (0x1234567890abcdef + 171*i.toUInt64)
    xs := xs.push x
    a ← alu .add64 a x
  let extra ← if moveOnly then constI64 0x7fffffff01010101 else pure a
  a ← callI64 1 [a]
  for x in xs do a ← alu .add64 a x
  if moveOnly then a ← alu .add64 a extra
  endRet a

-- The first literal needs eight extra names, beyond the allowance.
-- The second needs only one. Repeated operands share that new definition.
private def expensiveFirst := buildProc "mixed" 1 do
  let entry ← reserveBlock [.i64]
  enterBlock entry
  let x ← constI64 0x1234567876543210
  let y ← constI64 0x4444444444444444
  let mut a ← alu .add64 entry.params.head! x
  a ← alu .add64 a y
  for _ in [:8] do
    a ← callI64 1 [a]
    a ← alu .add64 a x
  let pair ← alu .add64 y y
  endRet (← alu .add64 a pair)

private def moduleOf (f : SinterFunc) : SinterModule := {funcs := #[f,callee],entryFunc := 0}

private def image (dir : Option String) (label : String) (f : SinterFunc) : IO Unit := do
  let m := moduleOf f
  unless checkModuleWfFast m do throw (IO.userError s!"malformed {label}")
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError s!"cannot emit {label}")
  unless Sinter.Cert.checkNativeModuleX64 m code w do throw (IO.userError s!"bad replay {label}")
  IO.println s!"{label} regs={f.numRegs} live={((computeCallLiveSets f).map fun row => row.2.length)} spills={w.funcs[0]!.alloc.numSpills} bytes={code.size}"
  if let some d := dir then
    let so := writeHostElf64So [⟨"probe",w.funcs[0]!.entryOff,w.funcs[1]!.entryOff⟩] code
    unless checkStandaloneHostElf64 so do throw (IO.userError "invalid ELF")
    IO.FS.writeBinFile s!"{d}/{label}.so" so

private def check (dir : Option String) (label : String) (f : SinterFunc)
    (fresh live : Nat) : IO Unit := do
  let g := Sinter.Core.prepareNative f
  let rows := computeCallLiveSets g
  unless g.numRegs.toNat == f.numRegs.toNat + fresh &&
      fresh ≤ 4 + f.numOps.toNat / 16 && !rows.isEmpty && rows.all (fun r => r.2.length == live) do
    throw (IO.userError s!"wrong split {label}, {g.numRegs}, {rows}")
  for n in [0,1,17,0x8000000000000000,0xffffffffffffffff] do
    let some (.returned a _ _) := evalModule 500 (moduleOf f) [n] #[]
      | throw (IO.userError "bad source execution")
    let some (.returned b _ _) := evalModule 500 (moduleOf g) [n] #[]
      | throw (IO.userError "bad rewritten execution")
    unless a == b do throw (IO.userError s!"changed answer for {label} at {n}")
  image dir (label ++ "-in") f
  image dir (label ++ "-out") g

def main (args : List String) : IO Unit := do
  let dir := args.head?
  check dir "fits" (sample 5 false) 5 0
  check dir "over" (sample 6 false) 5 1
  check dir "crowded" (sample 13 false) 6 7
  check dir "free" (sample 5 false true) 5 0
  check dir "mixed" expensiveFirst 1 1
  let wide := sample 5 true
  unless (Sinter.Opt.Remat.schedule? wide (wide.decodeAllSlots.getD [])).isNone do
    throw (IO.userError "unexpected wide-bank rewrite")
  check dir "wide" wide 0 5
  IO.println "PASS whole-lifetime literal admission and native replay"
