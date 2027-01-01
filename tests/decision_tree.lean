-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Cert.CheckNative
import Sinter.Frontend.LeanExpr

/-! Run `sinter-emit-tables DIR`, then compile `tests/decision_tree.c`
    from DIR. Only the native streams for the host ISA are linked. -/
open Sinter.Ir Sinter.Perceus Sinter.Perceus.LowerM Sinter.Backend Sinter.Cert

private def arm (tag : UInt16) (sc : Bool) (result : UInt64) : AnfAlt :=
  .mk tag sc (if sc then [] else [1]) (.ret (.scalar result))

private def program (mixed hasDefault : Bool) : AnfModule :=
  let alts := if mixed then
      [arm 4 true 41, arm 2 false 21, arm 1 true 11, arm 3 false 31]
    else [arm 7 true 71, arm 4 true 41, arm 3 true 31, arm 6 true 61]
  let miss := if hasDefault then some (AnfExp.ret (.scalar 99)) else none
  ⟨[{ name := "dispatch", params := [(0,.borrowed)], body := .cases 0 alts miss }],0⟩

private def emit (dir : String) (mixed : Bool) (hasDefault := true) : IO Unit := do
  let m := lowerAnfToSinterModule (optimizeDecisionTrees (program mixed hasDefault))
  let ir := Sinter.Frontend.checkedMiddleEnd m
  let some ops := ir.funcs[0]!.decodeAllSlots | throw (IO.userError "bad slots")
  let tables := ops.filter fun | .brTable .. => true | _ => false
  if hasDefault then
    unless tables.length == 1 do throw (IO.userError "missing table")
  else
    unless tables.isEmpty do throw (IO.userError "exhaustive pairs should branch directly")
  let some (x,wx) := X64.emitModuleX64 ir | throw (IO.userError "x64 emission failed")
  let some (a,wa) := Arm64.emitModuleArm64 ir | throw (IO.userError "arm64 emission failed")
  unless checkNativeModuleX64 ir x wx && checkNativeModuleArm64 ir a wa do
    throw (IO.userError "certificate failed")
  let stem := dir ++ (if !hasDefault then "/paired" else if mixed then "/mixed" else "/scalar")
  IO.FS.writeBinFile (stem ++ ".x64") x
  IO.FS.writeBinFile (stem ++ ".arm64") a
  IO.println s!"{stem} {repr tables}, {x.size} x86-64 bytes, {a.size} AArch64 bytes"

/-- Exercise a growing call followed by a stack-reusing permutation.
    The final callee consumes slots on both ABIs. -/
private def wide : SinterModule :=
  let args := (List.range 10).map fun i => (i,BorrowMode.owned)
  lowerAnfToSinterModule ⟨[
    { name := "start", params := [],
      body := .tailCall 1 ((List.range 10).map fun i => .scalar (i+1).toUInt64) },
    { name := "shuffle", params := args,
      body := .tailCall 2 ([1,2,3,4,5,9,6,0,8,7].map AnfAtom.var) },
    { name := "sum", params := args, body :=
        .letVal 10 (.prim .add (.var 5) (.var 7))
        (.letVal 11 (.prim .add (.var 10) (.var 9)) (.ret (.var 11))) }], 0⟩

private def emitWide (dir : String) : IO Unit := do
  let some (x,wx) := X64.emitModuleX64 wide | throw (IO.userError "x64 stack emission failed")
  let some (a,wa) := Arm64.emitModuleArm64 wide | throw (IO.userError "arm64 stack emission failed")
  unless checkNativeModuleX64 wide x wx && checkNativeModuleArm64 wide a wa do
    throw (IO.userError "stack certificate failed")
  IO.FS.writeBinFile (dir ++ "/wide.x64") x
  IO.FS.writeBinFile (dir ++ "/wide.arm64") a

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an output directory")
  IO.FS.createDirAll dir
  emit dir false
  emit dir true
  emit dir true false
  emitWide dir
