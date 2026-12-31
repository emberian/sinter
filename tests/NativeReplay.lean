/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ReplayPlans

/-! A hit must still reject a changed byte. A relocated tail call must miss
even when the caller's input function and allocation witness are identical. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Cert

private def expect (b : Bool) (why : String) : IO Unit := do
  unless b do throw (IO.userError why)

private def flipByte (b : ByteArray) (i : Nat) := b.set! i (b[i]! ^^^ 1)

def main : IO Unit := do
  let m := sampleTailLoopModule
  let c := prepareReplay m
  let .isTrue ok := (inferInstance : Decidable (c.wf = true)) | throw (IO.userError "invalid sample")
  have wf := c.wf_eq.symm.trans ok
  let some (x,wx) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  let some (a,wa) := Arm64.emitModuleArm64 m | throw (IO.userError "ARM emission")
  for n in [0,1,2,64] do
    expect (checkNativeModuleX64Parallel n m x wx && checkNativeModuleArm64Parallel n m a wa)
      "valid two-function module"
    expect (!checkNativeModuleX64Parallel n m x {wx with funcs := wx.funcs.pop} &&
      !checkNativeModuleArm64Parallel n m a {wa with funcs := wa.funcs.pop}) "truncated witnesses"
    expect (!checkNativeModuleX64Parallel n m x {wx with observeTable := #[]} &&
      !checkNativeModuleArm64Parallel n m a {wa with observeTable := #[]}) "missing observations"
  let (_,cx,_) := Replay.targetX64.cached 1 1 #[] m c false wx
  let (_,ca,_) := Replay.targetArm64.cached 1 1 #[] m c false wa
  let (rx,_,hx) := Replay.targetX64.cached 2 1 cx m c false wx
  let (ra,_,ha) := Replay.targetArm64.cached 2 1 ca m c false wa
  expect (hx == 1 && ha == 1) "prefix hit"
  let checkX := fun b => checkNativeModuleX64Rows m c wf b wx (fun _ => rx)
  let checkA := fun b => checkNativeModuleArm64Rows m c wf b wa (fun _ => ra)
  expect (checkX x && checkA a) "cache accepted valid bytes"
  expect (!checkX (flipByte x 0) && !checkA (flipByte a 0)) "corrupt cached prefix"
  expect (!checkX (flipByte x (x.size-1)) && !checkA (flipByte a (a.size-1))) "corrupt suffix"
  let badX := {wx with funcs := wx.funcs.modify 1 fun f => {f with entryOff := f.entryOff + 1}}
  let badA := {wa with funcs := wa.funcs.modify 1 fun f => {f with entryOff := f.entryOff + 4}}
  let (mx,_,nx) := Replay.targetX64.cached 2 1 cx m c false badX
  let (ma,_,na) := Replay.targetArm64.cached 2 1 ca m c false badA
  expect (nx == 0 && na == 0) "tail-call dependency invalidation"
  expect (!checkNativeModuleX64Rows m c wf x badX (fun _ => mx) &&
    !checkNativeModuleArm64Rows m c wf a badA (fun _ => ma)) "forged target entry"
  let missing := {wx with funcs := wx.funcs.modify 0 fun f => {f with shortFlags := #[]}}
  let (r,_,hits) := Replay.targetX64.cached 2 1 cx m c false missing
  expect (hits == 0 && !checkNativeModuleX64Rows m c wf x missing (fun _ => r))
    "changed branch witness"

  let xp := Replay.forX64 m c wf 0 false
  let ap := Replay.forArm64 m c wf 0
  let xPlan := fun w => checkNativeModuleX64Rows m c wf x w fun _ =>
    Replay.collectWith 2 m.funcs.size (Replay.plannedX64 m c false w xp)
  let aPlan := fun w => checkNativeModuleArm64Rows m c wf a w fun _ =>
    Replay.collectWith 2 m.funcs.size (Replay.plannedArm64 m c false w ap)
  expect (xPlan wx && aPlan wa) "certified plan replay"
  let badLocs := fun p : AllocPlan => {p with locs := #[]}
  expect (!xPlan {wx with funcs := wx.funcs.modify 0 fun f => {f with alloc := badLocs f.alloc}} &&
    !aPlan {wa with funcs := wa.funcs.modify 0 fun f => {f with alloc := badLocs f.alloc}})
    "mismatched allocation cannot use the certificate"
