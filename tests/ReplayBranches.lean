/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Runtime.ProcBuilder

/-! Run with `lake env lean --run tests/ReplayBranches.lean`. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Cert Sinter.Runtime.AllocBuildM

#print axioms replayTermX64_eq

-- Check the two independent flag obligations, including the unused
-- flag on an unconditional jump. A short backwards jump includes its
-- own two bytes, so the minimum rel8 displacement fits exactly once.
private def accepted (pc : Nat) (a b : Bool) (sl : SinterSlot) : Bool :=
  let fn := SinterFunc.ofSlots "target" 0 .i64 #[.tok] #[⟨0,1,0,0,0⟩] #[.trap 0] #[]
  let fw := X64FuncWitness.mk default 0 #[0] #[]
  (replayTermX64 fn fw {} #[] 2 pc a b sl false Encoding.nil (false,[],false,0)).isSome

theorem widthBoundary :
    let jump := SinterSlot.br 0 0 0 0
    accepted 126 true false jump && !accepted 127 true false jump &&
      accepted 127 false false jump && !accepted 126 false true jump &&
      accepted 0 false false (.trap 0) && !accepted 0 true false (.trap 0) &&
      !accepted 0 false true (.trap 0) := by decide +kernel

-- Both exits carry differently ordered operands. Changing physical order
-- can invert the conditional and changing the right arm alters distances.
private def diamond (padding : Nat) := buildProc "edge_moves" 3 do
  let entry ← reserveBlock [.i64,.i64,.i64]
  let left ← reserveBlock [.i64,.i64]
  let right ← reserveBlock [.i64,.i64]
  let join ← reserveBlock [.i64,.i64]
  enterBlock entry
  let a := entry.params[1]!
  let b := entry.params[2]!
  endBrCond entry.params[0]! left [a,b] right [b,a]
  enterBlock left
  obs 53
  endBr join [left.params[1]!,left.params[0]!]
  enterBlock right
  let mut x := right.params[1]!
  for _ in [:padding] do x ← aluI .add64 x 1
  obs 54
  endBr join [right.params[0]!,x]
  enterBlock join
  endRet (← alu .sub64 join.params[0]! join.params[1]!)

private def test (order : Array Nat) (padding : Nat) : IO Unit := do
  let fn := {diamond padding with nativeOrder := order}
  let m : SinterModule := {funcs := #[fn], entryFunc := 0}
  unless checkModuleWfFast m do throw (IO.userError "invalid branch fixture")
  let some d := decodeNative fn | throw (IO.userError "decode failed")
  let some t := declTemplate true m fn d | throw (IO.userError "emission failed")
  let some out := t.buf.resolve #[t.target] #[t.blocks] | throw (IO.userError "resolution failed")
  let replay := fun (fw : X64FuncWitness) (code : ByteArray) =>
    checkLayout (stepX64With true m ⟨#[fw],out.obs⟩ {} 0) code out.obs
  unless out.obs.size == 2 && replay t.witness out.bytes do
    throw (IO.userError "branch or observation replay failed")
  let stale := {t.witness with shortFlags := t.witness.shortFlags.set! 3 (true,false)}
  if replay stale out.bytes then throw (IO.userError "accepted return with jump flag")
  let moved := {t.witness with blkOffs := t.witness.blkOffs.modify 1 (· + 1)}
  if replay moved out.bytes then throw (IO.userError "accepted stale block address")
  let i := t.blocks[0]!
  if replay t.witness (out.bytes.set! i (out.bytes[i]! ^^^ 1)) then
    throw (IO.userError "accepted mutated conditional block")
  IO.println s!"PASS order {order}, {padding} extra slots, flags {repr t.witness.shortFlags}"

def main : IO Unit := do
  for order in [#[],#[0,2,1,3]] do
    test order 0
    test order 64
