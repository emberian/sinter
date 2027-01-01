-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Assurance.Arm64Infer

/-! Exercise the allocated operand path, including a destination that aliases
    a dying source. The ordinary scalar instruction checker is stronger
    than byte-for-byte layout replay. Require both checks. -/
set_option autoImplicit false
namespace Sinter.Arm64Operands
open Sinter.Ir Sinter.Backend Sinter.Cert

private def operation (op : AluOp) (k : Option UInt32) : SinterSlot :=
  match k with
  | some n => .aluImm op 4 0 n
  | none => .alu op 4 0 1

private def sample (op : AluOp) (k : Option UInt32) : SinterFunc :=
  SinterFunc.ofSlots "probe" 2 .i64 #[.i64,.i64,.tok,.tok,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,3,0,0,3⟩,⟨3,4,0,0,5⟩]
    #[.brCond 1 1 0 0 2 0 0 2, operation op k, .ret .i64 4 3, .ret .i64 0 5] #[0,1]

private def certified (op : AluOp) (k : Option UInt32) (limit : Nat) : Bool := Id.run do
  let m : SinterModule := {funcs := #[sample op k], entryFunc := 0}
  let some (code,w) := Arm64.emitModuleArm64 m | return false
  let off := w.funcs[0]!.blkOffs[1]!
  return code.size ≤ limit && checkNativeModuleArm64 m code w &&
    Assurance.Native.ArmLoader.validate m code w &&
    !checkNativeModuleArm64 m (code.set! off (code[off]! ^^^ 1)) w

#guard certified .add32 none 36 && certified .mul64 none 36 &&
  certified .add64 (some 0xffffffff) 52 && certified .sub64 (some 4096) 40 &&
  certified .ashr64 (some 1) 40 && certified .shl32 (some 13) 40

private def heap (op : AluOp) (n : UInt32) : List UInt8 :=
  let p : AllocPlan := {
    numPhysUsed := 2, numSpills := 0, liveAtObs := [],
    locs := #[.physGpr 0,.physGpr 1,.erased,.erased,.physGpr 0,.erased]}
  let body := Arm64.bodyWithFrame true none #[] (sample op (some n)) p #[] {} Encoding.nil
  ((body 0 (operation op (some n))).getD Encoding.nil).view

-- X1 is both source and destination. UBFM W1,W1,#0,#31 must zero
-- high bits when a 32-bit shift count is a multiple of 32.
example :
    heap .add64 0xffffffff = (Encoding.word 0xD1000421).view ∧
    heap .sub32 0xfffff000 = (Encoding.word 0x11400421).view ∧
    heap .add64 0xfff000 = (Encoding.word 0x917FFC21).view ∧
    heap .shl32 32 = (Encoding.word 0x53007C21).view ∧
    heap .ashr32 0xffffffff = (Encoding.word 0x131F7C21).view ∧
    heap .ashr64 65 = (Encoding.word 0x9341FC21).view := by decide +kernel

#guard (heap .add64 4097).length > 4 && (heap .sub64 0x1000000).length > 4 &&
  (heap .add64 0x80000000).length > 4
end Sinter.Arm64Operands
