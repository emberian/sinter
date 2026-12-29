/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Perceus.TaggedWord

/-! Byte and SSA witnesses for register entry, branch fusion and scalar lowering. -/
set_option autoImplicit false
namespace Sinter.Cert.CodegenChecks
open Sinter.Ir Sinter.Backend Sinter.Perceus Sinter.Perceus.LowerM

private def bank (n : UInt8) (rs : Array RegLoc) : AllocPlan :=
  { numPhysUsed := n, numSpills := 0, locs := rs, liveAtObs := [] }

/-- #tooth. High water marks alone do not justify saving unused registers.
    A register already in place needs neither a frame nor a move. -/
theorem tooth_identity :
    let x := bank 9 #[.physGpr 4, .erased, .physGpr 5]
    let a := bank 16 #[.physGpr 0, .erased, .physGpr 1]
    X64.emitPrologue sampleFinalizeFunc x = [] ∧
    Arm64.emitPrologue sampleFinalizeFunc a = [] ∧
    Arm64.entryValid a [0] = true ∧
    Arm64.entryValid a [0,0] = false ∧
    savedGprs (bank 4 #[.physGpr 2]) [0,1,2,3] = [2] := by decide +kernel

private def rotate : SinterFunc :=
  SinterFunc.ofSlots "rotate" 4 .i64 #[.i64,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 4, tokParam := 4 }]
    #[.ret .i64 0 4] #[0,1,2,3]

/-- The RSI/R8 and X1/X2 cycles require one register temporary each. -/
theorem register_cycles :
    let x := bank 7 #[.physGpr 6,.erased,.erased,.physGpr 4,.erased]
    let a := bank 2 #[.physGpr 1,.physGpr 0,.erased,.erased,.erased]
    X64.incoming rotate x =
      X64.encMov64rr X64.rax X64.rsi ++ X64.encMov64rr X64.rsi X64.r8 ++
        X64.encMov64rr X64.r8 X64.rax ∧
    Arm64.incoming rotate a =
      Arm64.encMov64 13 1 ++ Arm64.encMov64 1 2 ++ Arm64.encMov64 2 13 ∧
    Arm64.entryValid a [0,1,2,3] = true := by decide +kernel

private def branch (second : Bool) : SinterFunc :=
  SinterFunc.ofSlots "guard" 1 .i64 #[.i64,.tok,.i64,.i64,.tok,.tok]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 3, endOp := 4, paramsOff := 1, paramsCnt := 0, tokParam := 4 },
      { startOp := 4, endOp := 5, paramsOff := 1, paramsCnt := 0, tokParam := 5 }]
    #[.const64 .i64 2 1, .cmp .eq false 3 0 2, .brCond 3 1 1 0 2 1 0 1,
      .ret .i64 0 4, .ret .i64 (if second then 3 else 0) 5] #[0]

set_option maxRecDepth 32768 in
/-- #tooth. Keep the Boolean if it escapes to a successor. With one use
    check both complete images and the inverted fallthrough condition. -/
theorem tooth_branch :
    let f := branch false
    let m : SinterModule := { funcs := #[f], entryFunc := 0 }
    let info := branchInfo f false
    let t := SinterSlot.brCond 3 1 1 0 2 1 0 1
    info.atReg 3 = .flags .eq (some 1) ∧ info.atReg 2 = .omit ∧
    (branchInfo (branch true) false).atReg 3 = .ordinary ∧
    (X64.branchBytes f default info 0 #[0,2,8] 0 true false t).1 = [0x75,6] ∧
    Arm64.emitTermSlot? f default #[] #[0,4,8] 0 t 0 info = some [0x41,0,0,0x54] ∧
    (match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
     | some (x,wx), some (a,wa) => checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
     | _,_ => false) = true := by decide +kernel

private def resetReads (body : AnfExp) :=
  let init : LowerSt := {
    regTypes := #[.i64,.tok], blocks := #[default],
    varMap := [(0,0)], liveTok := 1, layout := {rawReads := [2,3]} }
  let e := AnfExp.reset 4 0 3 [1,2,3] body
  ((lowerExpInBlock 8 false e).run init).2.slots.toList.filterMap fun
    | .sliceLoad _ _ _ _ _ _ off => some off
    | _ => none

/-- #tooth. A dropped reference stays live. The unused middle scalar
    must not be loaded or shift the address of the last field. -/
theorem tooth_field_reads :
    resetReads (.drop 1 (.ret (.var 3))) = [8,24] ∧
    resetReads (.ret (.var 3)) = [24] ∧
    resetReads (.ret (.scalar 0)) = [] := by decide +kernel

private def reduce (op : AnfPrimOp) (d : UInt64) :=
  let init : LowerSt := { regTypes := #[.i64], varMap := [(0,0)], layout := {wide := [0,1]} }
  ((lowerRhs false (.prim op (.var 0) (.scalar d)) 1).run init).2.slots.toList

/-- #tooth. Sign extension prevents encoding a 32-bit low mask as -1.
    Three takes the reciprocal path. A variable divisor still needs
    both the safe operand and the result selection for zero. -/
theorem tooth_power_two :
    reduce .div 2 = [.aluImm .lshr64 1 0 1] ∧
    reduce .mod 2 = [.aluImm .and64 1 0 1] ∧
    reduce .mod 4294967296 = [.const64 .i64 1 4294967295, .alu .and64 2 0 1] ∧
    ((reduce .div 3).any fun | .wide .umulWide64 .. => true | _ => false) = true ∧
    ((reduce .div 3).any fun | .alu .udiv64 .. | .select .. => true | _ => false) = false ∧
    (let init : LowerSt := {regTypes := #[.i64,.i64], varMap := [(0,0),(1,1)], layout := {wide := [0,1,2]}}
     let ops := ((lowerRhs false (.prim .div (.var 0) (.var 1)) 2).run init).2.slots.toList
     ops.countP (fun | .select .. => true | _ => false) = 2 ∧
     ops.any (fun | .alu .udiv64 .. => true | _ => false) = true) := by decide +kernel

#trjitt_verify_axioms tooth_identity
#trjitt_verify_axioms register_cycles
#trjitt_verify_axioms tooth_branch
#trjitt_verify_axioms tooth_field_reads
#trjitt_verify_axioms tooth_power_two

private def guardFunc (backEdge : Bool) :=
  SinterFunc.ofSlots "guard_return" 1 .i64
    #[.i64,.tok,.i64,.tok,.i64,.tok,.i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 2, endOp := 4, paramsOff := 1, paramsCnt := 0, tokParam := 3 },
      { startOp := 4, endOp := 6, paramsOff := 1, paramsCnt := 0, tokParam := 5 }]
    #[.aluImm .and64 2 0 1, .brCond 2 1 1 0 2 1 0 1, .const64 .i64 4 1, .ret .i64 4 3,
      .aluImm .add64 6 0 3, if backEdge then .br 1 1 0 5 else .ret .i64 6 5] #[0]

/-- #tooth. A framed predecessor must never enter the unframed return.
    The ordinary slow successor saves only the one nonvolatile register. -/
theorem tooth_delayed_frame :
    let f := guardFunc false
    let x := bank 5 #[.physGpr 4,.erased,.physGpr 0,.erased,.physGpr 0,.erased,.physGpr 0]
    let a := bank 13 #[.physGpr 0,.erased,.physGpr 12,.erased,.physGpr 12,.erased,.physGpr 12]
    checkModuleWf {funcs := #[f], entryFunc := 0} = true ∧
    (X64.flow f x true).delayed = some 6 ∧ (Arm64.flow f a true).delayed = some 6 ∧
    X64.heapPrologue f x = X64.heapEntry 1 ∧ Arm64.heapPrologue f a = Arm64.heapEntry ∧
    X64.emitPrologue f x = [0x53] ∧ Arm64.frameRegs f a true = [20] ∧
    (branchInfo (guardFunc true) true).delayed = none := by decide +kernel

/-- #tooth. A seventh argument is still above the return address and saved
    RBX, even though this non-spilling leaf has no RBP frame. -/
theorem tooth_stack_argument :
    let f := SinterFunc.ofSlots "last_arg" 7 .i64
      #[.i64,.i64,.i64,.i64,.i64,.i64,.i64,.tok]
      #[{startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 7, tokParam := 7}]
      #[.ret .i64 6 7] #[0,1,2,3,4,5,6]
    let x := bank 1 #[.erased,.erased,.erased,.erased,.erased,.erased,.physGpr 0,.erased]
    X64.emitPrologue f x = X64.encPush X64.rbx ++ X64.encLoad64Disp X64.rbx X64.rsp 24 ∧
    X64.emitTermSlot? f x #[] #[] 0 false false (.ret .i64 6 7) =
      some (X64.encMov64rr X64.rax X64.rbx ++ [0x5B,0xC3]) := by decide +kernel

#trjitt_verify_axioms tooth_delayed_frame
#trjitt_verify_axioms tooth_stack_argument
end Sinter.Cert.CodegenChecks
