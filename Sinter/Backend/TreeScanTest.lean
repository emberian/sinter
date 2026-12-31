/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Sinter.Cert.CheckNative
import Sinter.Refine.Checks

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Backend.TreeScan.Tests
open Sinter.Ir Sinter.Cert Sinter.Opt

/-- Seven tests select eight arms. All eight definitions precede every
use in slab order. The arms converge at a single block parameter. -/
def diamond : SinterFunc :=
  let tests := (List.range 7).flatMap fun i =>
    let c := (i+1).toUInt16
    [SinterSlot.aluImm .sub64 c 0 i.toUInt32,
     .brCond c (if i == 6 then 14 else c) 0 0 (7+i).toUInt16 0 0 (17+i).toUInt16]
  let defs := (List.range 8).flatMap fun i =>
    [SinterSlot.const64 .i64 (8+i).toUInt16 i.toUInt64,.br (15+i).toUInt16 0 0 (24+i).toUInt16]
  let uses := (List.range 8).map fun i =>
    SinterSlot.br 23 (1+i).toUInt16 1 (32+i).toUInt16
  let blocks := (List.range 23).map fun i =>
    let p := if i < 15 then 2*i else 30+(i-15)
    (⟨p.toUInt32,(p + if i < 15 then 2 else 1).toUInt32,0,
       if i == 0 then 1 else 0,(17+i).toUInt16⟩ : SinterBlock)
  SinterFunc.ofSlots "eightArms" 1 .i64
    (Array.replicate 17 .i64 ++ Array.replicate 24 .tok)
    (blocks ++ [(⟨38,39,9,1,40⟩ : SinterBlock)]).toArray
    (tests ++ defs ++ uses ++ [SinterSlot.ret .i64 16 40]).toArray
    #[0,8,9,10,11,12,13,14,15,16]

def testModule : SinterModule := { funcs := #[diamond], entryFunc := 0 }

/- All eight bounding intervals cover PC 29. Even allowing a dying
input to supply the result color cannot fit these hulls in two GPRs. -/
set_option maxRecDepth 131072 in
theorem hullPressure :
    let intervals := (computeLiveIntervals diamond).1
    checkModuleWf testModule &&
      (List.range 8).all fun i =>
        intervals[8+i]!.any fun (lo,hi) => lo < 29 && 29 < hi := by decide +kernel

set_option maxRecDepth 131072 in
theorem optimalDiamond :
    let p := linearScanAlloc diamond 2
    p.numSpills == 0 && p.numPhysUsed == 2 && checkAllocNonAliasing diamond p 2 &&
      (List.range 8).all fun i =>
        match evalModule 20 testModule [i.toUInt64] #[] with
        | some (.returned v _ _) => i.toUInt64 == v
        | _ => false := by
    rw [evalModule_eq_indexed]
    decide +kernel

set_option maxRecDepth 131072 in
theorem stackDiamond :
    let p := linearScanAlloc diamond 0
    p.numSpills == 2 && checkAllocNonAliasing diamond p 0 &&
      (List.range 8).all fun i => p.locOf (8+i).toUInt16 == .spill 0 := by decide +kernel

-- Pressure above two registers forces a spill in this straight line.
private def peak := SinterFunc.ofSlots "peak" 2 .i64
  #[.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64] #[⟨0,4,0,2,2⟩]
  #[.aluImm .add64 3 0 1, .alu .add64 4 3 0, .alu .add64 5 4 1,
    .ret .i64 5 2] #[0,1]

private def inGpr : RegLoc → Bool
  | .physGpr _ => true
  | _ => false

set_option maxRecDepth 131072 in
theorem spillAcrossPeak :
    let p := linearScanAlloc peak 2
    let m : SinterModule := { funcs := #[peak], entryFunc := 0 }
    checkAllocNonAliasing peak p 2 && p.numSpills > 0 &&
      match evalModule 4 m [19,3] #[] with
      | some (.returned v _ _) => v == 42
      | _ => false := by
    rw [evalModule_eq_indexed]
    decide +kernel

-- The two reads at slot zero must both see the later read at slot one.
-- Killing the first occurrence or reversing the entry tie changes the
-- eviction list or forces a reload in the next slot.
private def repeated := SinterFunc.ofSlots "repeated" 2 .i64
  #[.i64,.i64,.tok,.i64,.i64,.i64] #[⟨0,4,0,2,2⟩]
  #[.alu .add64 3 0 0, .alu .add64 4 3 0, .alu .add64 5 4 1,
    .ret .i64 5 2] #[0,1]

set_option maxRecDepth 131072 in
theorem repeated_operand_plan :
    let f := analyze repeated
    let p := Min.plan repeated f f.toTree 2 2 true
    f.operands.regs = #[0,0,3,3,0,4,4,1,5,5] ∧
    f.operands.offsets = #[0,2,3,5,6,8,9,10,10] ∧
    p.entry = #[#[(1,2),(0,0)]] ∧
    p.steps[0]!.map (fun s => (s.evict,s.load)) = [([1],[]),([],[]),([],[]),([],[])] ∧
    p.cold = #[false,true,false,false,false,false] ∧
    Min.coldHomes (Min.loops f f.toTree) repeated f f.toTree 2 = p.cold ∧
    checkAllocNonAliasing repeated (linearScanAlloc repeated 2) 2 = true := by decide +kernel

-- The countdown is the farthest of three entry arguments. It
-- reloads on the edge to the header and stays resident on the latch.
private def countdown := SinterFunc.ofSlots "countdown" 3 .i64
  #[.i64,.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64,.tok,.tok,.tok]
  #[⟨0,2,0,3,3⟩,⟨2,4,5,2,9⟩,⟨4,7,0,0,10⟩,⟨7,8,0,0,11⟩]
  #[.alu .add64 4 2 1, .br 1 3 2 3, .observePt 1 9,
    .brCond 5 2 0 0 3 0 0 9, .alu .add64 8 5 6, .aluImm .sub64 7 5 1,
    .br 1 7 2 10, .ret .i64 6 11] #[0,1,2,0,4,5,6,7,8]

set_option maxRecDepth 131072 in
theorem preheaderReload :
    let f := countdown
    let p := linearScanAlloc f 2
    let flow := analyze f
    let w := (Min.plan f flow (dominators flow) 2 2).entry[0]!
    let m : SinterModule := { funcs := #[f], entryFunc := 0 }
    checkModuleWf m && checkAllocNonAliasing f p 2 &&
      (Min.entryUse w 0).isNone && Min.entryUse w 1 == some 0 && Min.entryUse w 2 == some 0 &&
      p.locOf 0 == .spill 0 && inGpr (p.locOf 5) && inGpr (p.locOf 6) &&
      scheduleParallelMoves p p [0,4] [5,6] false == [.copy 0 5] &&
      scheduleParallelMoves p p [7,8] [5,6] false == [] &&
      match evalModule 40 m [3,17,19] #[] with
      | some (.returned v _ snaps) => v == 42 && snaps.length == 4
      | _ => false := by
    rw [evalModule_eq_indexed]
    decide +kernel

/-- Self-loop (`1 -> 1`) carrying both a block parameter (`r3`) and an outer loop-invariant
    value (`r0`, defined in block 0) across the back-edge, plus an exit reading `r3`. -/
private def selfLoop := SinterFunc.ofSlots "self_loop" 2 .i64
  #[.i64,.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok]
  #[⟨0,1,0,2,2⟩, ⟨1,5,2,2,5⟩, ⟨5,6,0,0,8⟩]
  #[.br 1 0 2 2,
    .observePt 1 5,
    .alu .add64 6 4 0,
    .aluImm .sub64 7 3 1,
    .brCond 7 1 4 2 2 0 0 5,
    .ret .i64 6 8]
  #[0,1,3,4,7,6]

set_option maxRecDepth 131072 in
theorem selfLoopLivenessAndAlloc :
    let m : SinterModule := { funcs := #[selfLoop], entryFunc := 0 }
    let flow := analyze selfLoop
    let pX := linearScanAlloc selfLoop 10
    let pA := linearScanAlloc selfLoop 16 16
    checkModuleWf m &&
      flow.ins[1]!.mem 0 && flow.outs[1]!.mem 0 && flow.outs[1]!.mem 6 &&
      !flow.ins[1]!.mem 3 && !flow.ins[1]!.mem 4 &&
      checkAllocNonAliasing selfLoop pX 10 && checkAllocNonAliasing selfLoop pA 16 16 &&
      savedGprs pX [0,1,2,3] == [] &&
      (match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
       | some (x,wx), some (a,wa) => checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
       | _, _ => false) &&
      match evalModule 40 m [5, 10] #[] with
      | some (.returned v _ _) => v == 35
      | _ => false := by
    rw [evalModule_eq_indexed]
    decide +kernel

/-- Out-of-order unreachable component (`blk 2 -> blk 1`, with `blk 1` numerically before `blk 2`):
    `blk 2` defines `r2`, `blk 1` uses `r2` alongside a simultaneously live `r3`.
    RPO ordering over unreachable components ensures `r2` is colored before `blk 1` so `r2` and `r3`
    never alias. -/
private def unreachableOutOfOrder := SinterFunc.ofSlots "unreach_ooo" 1 .i64
  #[.i64,.tok,.i64,.i64,.i64,.tok,.tok]
  #[⟨0,1,0,1,1⟩, ⟨1,5,0,0,5⟩, ⟨5,7,0,0,6⟩]
  #[.ret .i64 0 1,
    .observePt 1 5,
    .const64 .i64 3 7,
    .alu .add64 4 2 3,
    .ret .i64 4 5,
    .const64 .i64 2 99,
    .br 1 0 0 6]
  #[0]

set_option maxRecDepth 131072 in
theorem unreachableOutOfOrderNonAliasing :
    let m : SinterModule := { funcs := #[unreachableOutOfOrder], entryFunc := 0 }
    let pX := linearScanAlloc unreachableOutOfOrder 10
    let pA := linearScanAlloc unreachableOutOfOrder 16 16
    checkModuleWf m &&
      checkAllocNonAliasing unreachableOutOfOrder pX 10 &&
      checkAllocNonAliasing unreachableOutOfOrder pA 16 16 &&
      pX.locOf 2 != pX.locOf 3 &&
      pA.locOf 2 != pA.locOf 3 &&
      (match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
       | some (x,wx), some (a,wa) => checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
       | _, _ => false) := by decide +kernel

set_option maxRecDepth 65536 in
/-- Leaf functions on x86-64 (`ng = 10` and `ng = 9`) allocate caller-saved GPRs (`4..9`)
    before callee-saved GPRs (`0..3`), emitting zero `PUSH`/`POP` callee saves. -/
theorem leafUsesCallerSavedZeroPushes :
    let p10 := linearScanAlloc sampleFinalizeFunc 10
    let p9  := linearScanAlloc sampleFinalizeFunc 9
    savedGprs p10 [0,1,2,3] == [] &&
    savedGprs p9  [0,1,2,3] == [] &&
    (X64.emitPrologue sampleFinalizeFunc p10).view == [] &&
    (X64.emitPrologue sampleFinalizeFunc p9).view == [] := by decide +kernel

private def graph (pred succ : Array (List Nat)) : FlowFlat :=
  ⟨⟨buildTree pred succ,#[],#[],pred,succ,#[],#[],#[],{}⟩,0,by decide,#[],#[]⟩

/-- Three nested loops. The innermost loop has two latches, which must
    not be counted as two independent levels of nesting. Block 8 is dead. -/
private def nested : FlowFlat :=
  let succ := #[[1], [2,7], [3,6], [4,5], [3], [3,2], [1], [], [3]]
  let pred := #[[], [0,6], [1,5], [2,4,5,8], [3], [3], [2], [1], []]
  graph pred succ

theorem tooth_nested_weights :
    blockWeights (Min.loops nested (dominators nested)).depth =
      #[1,8,64,512,512,512,8,1,1] := by decide +kernel

-- Both entries to the cycle bypass the other node. Neither is a natural
-- header. Two predecessors outside the reachable subgraph stay unmarked.
theorem tooth_irreducible :
    let flow := graph #[[],[0,2,3],[0,1,4],[],[]] #[[1,2],[2],[1],[1],[2]]
    let ls := Min.loops flow (dominators flow)
    ls.depth = #[0,0,0,0,0] ∧ ls.heads = #[false,false,false,false,false] := by decide +kernel

-- The nested back edges carry the third word even though r128 is read
-- only after the outer loop. Argument definitions stop at the entry.
private def multiword (n : Nat) :=
  SinterFunc.ofSlots "multiword" 3 .i64 (Array.replicate 130 .i64)
    (#[⟨0,1,0,3,1⟩] ++ Array.replicate (n-1) ⟨0,1,0,0,1⟩) #[] #[0,64,128]

set_option maxRecDepth 8192 in
theorem multiword_nested :
    let f := analyzeWithSlices (multiword 6) #[
      [.br 1 0 0 1], [.brCond 64 2 0 0 5 0 0 1], [.brCond 0 3 0 0 4 0 0 1],
      [.br 2 0 0 1], [.br 1 0 0 1], [.ret .i64 128 1]]
    let a : List VReg := [128,64,0]
    f.ins.map (·.foldSetBits (fun xs x => x :: xs) []) = #[[],a,a,a,a,[128]] ∧
      f.outs.map (·.foldSetBits (fun xs x => x :: xs) []) = #[a,a,a,a,a,[]] := by decide +kernel

-- The two entries to the SCC require general dataflow. A competing
-- definition in the disconnected block must not leak onto either path.
set_option maxRecDepth 8192 in
theorem multiword_two_entries :
    let f := analyzeWithSlices (multiword 4) #[
      [.brCond 0 1 0 0 2 0 0 1], [.mov .i64 2 64,.br 2 0 0 1],
      [.mov .i64 3 128,.br 1 0 0 1], [.const64 .i64 4 0,.ret .i64 4 1]]
    let a : List VReg := [128,64]
    f.ins.map (·.foldSetBits (fun xs x => x :: xs) []) = #[[],a,a,[]] ∧
      f.outs.map (·.foldSetBits (fun xs x => x :: xs) []) = #[a,a,a,[]] := by decide +kernel

-- The last read of r1 unlocks the earlier r0 → r1 before r4 → r5.
-- Two independent spill cycles use the temporary in their own bank.
theorem tooth_copy_priority :
    let p : AllocPlan := {
      numPhysUsed := 6, numSimdUsed := 1, numSpills := 2, numSpill128 := 1,
      locs := #[.physGpr 0,.physGpr 1,.physGpr 2,.physGpr 3,.physGpr 4,.physGpr 5,
                .spill 0,.spill 1,.physSimd 0,.spill128 0,.erased], liveAtObs := [] }
    let xs : List VReg := [0,1,1,4,6,7,8,9,0,1]
    let ys : List VReg := [1,2,3,5,7,6,9,8,0,10]
    scheduleParallelMoves p p xs ys false =
      [.copy 1 2,.copy 1 3,.copy 0 1,.copy 4 5,.save 6,.copy 7 6,.restore 7] ∧
    scheduleParallelMoves p p xs ys true = [.save 8,.copy 9 8,.restore 9] := by decide +kernel

end Sinter.Backend.TreeScan.Tests
