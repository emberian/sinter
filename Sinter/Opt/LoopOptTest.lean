-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.LoopOpt

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
namespace Sinter.Opt.LoopOpt.Test
open Sinter.Ir

-- 0 -> 1(i) -> 2 -> 3 -> 1(i+1). Both tests can exit at 4.
def sample (first : SinterSlot := .const64 .i64 5 40)
    (guard : CmpCond := .ult) (use : CmpCond := .uge)
    (left : UInt16 := 2) (right : UInt16 := 4) (width := false) : SinterFunc :=
  SinterFunc.ofSlots "bounded" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.i64,.i64,.i64,.tok,.i64,.tok,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,6,2,1,4⟩,⟨6,8,0,0,8⟩,⟨8,10,0,0,10⟩,⟨10,11,0,0,12⟩]
    #[.br 1 1 1 2, first, .aluImm .add64 6 5 2, .observePt 7 4, .cmp guard false 7 3 0,
      .brCond 7 left 0 0 right 0 0 4, .cmp use width 9 3 0, .brCond 9 4 0 0 3 0 0 8,
      .aluImm .add64 11 3 1, .br 1 3 1 10, .ret .i64 6 12] #[0,1,3,11]

def single (f : SinterFunc) : SinterModule := ⟨#[f],0,ByteArray.empty⟩

def result (m : SinterModule) (args : List UInt64) (a : Mem := #[]) :=
  match evalModule 64 m args a with
  | some (.returned z _ snaps) => some (z,snaps.map ObserveSnap.pc)
  | _ => none

def source := single (sample)
def out := loopOpt source

theorem bounded :
    checkModuleWf source = true ∧ checkModuleWf out = true ∧
    out.funcs[0]!.blocks[1]!.startOp = 3 ∧
    out.funcs[0]!.getSlot? 0 = some (.const64 .i64 5 40) ∧
    out.funcs[0]!.getSlot? 1 = some (.aluImm .add64 6 5 2) ∧
    out.funcs[0]!.getSlot? 6 = some (.const64 .i64 9 0) ∧
    out.funcs[0]!.getSlot? 7 = some (.br 3 0 0 8) ∧
    result source [2,0] = some (42,[3,3,3]) ∧ result out [2,0] = some (42,[3,3,3]) := by
  decide +kernel

theorem inverse :
    let f := optimize (sample (guard := .uge) (use := .ult) (left := 4) (right := 2))
    f.getSlot? 6 = some (.const64 .i64 9 1) ∧ f.getSlot? 7 = some (.br 4 0 0 8) := by
  decide +kernel

theorem viewLength :
    let f := sample (.viewLen 5 0 4)
    let g := optimize f
    g.getSlot? 0 = some (.viewLen 5 0 2) ∧
    checkModuleWf (single g) = true ∧
    result (single g) [1,0] #[sampleArena0] = some (sampleArena0.byteLen + 2,[3,3]) ∧
    (match evalModule 5 (single g) [0,0] #[] with
      | some (.trapped 2 _ []) => true | _ => false) = true := by
  decide +kernel

theorem invariantHeader :
    let f := sample (.sliceLoad .w64 true 5 0 1 4 8)
    let g := optimize f
    g.getSlot? 0 = some (.sliceLoad .w64 true 5 0 1 2 8) ∧
    checkModuleWf (single g) = true ∧
    result (single g) [2,0] #[sampleArena0] = result (single f) [2,0] #[sampleArena0] ∧
    (match evalModule 5 (single g) [0,0] #[] with
      | some (.trapped 2 _ []) => true | _ => false) = true ∧
    (optimize (patch f 3 (.sliceStore .w64 13 0 1 6 4 8))).getSlot? 0 = f.getSlot? 0 ∧
    (optimize (patch f 3 (.call .i64 13 14 0 0 2 4))).getSlot? 0 = f.getSlot? 0 ∧
    (optimize (patch f 3 (.atomicFence 13 .seqCst 4))).getSlot? 0 = f.getSlot? 0 := by
  decide +kernel

/-- #tooth. A different width and a join reached from both edges do not
    inherit the guard. In particular taking the false edge changes the bit. -/
theorem tooth_ambiguous :
    let f := optimize (sample (right := 2))
    let g := optimize (sample (width := true))
    f.getSlot? 6 = some (.cmp .uge false 9 3 0) ∧
    g.getSlot? 6 = some (.cmp .uge true 9 3 0) := by
  decide +kernel

def siblings : SinterFunc :=
  SinterFunc.ofSlots "siblings" 3 .i64
    #[.i64,.i64,.i64,.tok,.tok,.i64,.tok,.i64,.tok]
    #[⟨0,2,0,3,3⟩,⟨2,4,0,0,4⟩,⟨4,6,0,0,6⟩,⟨6,7,0,0,8⟩]
    #[.observePt 1 3, .brCond 2 1 0 0 2 0 0 3,
      .cmp .ult false 5 0 1,.brCond 5 2 0 0 3 0 0 4,
      .cmp .ult false 7 0 1,.brCond 7 0 0 3 3 0 0 6,
      .ret .i64 0 8] #[0,1,2]

/-- #tooth. The left sibling tested i < n but the right sibling
    can also be reached without that test. Folding here would diverge. -/
theorem tooth_sibling :
    checkModuleWf (single siblings) = true ∧
    (facts siblings (naturalLoops siblings)).any (fun c => c.guardPC == 2 && c.usePC == 4) = true ∧
    (optimize siblings).getSlot? 4 = some (.cmp .ult false 7 0 1) ∧
    result (loopOpt (single siblings)) [7,3,0] = some (7,[0]) := by
  decide +kernel

def guarded : SinterFunc :=
  SinterFunc.ofSlots "guarded" 2 .i64
    #[.i64,.i64,.tok,.tok,.i64,.tok,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,4,0,0,3⟩,⟨4,6,0,0,5⟩,⟨6,7,0,0,7⟩]
    #[.br 1 0 0 2, .observePt 7 3, .cmp .ult false 4 0 1,
      .brCond 4 2 0 0 3 0 0 3, .alu .udiv64 6 1 0, .br 1 0 0 5,
      .ret .i64 1 7] #[0,1]

/-- #tooth. The zero-trip execution returns before division by zero.
    Entering the loop still traps. Test selection independently of motion. -/
theorem tooth_zero_trip :
    let d := SinterSlot.alu .udiv64 6 1 0
    let g := loopOpt (single guarded)
    checkModuleWf g = true ∧ (Motion.read d).isNone = true ∧
    g.funcs[0]!.getSlot? 4 = some d ∧ result g [0,0] = some (0,[1]) ∧
    (match evalModule 8 g [0,1] #[] with
      | some (.trapped 1 _ [_]) => true | _ => false) = true := by
  decide +kernel

-- The redundant check is two edges and a nonempty prefix from the guard.
def distant : SinterFunc :=
  SinterFunc.ofSlots "distant" 2 .i64
    #[.i64,.i64,.tok,.i64,.tok,.i64,.tok,.tok,.i64,.i64,.tok,.i64,.tok]
    #[⟨0,1,0,2,2⟩,⟨1,4,2,1,4⟩,⟨4,5,0,0,6⟩,⟨5,8,0,0,7⟩,
      ⟨8,10,0,0,10⟩,⟨10,11,0,0,12⟩]
    #[.br 1 1 1 2,.observePt 5 4,.cmp .ult false 5 3 0,.brCond 5 2 0 0 5 0 0 4,
      .br 3 0 0 6,.aluImm .shl64 8 3 3,.cmp .ult false 9 3 0,.brCond 9 4 0 0 5 0 0 7,
      .aluImm .add64 11 3 1,.br 1 3 1 10,.ret .i64 3 12] #[0,1,3,11]

theorem transitive :
    let g := loopOpt (single distant)
    checkModuleWf (single distant) = true ∧ checkModuleWf g = true ∧
    g.funcs[0]!.getSlot? 6 = some (.const64 .i64 9 1) ∧
    g.funcs[0]!.getSlot? 7 = some (.br 4 0 0 7) ∧
    result g [2,0] = some (2,[1,1,1]) := by
  decide +kernel

/-- A `v128` SIMD sibling (modeling `sweepSegmentFunc`) that keeps vector values
    local and returns an `i64` scalar must NOT disable `loopOpt` on scalar loops
    in other functions of the same module. -/
def simdSibling : SinterFunc :=
  SinterFunc.ofSlots "simd_sibling" 1 .i64
    #[.i64, .tok, .v128, .tok, .i64]
    #[⟨0, 4, 0, 1, 1⟩]
    #[.fpSimd Sinter.Isa.FloatSimd.FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .sliceStore .w128 3 0 0 2 1 0,
      .const64 .i64 4 0,
      .ret .i64 4 3] #[0]

theorem per_function_loopOpt_with_simd_sibling :
    let m : SinterModule := ⟨#[simdSibling, sample], 1, ByteArray.empty⟩
    let o := loopOpt m
    LoopOpt.scalar simdSibling = false ∧
    LoopOpt.hiSafe simdSibling = true ∧
    o.funcs[0]!.opsSlab.data = simdSibling.opsSlab.data ∧
    o.funcs[1]!.blocks[1]!.startOp = 3 ∧
    o.funcs[1]!.getSlot? 0 = some (.const64 .i64 5 40) ∧
    o.funcs[1]!.getSlot? 6 = some (.const64 .i64 9 0) ∧
    o.funcs[1]!.getSlot? 7 = some (.br 3 0 0 8) ∧
    result o [2, 0] = some (42, [3, 3, 3]) := by
  decide +kernel

end Sinter.Opt.LoopOpt.Test
