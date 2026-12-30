/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.AeGraphReplay

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Opt.AeGraph
open Sinter.Ir Sinter.Isa.FloatSimd

/-- The type checker accepts a pair producer with an i64 destination.
    An ALU write preserves the old upper word, whereas a move copies both. -/
def upperWordExample : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "upper_word" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .aluImm .add64 3 2 0,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

/-- Mutated unsound candidate that rewrites `.aluImm .add64 3 2 0` to `.mov .i64 3 2`,
    corrupting `regsHi[3]` from `0` to `regsHi[2] = 7`. -/
def upperWordBuggyOpt : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "upper_word" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .mov .i64 3 2,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

def upperWordBuggyTrace : AeModTrace :=
  { funcs := #[{ steps := #[.id, .alg .add64ZeroR, .id, .id] }] }

/-- `#tooth`: `checkAeRewrite` rejects the upper-word-corrupting move rewrite,
    while `optimizeAeGraph` preserves exact semantics (`0` returned, not `7`). -/
theorem tooth_upper_word_mov_refused :
    checkAeRewrite upperWordExample upperWordBuggyOpt upperWordBuggyTrace = false ∧
    evalModule 4 upperWordExample [7] #[] = some (.returned 0 #[] []) ∧
    evalModule 4 upperWordBuggyOpt [7] #[] = some (.returned 7 #[] []) ∧
    evalModule 4 (optimizeAeGraph upperWordExample).1 [7] #[] = some (.returned 0 #[] []) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem tooth_strict_upper_word_refused :
    checkAeRewriteStrict upperWordExample upperWordBuggyOpt upperWordBuggyTrace = false := by
  decide +kernel

theorem upperWordExample_opt_strict :
    checkAeRewriteStrict upperWordExample (optimizeAeGraph upperWordExample).1
      (optimizeAeGraph upperWordExample).2 = true := by decide +kernel

theorem upperWordExample_universal_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph upperWordExample).1 [x] a =
    evalModule fuel upperWordExample [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ upperWordExample_opt_strict

theorem sampleDomPropMod_strict :
    checkAeRewriteStrict sampleDomPropMod (optimizeAeGraph sampleDomPropMod).1
      (optimizeAeGraph sampleDomPropMod).2 = true := by decide +kernel

theorem sampleDomPropMod_universal_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph sampleDomPropMod).1 [x] a =
    evalModule fuel sampleDomPropMod [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ sampleDomPropMod_strict

theorem sampleAeSrcMod_strict :
    checkAeRewriteStrict sampleAeSrcMod (optimizeAeGraph sampleAeSrcMod).1
      (optimizeAeGraph sampleAeSrcMod).2 = true := by decide +kernel

theorem sampleAeSrcMod_universal_equiv (x : UInt64) (a : ArenaView) :
    evalModule 16 (optimizeAeGraph sampleAeSrcMod).1 [x] #[a] =
    evalModule 16 sampleAeSrcMod [x] #[a] :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ sampleAeSrcMod_strict

/-- The optimizer coalesces the masks here. It does not propagate that
    equality into the two different address registers in this trace. -/
theorem sampleAeSrcMod_trace :
    (optimizeAeGraph sampleAeSrcMod).2.funcs[0]!.steps =
      #[.id, .alg (.maskCoalesce64 255 65535), .id, .id, .id, .id] := rfl

theorem sampleAeSrcMod_result (x : UInt64) (a : ArenaView) :
    let v := a.readMasked .w64 true (x &&& 255) 0
    evalModule 16 (optimizeAeGraph sampleAeSrcMod).1 [x] #[a] = some (.returned (v+v) #[a] []) := by
  rw [sampleAeSrcMod_universal_equiv]
  have h : evalModule 16 sampleAeSrcMod [x] #[a] = some (.returned
      (a.readMasked .w64 true ((x &&& 255) &&& 65535) 0 +
       a.readMasked .w64 true (x &&& 255) 0) #[a] []) := by
    change runSteps 16 sampleAeSrcMod
      (Strict.state 0 0 0 #[x,0,0,0,0,0,0] #[] [] #[a] []) = _
    have id0 : sampleAeSrcMod.entryFunc = 0 := rfl
    have h0 : sampleAeSrcMod.funcs[0].getSlot? 0 = some (.aluImm .and64 2 0 255) := rfl
    have h1 : sampleAeSrcMod.funcs[0].getSlot? 1 = some (.aluImm .and64 3 2 65535) := rfl
    have h2 : sampleAeSrcMod.funcs[0].getSlot? 2 = some (.sliceLoad .w64 true 4 0 3 1 0) := rfl
    have h3 : sampleAeSrcMod.funcs[0].getSlot? 3 = some (.sliceLoad .w64 true 5 0 2 1 0) := rfl
    have h4 : sampleAeSrcMod.funcs[0].getSlot? 4 = some (.alu .add64 6 4 5) := rfl
    have h5 : sampleAeSrcMod.funcs[0].getSlot? 5 = some (.ret .i64 6 1) := rfl
    have hf : 0 < sampleAeSrcMod.funcs.size := by decide
    have hb : 0 < sampleAeSrcMod.funcs[0].blocks.size := by decide +revert
    have hw : (MemWidth.w64 == MemWidth.w128) = false := rfl
    have hv : 0 < #[a].size := by simp
    simp only [runSteps, stepState, stepWith, Strict.state, id0, UInt16.toNat_zero, hf, hb, ↓reduceDIte,
      UInt32.reduceToNat, UInt32.reduceAdd, h0,h1,h2,h3,h4,h5, hv, hw, Bool.false_eq_true, ↓reduceIte,
      evalAlu]
    rfl
  rw [h, uint64_and_assoc]
  rfl

/-- The two loads really use the same register here. Exercise load GVN,
    canonical substitution into addition, and a following token change. -/
def doubleWord : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "double_word" 1 .i64
    #[.i64,.tok,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceLoad .w64 true 3 0 0 1 0,
      .alu .add64 4 2 3,
      .sliceStore .w64 5 0 0 4 1 0,
      .ret .i64 4 5] #[0]] }

theorem doubleWord_strict :
    (optimizeAeGraph doubleWord).2.funcs[0]!.steps[1]! = .tokLoadGvn 0 ∧
    checkAeRewriteStrict doubleWord (optimizeAeGraph doubleWord).1
      (optimizeAeGraph doubleWord).2 = true := by decide +kernel

theorem doubleWord_result (x : UInt64) (a : ArenaView) :
    let v := a.readMasked .w64 true x 0
    evalModule 5 (optimizeAeGraph doubleWord).1 [x] #[a] =
      some (.returned (v+v) #[a.writeMasked .w64 x 0 (v+v)] []) := by
  rw [checkAeRewrite_evalModule_sound _ _ _ _ _ _ doubleWord_strict.2]
  change runSteps 5 doubleWord (Strict.state 0 0 0 #[x,0,0,0,0,0] #[] [] #[a] []) = _
  have h : doubleWord.entryFunc = 0 := rfl
  have h0 : doubleWord.funcs[0].getSlot? 0 = some (.sliceLoad .w64 true 2 0 0 1 0) := rfl
  have h1 : doubleWord.funcs[0].getSlot? 1 = some (.sliceLoad .w64 true 3 0 0 1 0) := rfl
  have h2 : doubleWord.funcs[0].getSlot? 2 = some (.alu .add64 4 2 3) := rfl
  have h3 : doubleWord.funcs[0].getSlot? 3 = some (.sliceStore .w64 5 0 0 4 1 0) := rfl
  have h4 : doubleWord.funcs[0].getSlot? 4 = some (.ret .i64 4 5) := rfl
  have hf : 0 < doubleWord.funcs.size := by decide
  have hb : 0 < doubleWord.funcs[0].blocks.size := by decide +revert
  have hw : (MemWidth.w64 == MemWidth.w128) = false := rfl
  have hv : 0 < #[a].size := by simp
  simp only [runSteps, stepState, stepWith, Strict.state, h, UInt16.toNat_zero, hf, hb, ↓reduceDIte,
    UInt32.reduceToNat, UInt32.reduceAdd, h0,h1,h2,h3,h4, hv, hw, Bool.false_eq_true, ↓reduceIte,
    evalAlu]
  rfl

theorem tooth_strict_load_across_store :
    checkAeRewriteStrict sampleIllegalAcrossStoreSrc sampleIllegalAcrossStoreOpt
      sampleIllegalAcrossStoreTrace = false := by decide +kernel

/-- A pair producer really can have a nonzero upper word. Duplicating it
    with a vector move preserves both halves. -/
def pairGvn : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "pair_gvn" 1 .i64
    #[.i64,.tok,.v128,.v128,.i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .fpSimd FpSimdOp.v128FromPair64.code 3 0 0 noReg 0,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

theorem pairGvn_strict :
    (optimizeAeGraph pairGvn).2.funcs[0]!.steps[1]! = .pureGvn 0 ∧
    checkAeRewriteStrict pairGvn (optimizeAeGraph pairGvn).1
      (optimizeAeGraph pairGvn).2 = true := by decide +kernel

/-- A scalar loop copies the decremented argument back to its own header.
    Its observation records the register file on each iteration. -/
def observedLoop : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "observed_loop" 1 .i64
    #[.i64,.tok,.i64,.tok,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 1, endOp := 5, paramsOff := 1, paramsCnt := 1, tokParam := 3 },
      { startOp := 5, endOp := 6, paramsOff := 4, paramsCnt := 1, tokParam := 7 }]
    #[.br 1 0 1 1,
      .observePt 27 3,
      .aluImm .add64 4 2 0,
      .aluImm .sub64 5 4 1,
      .brCond 4 1 2 1 2 3 1 3,
      .ret .i64 6 7] #[0,2,5,4,6]] }

theorem observedLoop_strict :
    (optimizeAeGraph observedLoop).2.funcs[0]!.steps[2]! = .alg .add64ZeroR ∧
    checkAeRewriteStrict observedLoop (optimizeAeGraph observedLoop).1
      (optimizeAeGraph observedLoop).2 = true := by decide +kernel

theorem observedLoop_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph observedLoop).1 [x] a =
      evalModule fuel observedLoop [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ observedLoop_strict.2

set_option maxRecDepth 65536 in
theorem diamond_strict :
    (optimizeAeGraph diamond).2.funcs[0]!.steps[5]! = .pureGvn 1 ∧
    (optimizeAeGraph diamond).1.funcs[0]!.getSlot? 5 = some (.mov .i64 7 3) ∧
    checkAeRewriteStrict diamond (optimizeAeGraph diamond).1
      (optimizeAeGraph diamond).2 = true := by decide +kernel

theorem diamond_equiv (k : Nat) (xs : List UInt64) (a : Array ArenaView) :
    evalModule k (optimizeAeGraph diamond).1 xs a = evalModule k diamond xs a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ diamond_strict.2.2

/-- Multi-function module whose entry contains `.call` alongside a `v128` SIMD
    sibling (modeling `sweepSegmentFunc`): `optimizeAeGraph` optimizes the
    `.call`-bearing entry (mask coalescing + constant fold) and
    `checkAeRewriteStrict` verifies the whole module with zero bailout. -/
def multiCallSimd : SinterModule :=
  let simdFn := SinterFunc.ofSlots "simd_sibling" 1 .i64
    #[.i64, .tok, .v128, .i64]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .const64 .i64 3 1,
      .ret .i64 3 1] #[0]
  let entryFn := SinterFunc.ofSlots "caller_entry" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.call .i64 2 3 0 0 1 1,
      .const64 .i64 4 0,
      .aluImm .and64 5 2 0xFF,
      .aluImm .and64 6 5 0x0F,
      .ret .i64 6 3] #[0]
  { entryFunc := 1, funcs := #[simdFn, entryFn] }

set_option maxRecDepth 65536 in
theorem multiCallSimd_strict :
    (optimizeAeGraph multiCallSimd).2.funcs[1]!.steps[3]! = .alg (.maskCoalesce64 0xFF 0x0F) ∧
    (optimizeAeGraph multiCallSimd).1.funcs[1]!.getSlot? 3 = some (.aluImm .and64 6 2 0x0F) ∧
    checkAeRewriteStrict multiCallSimd (optimizeAeGraph multiCallSimd).1
      (optimizeAeGraph multiCallSimd).2 = true := by decide +kernel

theorem multiCallSimd_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph multiCallSimd).1 [x] a =
      evalModule fuel multiCallSimd [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ multiCallSimd_strict.2.2

private def scalarFolds : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "scalar_folds" 1 .i64
    #[.i64,.tok,.i64,.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64]
    #[⟨0,10,0,1,1⟩]
    #[.aluImm .add64 2 0 16, .aluImm .add64 4 0 24,
      .sliceLoad .w64 true 3 0 2 1 8, .sliceStore .w64 5 0 4 3 1 8,
      .aluImm .lshr64 6 3 1, .const64 .i64 9 130, .aluImm .shl64 7 6 1,
      .aluImm .or64 8 7 1, .alu .lshr64 10 8 9, .ret .i64 10 5] #[0]] }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem scalarFolds_strict :
    let (m,t) := optimizeAeGraph scalarFolds
    m.funcs[0]!.getSlot? 2 = some (.sliceLoad .w64 true 3 0 0 1 24) ∧
    m.funcs[0]!.getSlot? 3 = some (.sliceStore .w64 5 0 0 3 1 32) ∧
    m.funcs[0]!.getSlot? 7 = some (.aluImm .or64 8 3 1) ∧
    m.funcs[0]!.getSlot? 8 = some (.aluImm .lshr64 10 8 2) ∧
    checkAeRewriteStrict scalarFolds m t = true := by decide +kernel

end Sinter.Opt.AeGraph
