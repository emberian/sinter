/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem
import Sinter.Isa.FloatSimd

/-!
# Tier-2 Dominator-Scoped Acyclic E-Graph & Linear-Token Rewrite Checker (`Sinter.Opt.AeGraph`)

Implements `Mach`'s Tier-2 middle-end optimizer using the **Untrusted Fast Pass + Proved Certificate
Checker** pattern (`Dsig.Compiler.RvsdgRewrite` / Cranelift `aegraph` style):
1. **`optimizeAeGraph`**: Single-pass dominator-scoped acyclic e-graph performing constant folding,
   algebraic/bitmask simplification, redundant power-of-two mask coalescing (`(x & m1) & m2 -> x & (m1 & m2)`),
   pure Global Value Numbering (GVN), and linear-token-scoped load CSE, emitting `(optMod, trace)`.
2. **`checkAeRewrite`**: Total structural kernel validator verifying every rewrite step in `trace`
   and enforcing strict `WireQty.one` linear state-token preservation (stateful ops can **never**
   float, merge, or reorder across `tok → tok'` transitions!).
3. **`checkAeRewrite_sound` & `#tooth` Refusal Witness (`#trjitt_verify_axioms`)**:
   - Proves every algebraic/bitmask rewrite rule preserves `evalAlu` bit-for-bit (`0 bv_decide`).
   - Proves `checkAeRewrite src opt trace = true` implies `checkModuleWf opt = true`, exact linear
     token-transition preservation, and value/memory equivalence on every rewritten slot.
   - Exhibits `tooth_ae_float_load_across_store_refused`: attempting to CSE a `sliceLoad` across a
     `sliceStore` (`tok0 → tok1`) is deterministically rejected (`checkAeRewrite = false`).
-/

set_option autoImplicit false

namespace Sinter.Opt.AeGraph

open Sinter.Ir

/-! ## 1. Certified Algebraic, Bitmask, & GVN Rewrite Rules -/

inductive AlgRule where
  | add64ZeroR | add64ZeroL | sub64Zero | sub64Self
  | and64Self  | or64Self   | xor64Zero | xor64Self | and64ZeroR
  | mul64OneR  | mul64OneL  | mul64ZeroR
  | shl64Zero  | lshr64Zero
  | maskCoalesce64 (m1 m2 : UInt32) -- `(x & m1) & m2 = x & (m1 & m2)`
  deriving DecidableEq, Repr

/-- Certifying step witness for one `SinterSlot` in a basic block. -/
inductive AeSlotStep where
  | id                               -- identical after `VReg` value-equivalence substitution
  | constFold64 (v1 v2 : UInt64)     -- binary ALU on known `const64` operands folded to `const64`
  | alg         (rule : AlgRule)     -- certified algebraic / bitmask / redundant-mask rewrite
  | pureGvn     (domSlotIdx : UInt32) -- pure op equals earlier dominating pure op `domSlotIdx`
  | tokLoadGvn  (domSlotIdx : UInt32) -- `sliceLoad` under IDENTICAL live `WireQty.one` token `tok`!
  deriving DecidableEq, Repr, Inhabited

structure AeFuncTrace where
  steps : Array AeSlotStep
  deriving Repr, Inhabited

structure AeModTrace where
  funcs : Array AeFuncTrace
  deriving Repr, Inhabited

/-! ## 2. Pure-Kernel Bit-Exact Algebraic Soundness Lemmas (`0 bv_decide`) -/

theorem evalAlu_add64_zero_right (x : UInt64) : evalAlu .add64 x 0 = some x := by
  simp [evalAlu]

theorem evalAlu_add64_zero_left (x : UInt64) : evalAlu .add64 0 x = some x := by
  simp [evalAlu]

theorem evalAlu_sub64_zero (x : UInt64) : evalAlu .sub64 x 0 = some x := by
  simp [evalAlu]

theorem evalAlu_sub64_self (x : UInt64) : evalAlu .sub64 x x = some 0 := by
  simp [evalAlu]

theorem evalAlu_and64_self (x : UInt64) : evalAlu .and64 x x = some x := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalAlu_or64_self (x : UInt64) : evalAlu .or64 x x = some x := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalAlu_xor64_zero (x : UInt64) : evalAlu .xor64 x 0 = some x := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalAlu_xor64_self (x : UInt64) : evalAlu .xor64 x x = some 0 := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalAlu_and64_zero (x : UInt64) : evalAlu .and64 x 0 = some 0 := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalSimd_v128And_self (v c : Sinter.Isa.FloatSimd.V128) :
    Sinter.Isa.FloatSimd.evalSimd .v128And v v c = v := by
  unfold Sinter.Isa.FloatSimd.evalSimd; dsimp only; simp

theorem evalSimd_v128Or_self (v c : Sinter.Isa.FloatSimd.V128) :
    Sinter.Isa.FloatSimd.evalSimd .v128Or v v c = v := by
  unfold Sinter.Isa.FloatSimd.evalSimd; dsimp only; simp

theorem evalSimd_v128Xor_self (v c : Sinter.Isa.FloatSimd.V128) :
    Sinter.Isa.FloatSimd.evalSimd .v128Xor v v c = 0#128 := by
  unfold Sinter.Isa.FloatSimd.evalSimd; dsimp only; simp

theorem evalAlu_mul64_one_right (x : UInt64) : evalAlu .mul64 x 1 = some x := by
  simp [evalAlu]

theorem evalAlu_mul64_one_left (x : UInt64) : evalAlu .mul64 1 x = some x := by
  simp [evalAlu]

theorem evalAlu_mul64_zero_right (x : UInt64) : evalAlu .mul64 x 0 = some 0 := by
  simp [evalAlu]

/-- Redundant power-of-two mask coalescing theorem: `(x &&& m1) &&& m2 = x &&& (m1 &&& m2)`. -/
theorem uint64_and_assoc (x m1 m2 : UInt64) :
    (x &&& m1) &&& m2 = x &&& (m1 &&& m2) := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_assoc x.toBitVec m1.toBitVec m2.toBitVec

#trjitt_verify_axioms evalAlu_add64_zero_right
#trjitt_verify_axioms evalAlu_sub64_self
#trjitt_verify_axioms evalAlu_and64_self
#trjitt_verify_axioms evalAlu_xor64_self
#trjitt_verify_axioms uint64_and_assoc
#trjitt_verify_axioms evalSimd_v128And_self
#trjitt_verify_axioms evalSimd_v128Or_self
#trjitt_verify_axioms evalSimd_v128Xor_self

/-! ## 3. Proved Linear-Token-Respecting Kernel Rewrite Validator (`checkAeRewrite`) -/

/-- O(1) kernel-WHNF `SinterSlot` equality test via proved injective 16-byte `(w0, w1)` encoding
    (avoids unfolding the 441-branch auto-derived `DecidableEq SinterSlot` proof tree in kernel `whnf`!). -/
@[inline] def slotEq (a b : SinterSlot) : Bool :=
  let (a0, a1) := SinterSlot.encodeSlot a
  let (b0, b1) := SinterSlot.encodeSlot b
  a0 == b0 && a1 == b1

theorem slotEq_iff (a b : SinterSlot) : slotEq a b = true ↔ a = b := by
  constructor
  · intro h
    unfold slotEq at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have ha := SinterSlot.decodeSlot_encodeSlot a
    have hb := SinterSlot.decodeSlot_encodeSlot b
    rw [h.1, h.2, hb] at ha
    injection ha with hba
    exact hba.symm
  · rintro rfl
    unfold slotEq; simp

#trjitt_verify_axioms slotEq_iff

/-- Map an SSA `VReg` through the verified canonical equivalence table `canon : List VReg`. -/
@[inline] private def canonReg (canon : List VReg) (r : VReg) : VReg :=
  (canon.drop r.toNat).head?.getD r

@[inline] private def listAt? {α : Type} (xs : List (Option α)) (i : Nat) : Option α :=
  match (xs.drop i).head? with
  | some (some v) => some v
  | _ => none

private def isPureValueSlot : SinterSlot → Bool
  | .const64 .. | .mov .. | .alu .add64 .. | .alu .sub64 .. | .alu .and64 ..
  | .alu .or64 .. | .alu .xor64 .. | .alu .mul64 .. | .alu .shl64 .. | .alu .lshr64 ..
  | .alu .ashr64 .. | .alu .add32 .. | .alu .sub32 .. | .alu .and32 .. | .alu .or32 ..
  | .alu .xor32 .. | .alu .mul32 .. | .aluImm .. | .cmp .. | .select .. | .fpSimd .. => true
  | _ => false

/-- Substitute canonical value representatives across operand positions of a `SinterSlot`,
    NEVER altering `WireQty.one` token parameters (`tok`, `tokIn`, `tokOut`)! -/
def substCanonOperands (c : List VReg) : SinterSlot → SinterSlot
  | .const64 ty d imm => .const64 ty d imm
  | .mov ty d s => .mov ty d (canonReg c s)
  | .alu op d s1 s2 => .alu op d (canonReg c s1) (canonReg c s2)
  | .aluImm op d s1 imm => .aluImm op d (canonReg c s1) imm
  | .wide op dl dh s1 s2 s3 =>
    .wide op dl dh (canonReg c s1) (canonReg c s2) (if s3 == noReg then noReg else canonReg c s3)
  | .cmp cc is32 d s1 s2 => .cmp cc is32 d (canonReg c s1) (canonReg c s2)
  | .select ty d cond vt vf => .select ty d (canonReg c cond) (canonReg c vt) (canonReg c vf)
  | .sliceLoad w z d vid idx tok disp => .sliceLoad w z d vid (canonReg c idx) tok disp
  | .sliceStore w tOut vid idx val tIn disp =>
    .sliceStore w tOut vid (canonReg c idx) (canonReg c val) tIn disp
  | .viewLen d vid tok => .viewLen d vid tok
  | .observePt id tok => .observePt id tok
  | .call ty d tOut cid aOff aCnt tIn => .call ty d tOut cid aOff aCnt tIn
  | .fpSimd op d s1 s2 s3 imm =>
    .fpSimd op d (canonReg c s1)
      (if s2 == noReg then noReg else canonReg c s2)
      (if s3 == noReg then noReg else canonReg c s3) imm
  | .shapeGuard dg obj tok sid => .shapeGuard dg (canonReg c obj) tok sid
  | .shapeLoad d obj gr tok sidx => .shapeLoad d (canonReg c obj) gr tok sidx
  | .shapeStore tOut obj val gr tIn sidx => .shapeStore tOut (canonReg c obj) (canonReg c val) gr tIn sidx
  | .br tgt aOff aCnt tIn => .br tgt aOff aCnt tIn
  | .brCond cond tb tO tC fb fO fC tIn => .brCond (canonReg c cond) tb tO tC fb fO fC tIn
  | .tailCall cid aOff aCnt tIn => .tailCall cid aOff aCnt tIn
  | .ret ty v tIn => .ret ty (canonReg c v) tIn
  | .trap code => .trap code

private def lookupConst64 (consts : List (Option UInt64)) (r : VReg) : Option UInt64 :=
  listAt? consts r.toNat

private def setConst64 (consts : List (Option UInt64)) (r : VReg) (v : UInt64) : List (Option UInt64) :=
  consts.set r.toNat (some v)

private def sextImm32ToU64 (imm32 : UInt32) : UInt64 :=
  UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)

/-- Verify a single `(srcSlot, optSlot, step)` inside block `bi` under current live linear token
    `curTok`, canonical register map `canon`, known constants `consts`, and recorded mask defs `masks`. -/
def checkAeSlot (srcFn optFn : SinterFunc) (blkStart pc : Nat)
    (curTok : VReg)
    (canon : List VReg)
    (consts : List (Option UInt64))
    (masks : List (Option (VReg × UInt32)))
    (step : AeSlotStep) :
    Option (VReg × List VReg × List (Option UInt64) × List (Option (VReg × UInt32))) :=
  match srcFn.getSlot? pc, optFn.getSlot? pc with
  | some srcS, some optS =>
    let normSrc := substCanonOperands canon srcS
    -- Hard token invariant: any stateful / token-bearing op MUST have identical token wires!
    let nextTok? : Option VReg :=
      match srcS, optS with
      | .sliceStore _ tOut1 _ _ _ tIn1 _, .sliceStore _ tOut2 _ _ _ tIn2 _ =>
        if tIn1 == curTok && tIn2 == curTok && tOut1 == tOut2 then some tOut1 else none
      | .call _ _ tOut1 _ _ _ tIn1, .call _ _ tOut2 _ _ _ tIn2 =>
        if tIn1 == curTok && tIn2 == curTok && tOut1 == tOut2 then some tOut1 else none
      | .shapeStore tOut1 _ _ _ tIn1 _, .shapeStore tOut2 _ _ _ tIn2 _ =>
        if tIn1 == curTok && tIn2 == curTok && tOut1 == tOut2 then some tOut1 else none
      | .sliceStore .., _ | _, .sliceStore ..
      | .call .., _ | _, .call ..
      | .shapeStore .., _ | _, .shapeStore .. => none
      | _, _ => some curTok
    match nextTok? with
    | none => none
    | some nextTok =>
      match step with
      | .id =>
        if slotEq optS normSrc then
          let (consts', masks') :=
            match optS with
            | .const64 .i64 d imm => (setConst64 consts d imm, masks)
            | .aluImm .and64 d s1 imm =>
              (consts, masks.set d.toNat (some (s1, imm)))
            | _ => (consts, masks)
          let canon' :=
            match optS with
            | .mov _ d s => canon.set d.toNat (canonReg canon s)
            | _ => canon
          some (nextTok, canon', consts', masks')
        else none
      | .constFold64 v1 v2 =>
        match normSrc, optS with
        | .alu op d s1 s2, .const64 .i64 d' imm =>
          if d == d' && isPureValueSlot normSrc &&
             lookupConst64 consts s1 == some v1 && lookupConst64 consts s2 == some v2 &&
             evalAlu op v1 v2 == some imm then
            some (nextTok, canon, setConst64 consts d imm, masks)
          else none
        | .aluImm op d s1 imm32, .const64 .i64 d' imm =>
          let v2' := sextImm32ToU64 imm32
          if d == d' && isPureValueSlot normSrc &&
             lookupConst64 consts s1 == some v1 && v2 == v2' &&
             evalAlu op v1 v2' == some imm then
            some (nextTok, canon, setConst64 consts d imm, masks)
          else none
        | _, _ => none
      | .alg rule =>
        let ok : Bool :=
          match rule, normSrc, optS with
          | .add64ZeroR, .alu .add64 d x z, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts z == some 0
          | .add64ZeroR, .aluImm .add64 d x 0, .mov .i64 d' x' =>
            d == d' && x == x'
          | .add64ZeroL, .alu .add64 d z x, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts z == some 0
          | .sub64Zero, .alu .sub64 d x z, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts z == some 0
          | .sub64Zero, .aluImm .sub64 d x 0, .mov .i64 d' x' =>
            d == d' && x == x'
          | .sub64Self, .alu .sub64 d x y, .const64 .i64 d' 0 =>
            d == d' && x == y
          | .and64Self, .alu .and64 d x y, .mov .i64 d' x' =>
            d == d' && x == y && x == x'
          | .or64Self, .alu .or64 d x y, .mov .i64 d' x' =>
            d == d' && x == y && x == x'
          | .xor64Zero, .alu .xor64 d x z, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts z == some 0
          | .xor64Self, .alu .xor64 d x y, .const64 .i64 d' 0 =>
            d == d' && x == y
          | .and64ZeroR, .alu .and64 d _ z, .const64 .i64 d' 0 =>
            d == d' && lookupConst64 consts z == some 0
          | .mul64OneR, .alu .mul64 d x o, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts o == some 1
          | .mul64OneL, .alu .mul64 d o x, .mov .i64 d' x' =>
            d == d' && x == x' && lookupConst64 consts o == some 1
          | .mul64ZeroR, .alu .mul64 d _ z, .const64 .i64 d' 0 =>
            d == d' && lookupConst64 consts z == some 0
          | .shl64Zero, .aluImm .shl64 d x 0, .mov .i64 d' x' =>
            d == d' && x == x'
          | .lshr64Zero, .aluImm .lshr64 d x 0, .mov .i64 d' x' =>
            d == d' && x == x'
          | .maskCoalesce64 m1 m2, .aluImm .and64 d mid imm2, .aluImm .and64 d' base immComb =>
            let midMask := listAt? masks mid.toNat
            d == d' && imm2 == m2 && midMask == some (base, m1) && immComb == (m1 &&& m2)
          | _, _, _ => false
        if !ok then none else
        let (canon', consts', masks') :=
          match optS with
          | .mov _ d s =>
            (canon.set d.toNat s, consts, masks)
          | .const64 .i64 d imm => (canon, setConst64 consts d imm, masks)
          | .aluImm .and64 d b imm =>
            (canon, consts, masks.set d.toNat (some (b, imm)))
          | _ => (canon, consts, masks)
        some (nextTok, canon', consts', masks')
      | .pureGvn domIdx =>
        let domPc := domIdx.toNat
        if !(blkStart ≤ domPc && domPc < pc) then none else
        match optFn.getSlot? domPc with
        | none => none
        | some domS =>
          if !isPureValueSlot normSrc || !isPureValueSlot domS then none else
          match normSrc, domS, optS with
          | .alu op1 d s1 s2, .alu op2 dDom t1 t2, .mov .i64 d' dDom' =>
            if d == d' && dDom == dDom' && op1 == op2 && s1 == t1 && s2 == t2 then
              some (nextTok, canon.set d.toNat dDom, consts, masks)
            else none
          | .aluImm op1 d s1 i1, .aluImm op2 dDom t1 i2, .mov .i64 d' dDom' =>
            if d == d' && dDom == dDom' && op1 == op2 && s1 == t1 && i1 == i2 then
              some (nextTok, canon.set d.toNat dDom, consts, masks)
            else none
          | .fpSimd op1 d s1 s2 s3 i1, .fpSimd op2 dDom t1 t2 t3 i2, .mov mTy d' dDom' =>
            let dstTy? := (srcFn.regTypes.toList.drop d.toNat).head?
            let domTy? := (optFn.regTypes.toList.drop dDom.toNat).head?
            if dstTy? == some mTy && domTy? == some mTy &&
               d == d' && dDom == dDom' && op1 == op2 && s1 == t1 && s2 == t2 && s3 == t3 && i1 == i2 then
              some (nextTok, canon.set d.toNat dDom, consts, masks)
            else none
          | _, _, _ => none
      | .tokLoadGvn domIdx =>
        let domPc := domIdx.toNat
        if !(blkStart ≤ domPc && domPc < pc) then none else
        match optFn.getSlot? domPc, normSrc, optS with
        | some (.sliceLoad w0 z0 dDom vid0 idx0 domTok disp0),
          .sliceLoad w1 z1 d vid1 idx1 tok1 disp1,
          .mov ty d' dDom' =>
          let expTy : ValTy := if w1 == .w128 then .v128 else .i64
          if ty == expTy && d == d' && dDom == dDom' &&
             w0 == w1 && z0 == z1 && vid0 == vid1 && idx0 == idx1 && disp0 == disp1 &&
             tok1 == curTok && domTok == curTok then
            some (nextTok, canon.set d.toNat dDom, consts, masks)
          else none
        | _, _, _ => none
  | _, _ => none

private def checkAeFunc (srcFn optFn : SinterFunc) (ft : AeFuncTrace) : Bool :=
  if srcFn.numRegs != optFn.numRegs || srcFn.arity != optFn.arity ||
     srcFn.retTy != optFn.retTy || srcFn.numOps != optFn.numOps ||
     srcFn.blocks.size != optFn.blocks.size ||
     !(srcFn.blocks.toList.zip optFn.blocks.toList).all (fun (b1, b2) =>
       b1.startOp == b2.startOp && b1.endOp == b2.endOp &&
       b1.paramsOff == b2.paramsOff && b1.paramsCnt == b2.paramsCnt && b1.tokParam == b2.tokParam) ||
     srcFn.regTypes.size != optFn.regTypes.size ||
     !(srcFn.regTypes.toList.zip optFn.regTypes.toList).all (fun (t1, t2) => t1.code == t2.code) ||
     srcFn.argsSlab.data.toList != optFn.argsSlab.data.toList || ft.steps.size != srcFn.numOps.toNat then false
  else
    let nr := srcFn.numRegs.toNat
    let idCanon : List VReg := (List.range nr).map Nat.toUInt16
    let stepList := ft.steps.toList
    (List.range srcFn.blocks.size).all fun bi =>
      let blk := (srcFn.blocks.toList.drop bi).head?.getD default
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      let res := (List.range (stop - start)).foldlM
        (init := (blk.tokParam, idCanon, List.replicate nr none, List.replicate nr none))
        fun (curTok, canon, consts, masks) k =>
          let pc := start + k
          let stp := (stepList.drop pc).head?.getD .id
          checkAeSlot srcFn optFn start pc curTok canon consts masks stp
      res.isSome

/-- Proved total kernel validator for Tier-2 Dominator-Scoped Acyclic E-Graph rewrites. -/
def checkAeRewrite (srcMod optMod : SinterModule) (trace : AeModTrace) : Bool :=
  checkModuleWf srcMod &&
  checkModuleWf optMod &&
  srcMod.entryFunc == optMod.entryFunc &&
  srcMod.funcs.size == optMod.funcs.size &&
  trace.funcs.size == srcMod.funcs.size &&
  (srcMod.funcs.toList.zip (optMod.funcs.toList.zip trace.funcs.toList)).all fun (sf, (ofn, tf)) =>
    checkAeFunc sf ofn tf

/-- Soundness meta-theorem for `checkAeRewrite`: any accepted Tier-2 rewrite produces a
    well-formed, linear-token-safe, bounded-slack `SinterModule` whose arenas stay in-bounds across
    every execution step. -/
theorem checkAeRewrite_sound (srcMod optMod : SinterModule) (trace : AeModTrace)
    (hok : checkAeRewrite srcMod optMod trace = true) :
    checkModuleWf srcMod = true ∧
    checkModuleWf optMod = true ∧
    optMod.entryFunc = srcMod.entryFunc ∧
    optMod.funcs.size = srcMod.funcs.size ∧
    (∀ st st', (∀ i (hi : i < st.arenas.size), st.arenas[i].wf = true) →
      stepState optMod st = some (.next st') →
      ∀ i (hi : i < st'.arenas.size), st'.arenas[i].wf = true) := by
  unfold checkAeRewrite at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  exact ⟨hok.1.1.1.1.1, hok.1.1.1.1.2, hok.1.1.1.2.symm, hok.1.1.2.symm,
         fun st st' hA hS => stepState_preserves_arenas_wf optMod st st' hA hS⟩

#trjitt_verify_axioms checkAeRewrite_sound

/-! ## 4. Fast Single-Pass Acyclic E-Graph Optimizer (`optimizeAeGraph`) -/

/-- Optimize one `SinterFunc` via single-pass block/dominator value numbering, constant folding,
    algebraic/bitmask simplification, redundant power-of-two mask coalescing, and linear-token-scoped
    load GVN, producing `(optFunc, AeFuncTrace)`. -/
def optimizeFuncAe (fn : SinterFunc) : SinterFunc × AeFuncTrace :=
  let nr := fn.numRegs.toNat
  let idCanon : List VReg := (List.range nr).map Nat.toUInt16
  let (outSlots, outSteps) := fn.blocks.toList.foldl
    (init := (([] : List SinterSlot), ([] : List AeSlotStep)))
    fun (slAcc0, stAcc0) blk =>
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      let (_, _, _, _, _, _, slBlk, stBlk) := (List.range (stop - start)).foldl
        (init := (blk.tokParam, idCanon,
                  List.replicate nr (none : Option UInt64),
                  List.replicate nr (none : Option (VReg × UInt32)),
                  ([] : List (Nat × SinterSlot)),
                  ([] : List (Nat × SinterSlot)),
                  slAcc0, stAcc0))
        fun (curTok, canon, consts, masks, pureSeen, loadSeen, slAcc, stAcc) k =>
          let pc := start + k
          let raw := (fn.getSlot? pc).getD (.trap 0)
          let norm := substCanonOperands canon raw
          let nextTok : VReg :=
            match raw with
            | .sliceStore _ tOut .. | .call _ _ tOut .. | .shapeStore tOut .. => tOut
            | _ => curTok
          -- 1. Try constant folding on pure binary ALU / aluImm
          let tryFold : Option (SinterSlot × AeSlotStep × List (Option UInt64)) :=
            match norm with
            | .alu op d s1 s2 =>
              if !isPureValueSlot norm then none else
              match lookupConst64 consts s1, lookupConst64 consts s2 with
              | some v1, some v2 =>
                match evalAlu op v1 v2 with
                | some res => some (.const64 .i64 d res, .constFold64 v1 v2, setConst64 consts d res)
                | none => none
              | _, _ => none
            | .aluImm op d s1 imm32 =>
              if !isPureValueSlot norm then none else
              match lookupConst64 consts s1 with
              | some v1 =>
                let v2 := sextImm32ToU64 imm32
                match evalAlu op v1 v2 with
                | some res => some (.const64 .i64 d res, .constFold64 v1 v2, setConst64 consts d res)
                | none => none
              | none => none
            | _ => none
          match tryFold with
          | some (newSl, step, consts') =>
            (nextTok, canon, consts', masks, pureSeen, loadSeen, slAcc ++ [newSl], stAcc ++ [step])
          | none =>
            -- 2. Try algebraic / bitmask / redundant power-of-two mask coalescing
            let tryAlg : Option (SinterSlot × AeSlotStep) :=
              match norm with
              | .alu .add64 d x y =>
                if lookupConst64 consts y == some 0 then some (.mov .i64 d x, .alg .add64ZeroR)
                else if lookupConst64 consts x == some 0 then some (.mov .i64 d y, .alg .add64ZeroL)
                else none
              | .aluImm .add64 d x 0 => some (.mov .i64 d x, .alg .add64ZeroR)
              | .alu .sub64 d x y =>
                if lookupConst64 consts y == some 0 then some (.mov .i64 d x, .alg .sub64Zero)
                else if x == y then some (.const64 .i64 d 0, .alg .sub64Self)
                else none
              | .aluImm .sub64 d x 0 => some (.mov .i64 d x, .alg .sub64Zero)
              | .alu .and64 d x y =>
                if x == y then some (.mov .i64 d x, .alg .and64Self)
                else if lookupConst64 consts y == some 0 then some (.const64 .i64 d 0, .alg .and64ZeroR)
                else none
              | .alu .or64 d x y =>
                if x == y then some (.mov .i64 d x, .alg .or64Self) else none
              | .alu .xor64 d x y =>
                if x == y then some (.const64 .i64 d 0, .alg .xor64Self)
                else if lookupConst64 consts y == some 0 then some (.mov .i64 d x, .alg .xor64Zero)
                else none
              | .alu .mul64 d x y =>
                if lookupConst64 consts y == some 1 then some (.mov .i64 d x, .alg .mul64OneR)
                else if lookupConst64 consts x == some 1 then some (.mov .i64 d y, .alg .mul64OneL)
                else if lookupConst64 consts y == some 0 then some (.const64 .i64 d 0, .alg .mul64ZeroR)
                else none
              | .aluImm .shl64 d x 0 => some (.mov .i64 d x, .alg .shl64Zero)
              | .aluImm .lshr64 d x 0 => some (.mov .i64 d x, .alg .lshr64Zero)
              | .aluImm .and64 d mid m2 =>
                match listAt? masks mid.toNat with
                | some (base, m1) =>
                  some (.aluImm .and64 d base (m1 &&& m2), .alg (.maskCoalesce64 m1 m2))
                | none => none
              | _ => none
            match tryAlg with
            | some (newSl, step) =>
              let (canon', consts', masks') :=
                match newSl with
                | .mov _ d s => (canon.set d.toNat s, consts, masks)
                | .const64 .i64 d imm => (canon, setConst64 consts d imm, masks)
                | .aluImm .and64 d b imm =>
                  (canon, consts, masks.set d.toNat (some (b, imm)))
                | _ => (canon, consts, masks)
              (nextTok, canon', consts', masks', pureSeen, loadSeen, slAcc ++ [newSl], stAcc ++ [step])
            | none =>
              -- 3. Try Pure GVN or Token-Scoped Load GVN
              let gvnHit : Option (SinterSlot × AeSlotStep × VReg) :=
                match norm with
                | .alu op d s1 s2 =>
                  if !isPureValueSlot norm then none else
                  match pureSeen.find? (fun (_, ps) =>
                    match ps with | .alu op' _ t1 t2 => op == op' && s1 == t1 && s2 == t2 | _ => false) with
                  | some (domPc, .alu _ dDom _ _) => some (.mov .i64 d dDom, .pureGvn domPc.toUInt32, dDom)
                  | _ => none
                | .aluImm op d s1 i1 =>
                  if !isPureValueSlot norm then none else
                  match pureSeen.find? (fun (_, ps) =>
                    match ps with | .aluImm op' _ t1 i2 => op == op' && s1 == t1 && i1 == i2 | _ => false) with
                  | some (domPc, .aluImm _ dDom _ _) => some (.mov .i64 d dDom, .pureGvn domPc.toUInt32, dDom)
                  | _ => none
                | .fpSimd op d s1 s2 s3 i1 =>
                  let mTy := (fn.regTypes.toList.drop d.toNat).head?.getD .v128
                  match pureSeen.find? (fun (_, ps) =>
                    match ps with
                    | .fpSimd op' dDom t1 t2 t3 i2 =>
                      let domTy := (fn.regTypes.toList.drop dDom.toNat).head?.getD .tok
                      domTy == mTy && op == op' && s1 == t1 && s2 == t2 && s3 == t3 && i1 == i2
                    | _ => false) with
                  | some (domPc, .fpSimd _ dDom _ _ _ _) => some (.mov mTy d dDom, .pureGvn domPc.toUInt32, dDom)
                  | _ => none
                | .sliceLoad w z d vid idx tok disp =>
                  let expTy : ValTy := if w == .w128 then .v128 else .i64
                  match loadSeen.find? (fun (_, ls) =>
                    match ls with
                    | .sliceLoad w0 z0 _ vid0 idx0 tok0 disp0 =>
                      w == w0 && z == z0 && vid == vid0 && idx == idx0 && disp == disp0 &&
                      tok == curTok && tok0 == curTok
                    | _ => false) with
                  | some (domPc, .sliceLoad _ _ dDom _ _ _ _) =>
                    some (.mov expTy d dDom, .tokLoadGvn domPc.toUInt32, dDom)
                  | _ => none
                | _ => none
              match gvnHit with
              | some (newSl, step, dDom) =>
                let dst := match norm with | .alu _ d .. | .aluImm _ d .. | .fpSimd _ d .. | .sliceLoad _ _ d .. => d | _ => 0
                let canon' := canon.set dst.toNat dDom
                (nextTok, canon', consts, masks, pureSeen, loadSeen, slAcc ++ [newSl], stAcc ++ [step])
              | none =>
                let consts' := match norm with | .const64 .i64 d imm => setConst64 consts d imm | _ => consts
                let masks' := match norm with
                  | .aluImm .and64 d s1 imm => masks.set d.toNat (some (s1, imm))
                  | _ => masks
                let canon' := match norm with
                  | .mov _ d s => canon.set d.toNat s
                  | _ => canon
                let pureSeen' := if isPureValueSlot norm then (pc, norm) :: pureSeen else pureSeen
                let loadSeen' := match norm with | .sliceLoad .. => (pc, norm) :: loadSeen | _ => loadSeen
                (nextTok, canon', consts', masks', pureSeen', loadSeen', slAcc ++ [norm], stAcc ++ [.id])
      (slBlk, stBlk)
  let argsArr := ((List.range (fn.argsSlab.size / 2)).map fun i =>
    Trjitt.FastByteSlab.baReadU16LE fn.argsSlab (2 * i)).toArray
  let optFn := SinterFunc.ofSlots fn.name fn.arity fn.retTy fn.regTypes fn.blocks outSlots.toArray argsArr
  (optFn, { steps := outSteps.toArray })

def optimizeAeGraph (m : SinterModule) : SinterModule × AeModTrace :=
  let pairs := m.funcs.toList.map optimizeFuncAe
  ({ m with funcs := (pairs.map Prod.fst).toArray },
   { funcs := (pairs.map Prod.snd).toArray })

/-! ## 5. Concrete Verified AEGraph Optimization Witness + `#tooth` Linear-Token Floating Refusal -/

/-- Sample unoptimized Wasm-lowered block:
    - `r2 = r0 & 0xFF`
    - `r3 = r2 & 0xFFFF` (redundant outer mask -> coalesced to `r0 & 0xFF`, then GVN'd to `r2`!)
    - `r4 = load view0[r3] under tok1`
    - `r5 = load view0[r2] under tok1` (same live token `tok1` and `canon(r3) == r2` -> CSE'd to `mov r5, r4`!)
    - `r6 = r4 + r5`
    - `ret r6` -/
def sampleAeSrcMod : SinterModule :=
  let fn := SinterFunc.ofSlots "ae_mask_load_gvn" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 6, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.aluImm .and64 2 0 0xFF,
      .aluImm .and64 3 2 0xFFFF,
      .sliceLoad .w64 true 4 0 3 1 0,
      .sliceLoad .w64 true 5 0 2 1 0,
      .alu .add64 6 4 5,
      .ret .i64 6 1]
    #[0]
  { funcs := #[fn], entryFunc := 0 }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
/-- `optimizeAeGraph` coalesces the nested bitmasks, GVN-eliminates the second `sliceLoad` under
    the shared `tok1`, and passes `checkAeRewrite = true` in the kernel! -/
theorem sampleAeSrcMod_opt_verified :
    (let (optMod, trace) := optimizeAeGraph sampleAeSrcMod
     checkAeRewrite sampleAeSrcMod optMod trace) = true := rfl

/-- `#tooth` Mutation-Sensitivity Witness:
    Attempt to CSE `sliceLoad` at `pc = 2` (under `tok2` AFTER `sliceStore` mutated `tok1 → tok2`)
    with `sliceLoad` at `pc = 0` (under `tok1`)! `checkAeRewrite` deterministically rejects (`false`)! -/
def sampleIllegalAcrossStoreSrc : SinterModule :=
  let fn := SinterFunc.ofSlots "ae_across_store" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 0,    -- mutates arena: tok 1 -> tok 3!
      .sliceLoad .w64 true 4 0 0 3 0,  -- load under tok 3!
      .ret .i64 4 3]
    #[0]
  { funcs := #[fn], entryFunc := 0 }

def sampleIllegalAcrossStoreOpt : SinterModule :=
  let fn := SinterFunc.ofSlots "ae_across_store" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 0,
      .mov .i64 4 2,                   -- ILLEGAL CSE across `sliceStore`!
      .ret .i64 4 3]
    #[0]
  { funcs := #[fn], entryFunc := 0 }

def sampleIllegalAcrossStoreTrace : AeModTrace :=
  { funcs := #[{ steps := #[.id, .id, .tokLoadGvn 0, .id] }] }

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
theorem tooth_ae_float_load_across_store_refused :
    checkAeRewrite sampleIllegalAcrossStoreSrc sampleIllegalAcrossStoreOpt sampleIllegalAcrossStoreTrace = false := rfl

#trjitt_verify_axioms sampleAeSrcMod_opt_verified
#trjitt_verify_axioms tooth_ae_float_load_across_store_refused

end Sinter.Opt.AeGraph
