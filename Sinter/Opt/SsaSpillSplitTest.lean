/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.SsaSpillSplit

set_option autoImplicit false
namespace Sinter.Opt.Split.Tests
open Sinter.Ir Sinter.Backend

private def idFn := SinterFunc.ofSlots "id" 1 .i64 #[.i64,.tok]
  #[⟨0,1,0,1,1⟩] #[.ret .i64 0 1] #[0]

private def exampleModule (extra : List SinterSlot) (arg : VReg) : SinterModule :=
  let ss := [.observePt 1 1,.const64 .i64 2 7,.call .i64 3 4 1 0 1 1] ++
    extra ++ [.alu .add64 5 arg 3,.ret .i64 5 4]
  let f := SinterFunc.ofSlots "postCall" 1 .i64 #[.i64,.tok,.i64,.i64,.tok,.i64,.i64]
    #[⟨0,ss.length.toUInt32,0,1,1⟩] ss.toArray #[0]
  { funcs := #[f,idFn], entryFunc := 0 }

-- The constant is also passed to the call. Only the post-call use
-- may be rewritten. Neither the call slab nor the live token changes.
private def literalArg : SinterFunc :=
  SinterFunc.ofSlots "literalArg" 0 .i64 #[.tok,.i64,.i64,.tok,.i64,.i64]
    #[⟨0,4,0,0,0⟩]
    #[.const64 .i64 1 21,.call .i64 2 3 1 0 1 0,
      .alu .add64 4 1 2,.ret .i64 4 3] #[1]

set_option maxRecDepth 65536 in
theorem passedLiteral :
    let m : SinterModule := { funcs := #[literalArg,idFn], entryFunc := 0 }
    let n := checkedSplit m
    checkSsaSplit m n && n.funcs[0]!.numOps == 5 &&
      (n.funcs[0]!.getSlot? 2).any (fun | .const64 .i64 5 21 => true | _ => false) &&
      match evalModule 6 n [] #[] with
      | some (.returned v _ _) => v == 42
      | _ => false := by decide +kernel

private def before := exampleModule [] 2
private def after := exampleModule [.const64 .i64 6 7] 6

set_option maxRecDepth 65536 in
theorem postCall :
    checkSsaSplit before after = true ∧
    checkSsaSplit before (exampleModule [.mov .i64 6 2] 6) = true ∧
    (checkedSplit before).funcs[0]!.numOps = 6 ∧
    (match evalModule 7 (checkedSplit before) [35] #[] with
     | some (.returned x _ [snap]) => x == 42 && snap.pc == 0 && snap.regs.size == 7
     | _ => false) = true := by decide +kernel

/- #tooth. Both mutants typecheck, one changes the immediate and one
    copies the argument instead of the literal. -/
set_option maxRecDepth 65536 in
theorem tooth_wrong_value :
    let c := exampleModule [.const64 .i64 6 8] 6
    let m := exampleModule [.mov .i64 6 0] 6
    checkModuleWf c && checkModuleWf m && !checkSsaSplit before c && !checkSsaSplit before m :=
  by decide +kernel

/-- A live-through argument is used exclusively after the loop. -/
private def exitUse : SinterFunc :=
  SinterFunc.ofSlots "exitUse" 2 .i64 #[.i64,.i64,.tok,.i64,.tok,.tok,.tok,.i64]
    #[⟨0,1,0,2,2⟩,⟨1,3,2,1,4⟩,⟨3,5,0,0,5⟩,⟨5,6,0,0,6⟩]
    #[.br 1 0 1 2,.observePt 1 4,.brCond 3 2 0 0 3 0 0 4,
      .aluImm .sub64 7 3 1,.br 1 3 1 5,.ret .i64 1 6] #[0,1,3,7]

set_option maxRecDepth 65536 in
theorem headerPriority :
    let flow := TreeScan.analyze exitUse
    let tree := TreeScan.dominators flow
    let next := Min.distances exitUse flow tree
    let w := (Min.plan exitUse flow tree 1 1).entry[1]!
    checkFuncWf #[exitUse] exitUse && next.loops.heads[1]! &&
      next.outs.get (exitUse.numRegs.toNat + 1) == some 100000 && Min.entryUse w 3 == some 1 && (Min.entryUse w 1).isNone :=
  by decide +kernel

set_option maxRecDepth 65536 in
/-- Adjacent pages must distinguish r0 and r256. A missing use remains
    at infinity, and a later read does not replace the first one. -/
theorem tooth_distance_pages :
    let f := { idFn with numRegs := 257 }
    let pred := #[[],[0]]
    let succ := #[[1],[]]
    let rows := #[[],[SinterSlot.mov .i64 1 256,.mov .i64 1 0,.mov .i64 1 256]]
    let empty := Sinter.Refine.BitSet.empty 5
    let keys := ((empty.insert 256).insert 2).insert 0
    let flow : TreeScan.FlowFlat :=
      ⟨⟨TreeScan.buildTree pred succ,rows,#[#[],#[]],pred,succ,#[],#[],#[]⟩,5,by decide,
        #[empty,keys],#[keys,empty]⟩
    let next := Min.distances f flow (TreeScan.dominators flow)
    next.ins.get 257 = some 1 ∧ next.ins.get 513 = some 0 ∧ next.ins.get 259 = none ∧
      next.outs.get 256 = some 0 ∧ next.outs.get 0 = some 1 ∧ next.outs.get 2 = none := by decide +kernel

/-- Low-pressure leaf function with spare `.i64` registers: pre-filter skips
    `TreeScan`/`Min` and `checkSsaSplit` hits the O(1) unchanged-function fast path. -/
private def lowLeaf : SinterFunc :=
  SinterFunc.ofSlots "lowLeaf" 1 .i64 #[.i64, .tok, .i64, .i64, .i64, .i64]
    #[⟨0, 3, 0, 1, 1⟩]
    #[.aluImm .add64 2 0 1, .alu .mul64 3 2 0, .ret .i64 3 1] #[0]

set_option maxRecDepth 65536 in
theorem tooth_unchanged_fast_skip_and_prefilter :
    let m : SinterModule := { funcs := #[lowLeaf, idFn], entryFunc := 0 }
    let bad := SinterFunc.ofSlots "lowLeaf" 1 .i64 #[.i64, .tok, .i64, .i64, .i64, .i64]
      #[⟨0, 3, 0, 1, 1⟩]
      #[.aluImm .add64 2 0 2, .alu .mul64 3 2 0, .ret .i64 3 1] #[0]
    Dce.exactFuncEq lowLeaf (ssaSpillSplit lowLeaf) &&
    Dce.exactFuncEq lowLeaf lowLeaf &&
    !Dce.exactFuncEq lowLeaf bad &&
    checkSsaSplit m m &&
    !checkSsaSplit m { m with funcs := #[bad, idFn] } := by decide +kernel

/-- The literal is an actual argument and is needed after the call.
    The countdown remains live through the call. -/
private def observedCall : SinterFunc := Split.reserve <|
  SinterFunc.ofSlots "observedCall" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok]
    #[⟨0,2,0,1,1⟩,⟨2,8,2,1,4⟩,⟨8,9,0,0,10⟩]
    #[.const64 .i64 2 0, .br 1 0 1 1, .observePt 3 4,
      .const64 .i64 5 21, .call .i64 6 7 1 3 1 4, .alu .add64 8 6 5,
      .aluImm .sub64 9 3 1, .brCond 9 1 4 1 2 0 0 7, .ret .i64 8 10]
    #[0,2,3,5,9]

/- #tooth. The actual call-live set shrinks, including on re-entry. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem tooth_observed_call :
    let m : SinterModule := { funcs := #[observedCall,idFn], entryFunc := 0 }
    let n := checkedSplit m
    let f := n.funcs[0]!
    checkModuleWf m && checkModuleWf n && checkSsaSplit m n &&
      computeCallLiveSets observedCall == [(7,[5,3])] &&
      computeCallLiveSets f == [(7,[3])] &&
      (f.getSlot? 5).any (fun | .aluImm .add64 8 6 21 => true | _ => false) &&
      match evalModule 32 n [3] #[] with
      | some (.returned 42 _ [a,b,c]) => a.pc == 2 && b.pc == 2 && c.pc == 2 &&
          [a,b,c].map (fun s => rdReg s.regs 3) == [3,2,1]
      | _ => false := by decide +kernel

/-- The source literal is defined only once, before the first observation.
    Both the forward edge and the backedge must justify its rematerialization. -/
private def invariantCall : SinterFunc := Split.reserve <|
  SinterFunc.ofSlots "invariantCall" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok]
    #[⟨0,2,0,1,1⟩,⟨2,7,2,1,4⟩,⟨7,8,0,0,10⟩]
    #[.const64 .i64 5 21, .br 1 0 1 1, .observePt 3 4,
      .call .i64 6 7 1 2 1 4, .alu .add64 8 6 5,
      .aluImm .sub64 9 3 1, .brCond 9 1 3 1 2 0 0 7, .ret .i64 8 10]
    #[0,5,3,9]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem tooth_preheader_literal :
    let m : SinterModule := {funcs := #[invariantCall,idFn], entryFunc := 0}
    let n := checkedSplit m
    let f := n.funcs[0]!
    checkModuleWf m && checkModuleWf n && checkSsaSplit m n &&
      ((computeCallLiveSets invariantCall).lookup 7).any (fun rs => rs.contains 5 && rs.length == 2) &&
      computeCallLiveSets f == [(7,[3])] &&
      (f.getSlot? 4).any (fun | .aluImm .add64 8 6 21 => true | _ => false) &&
      match evalModule 32 n [3] #[] with
      | some (.returned 22 _ [a,b,c]) =>
        [a,b,c].all fun z => z.pc == 2 && rdReg z.regs 5 == 21
      | _ => false := by decide +kernel

end Sinter.Opt.Split.Tests
