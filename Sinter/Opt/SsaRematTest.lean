/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLower
import Sinter.Ir.EvalFast
import Sinter.Cert.RegAlloc

set_option autoImplicit false
set_option maxRecDepth 32768
namespace Sinter.Opt.Remat.Tests
open Sinter.Ir Sinter.Backend Sinter.Cert

private def identity : SinterFunc :=
  SinterFunc.ofSlots "id" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩] #[.ret .i64 0 1] #[0]

/-- Two calls share the exact same argument slice. The last use
needs a third definition, consumed twice in one arithmetic operation. -/
private def calls : SinterFunc :=
  SinterFunc.ofSlots "calls" 0 .i64 #[.tok,.i64,.i64,.tok,.i64,.tok,.i64,.i64]
    #[⟨0,6,0,0,0⟩]
    #[.const64 .i64 1 0x8000000000000001, .call .i64 2 3 1 0 1 0,
      .call .i64 4 5 1 0 1 3, .alu .add64 6 1 1, .alu .add64 7 6 4,
      .ret .i64 7 5] #[1]

private def modOf (f : SinterFunc) : SinterModule := { funcs := #[f,identity], entryFunc := 0 }

private def returns (f : SinterFunc) (args : List UInt64) (w : UInt64) : Bool :=
  match evalModule 32 (modOf f) args #[] with
  | some (.returned v _ _) => v == w
  | _ => false

theorem shared_call_args :
    let g := Core.buildNative calls
    checkModuleWfFast (modOf calls) && checkModuleWfFast (modOf g) &&
      g.numRegs == 10 && g.getArgs 0 1 == some [1] && g.getArgs 1 1 == some [8] &&
      (computeCallLiveSets calls).any (fun p => p.2.contains 1) &&
      (computeCallLiveSets g).all (fun p => p.2.isEmpty) &&
      checkAllocNonAliasing g (linearScanAlloc g 2) 2 &&
      [calls,g].all (fun f => returns f [] 0x8000000000000003) := by
  simp only [returns,evalModule_eq_indexed]
  decide +kernel

private def diamond : SinterFunc :=
  SinterFunc.ofSlots "diamond" 1 .i64 #[.i64,.tok,.i64,.tok,.tok,.i64,.tok]
    #[⟨0,2,0,1,1⟩,⟨2,3,0,0,3⟩,⟨3,4,0,0,4⟩,⟨4,5,2,1,6⟩]
    #[.const64 .i64 2 47,.brCond 0 1 0 0 2 0 0 1,
      .br 3 1 1 3,.br 3 1 1 4,.ret .i64 5 6] #[0,2,5]

theorem siblings :
    let g := (schedule? diamond (diamond.decodeAllSlots.getD [])).getD diamond
    checkModuleWfFast (modOf g) && g.numRegs == 8 && g.blocks[0]!.endOp == 1 &&
      g.getArgs 1 1 == some [2] && g.getArgs 2 1 == some [5] && g.getArgs 3 1 == some [7] &&
      [diamond,g].all (fun f => returns f [0] 47 && returns f [1] 47) := by
  simp only [returns,evalModule_eq_indexed]
  decide +kernel

theorem no_register_wrap :
    let f := {calls with numRegs := 65535, regTypes := Array.replicate 65535 .i64}
    (schedule? f (calls.decodeAllSlots.getD [])).isNone = true := by decide +kernel

/-- With only two colors, keep the induction variable and accumulator.
The value carried unchanged through the entire loop is read only on exit. -/
private def coldExit := SinterFunc.ofSlots "coldExit" 2 .i64
  #[.i64,.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok,.i64]
  #[⟨0,1,0,2,2⟩,⟨1,5,4,2,5⟩,⟨5,7,0,0,8⟩]
  #[.br 1 2 2 2, .observePt 1 5, .alu .add64 6 4 3, .aluImm .sub64 7 3 1,
    .brCond 7 1 6 2 2 0 0 5, .alu .add64 9 6 0, .ret .i64 9 8]
  #[0,1,1,1,3,4,7,6]

theorem resident_induction :
    let p := linearScanAlloc coldExit 2
    checkModuleWfFast (modOf coldExit) && checkAllocNonAliasing coldExit p 2 &&
      p.numSpills == 1 && p.locOf 0 == .spill 0 &&
      [3,4,6,7].all (fun r => p.locOf r matches .physGpr _) &&
      returns coldExit [10,2] 15 := by
  simp only [returns,evalModule_eq_indexed]
  decide +kernel

end Sinter.Opt.Remat.Tests
