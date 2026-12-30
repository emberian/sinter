/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLayout
import Sinter.Core.RegionRewrite

/-! Structured machine middle end. RegionIR defines the constructors and
their interpreter. RegionLift and RegionLayout compose certified open
pieces. RegionPass lifts local rules, RegionFacts implements the forward
analysis and RegionRewrite contains the three transformations. -/
set_option autoImplicit false
namespace Sinter.Core
open Sinter.Ir

/-- Install invariant bindings before numbering. The numbering traversal
can reuse either a preheader value or a local available on every path. -/
def optimize (numRegs : Nat) (r : SRegion) : SRegion :=
  let moved := RegionLICM.pass.visit () r
  let numbered := RegionCSE.pass.visit ⟨numRegs,[]⟩ moved
  RegionIfConvert.pass.visit () numbered

theorem optimize_ok (m : SinterModule) (r : SRegion) (ρ : Cache) (n : Nat) (s : ExecState) :
    evalRegion m ρ (optimize s.regs.size r) n s = evalRegion m ρ r n s := by
  have h : analysis.Holds ⟨s.regs.size,[]⟩ ρ s :=
    ⟨Nat.le_refl _,by simp⟩
  unfold optimize
  rw [RegionIfConvert.pass.visit_sound _ _ _ _ _ _ trivial,
      RegionCSE.pass.visit_sound _ _ _ _ _ _ h,
      RegionLICM.pass.visit_sound _ _ _ _ _ _ trivial]

def compile (f : SinterFunc) := optimize f.numRegs.toNat (liftFunc f)

/-- Exact equality for each fuel, including exhaustion. The only premises
here specify what it means to start at this function's entry. -/
theorem compile_ok {f : SinterFunc} {m : SinterModule} {s : ExecState}
    (cur : Current f m s) (en : Entry f s) (id : s.blkId = 0)
    (size : s.regs.size = f.numRegs.toNat) (n : Nat) :
    finish m (evalRegion m emptyCache (compile f) n s) = runSteps n m s := by
  rw [compile,← size,optimize_ok]
  exact (lift_ok f cur en id n emptyCache).done

def evalFunc (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option StepOutcome :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let f := m.funcs[m.entryFunc.toNat]
    if hb : 0 < f.blocks.size then
      let b := f.blocks[0]
      match f.getArgs b.paramsOff b.paramsCnt with
      | some formals =>
        if formals.length == args.length then
          let regs := bindParams (Array.replicate f.numRegs.toNat 0) formals args
          finish m (evalRegion m emptyCache (compile f) fuel {
            funcId := m.entryFunc, blkId := 0, pc := b.startOp,
            regs, frames := [], arenas, snaps := [] })
        else none
      | none => none
    else none
  else none

private theorem params_size (xs : List VReg) (vs : List UInt64) (r : Array UInt64) :
    (bindParams r xs vs).size = r.size := by
  unfold bindParams
  induction xs.zip vs generalizing r with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (wrReg_size ..)

/-- Unconditional bridge to the original interpreter. No well-formedness,
reducibility, arity, fuel adequacy or scalar-register assumptions. -/
theorem evalFunc_eq_evalModule : evalFunc = evalModule := by
  funext fuel m args arenas
  unfold evalFunc evalModule
  split <;> try rfl
  rename_i hf
  dsimp only
  split <;> try rfl
  rename_i hb
  split
  case h_2 => rename_i e; rw [e]
  rename_i e
  rw [e]
  dsimp only
  split <;> try rfl
  apply compile_ok
  · exact ⟨Array.getElem?_eq_getElem hf,hb⟩
  · exact ⟨_,Array.getElem?_eq_getElem hb,rfl⟩
  · rfl
  · simp [params_size]

end Sinter.Core
