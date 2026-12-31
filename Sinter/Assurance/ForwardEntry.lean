/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgCore

/-! A compiled unary relay may record its entry before the tail call.
Keep the caller's actual observation and pass both register banks. -/
set_option autoImplicit false
namespace Sinter.Cert.Cfg
open Sinter.Ir Sinter.Backend

def observedForward (fn : SinterFunc) : Option UInt16 := do
  guard (fn.numRegs == 2 && decide (fn.blocks[0]? = some ⟨0,2,0,1,1⟩) &&
    fn.getArgs 0 1 == some [0])
  let .observePt _ _ ← fn.getSlot? 0 | none
  let .tailCall target off 1 _ ← fn.getSlot? 1 | none
  guard (fn.getArgs off 1 == some [0])
  return target

private theorem observed_step {m : SinterModule} {args vs hi fuel fn target out snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : observedForward fn = some target)
    (ev : invoke (fuel+1) m args vs hi snaps = some out) :
    ∃ x next off tok, args = [x] ∧ 0 < fn.blocks.size ∧
      fn.getSlot? 1 = some (.tailCall target off 1 tok) ∧ fn.getArgs off 1 = some [0] ∧
      runSteps fuel m ⟨m.entryFunc,0,1,#[x,0],hi,[],vs,next⟩ = some out := by
  unfold observedForward at check
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at check
  obtain ⟨_,g,sl,obs,h⟩ := check
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_,call,h⟩ := h
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_,arg,h⟩ := h
  cases h
  simp only [guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g arg
  split at g <;> try contradiction
  rename_i ok
  split at arg <;> try contradiction
  rename_i actual
  obtain ⟨⟨regs,b⟩,formals⟩ := ok
  obtain ⟨hf,atFn⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨hb,atB⟩ := Array.getElem?_eq_some_iff.mp b
  unfold invoke at ev
  simp only [dite_eq_left hf,atFn,dite_eq_left hb,atB,formals,regs] at ev
  split at ev <;> try contradiction
  rename_i len
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp len).symm
  let st : ExecState := ⟨m.entryFunc,0,0,#[x,0],hi,[],vs,snaps⟩
  change runSteps (fuel+1) m st = _ at ev
  rw [runSteps] at ev
  unfold stepState stepWith at ev
  simp only [st,dite_eq_left hf,atFn,show (0 : UInt16).toNat = 0 from rfl,dite_eq_left hb,
    show (0 : UInt32).toNat = 0 from rfl,obs] at ev
  exact ⟨x,_,_,_,rfl,hb,call,actual,ev⟩

theorem invoke_observedForward_one {m : SinterModule} {args vs hi fn target snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : observedForward fn = some target) :
    invoke 1 m args vs hi snaps = none := by
  cases h : invoke 1 m args vs hi snaps with
  | none => rfl
  | some out =>
    obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := observed_step (fuel := 0) row check h
    contradiction

theorem invoke_observedForward {m : SinterModule} {args vs hi fuel fn target out snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : observedForward fn = some target)
    (arityTarget : arity {m with entryFunc := target} = 1)
    (ev : invoke (fuel+2) m args vs hi snaps = some out) :
    args.length = 1 ∧ ∃ hi' sn', invoke fuel {m with entryFunc := target} args vs hi' sn' = some out := by
  obtain ⟨x,next,off,tok,rfl,hb,slot,formals,step⟩ := observed_step row check ev
  obtain ⟨hf,atFn⟩ := Array.getElem?_eq_some_iff.mp row
  refine ⟨rfl,?_⟩
  clear ev
  let st : ExecState := ⟨m.entryFunc,0,1,#[x,0],hi,[],vs,next⟩
  have ev : runSteps (fuel+1) m st = some out := step
  rw [runSteps] at ev
  unfold stepState stepWith at ev
  simp only [st,dite_eq_left hf,atFn,show (0 : UInt16).toNat = 0 from rfl,dite_eq_left hb,
    show (1 : UInt32).toNat = 1 from rfl,slot,formals] at ev
  have hc : target.toNat < m.funcs.size := by
    apply Classical.byContradiction; intro hn
    rw [dite_eq_right hn] at ev; contradiction
  rw [dite_eq_left hc] at ev
  have hcb : 0 < m.funcs[target.toNat].blocks.size := by
    apply Classical.byContradiction; intro hn
    rw [dite_eq_right hn] at ev; contradiction
  rw [dite_eq_left hcb] at ev
  cases formal : m.funcs[target.toNat].getArgs m.funcs[target.toNat].blocks[0].paramsOff
      m.funcs[target.toNat].blocks[0].paramsCnt with
  | none => rw [formal] at ev; contradiction
  | some ys =>
    rw [formal] at ev
    change (entryFormals m.funcs[target.toNat]!).length = 1 at arityTarget
    rw [getElem!_pos m.funcs _ hc,entryFormals,ite_eq_left hcb,
      getElem!_pos m.funcs[target.toNat].blocks 0 hcb,formal] at arityTarget
    change ys.length = 1 at arityTarget
    refine ⟨bindParamsHi m.funcs[target.toNat].numRegs.toNat
      (Array.replicate m.funcs[target.toNat].numRegs.toNat 0) ys ([0].map (rdReg hi)),next,?_⟩
    simp only [invoke,dite_eq_left hc,dite_eq_left hcb,formal,arityTarget,List.length_singleton,
      beq_self_eq_true,↓reduceIte]
    rw [← reroot]
    exact ev

end Sinter.Cert.Cfg
