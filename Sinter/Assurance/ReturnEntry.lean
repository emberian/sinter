/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgCore

/-! Remove a suspended caller that immediately returns the restored word.
The generic step relation also covers nested calls and trap exits. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
namespace Sinter.Cert.Cfg
open Sinter.Ir Sinter.Backend

private def suspend (fr : CallFrame) (st : ExecState) :=
  {st with frames := st.frames ++ [fr]}

private def resume (fr : CallFrame) (v high : UInt64) (vs : Array ArenaView) (sn : List ObserveSnap) :
    ExecState :=
  let regs := wrReg fr.callerRegs fr.retDst v
  ⟨fr.callerFunc,fr.callerBlk,fr.resumePc,regs,
    wrRegHi regs.size fr.callerRegsHi fr.retDst high,[],vs,sn⟩

private inductive Suspended (fr : CallFrame) : Option StepOutcome → Option StepOutcome → Prop
  | missing : Suspended fr none none
  | step (st) : Suspended fr (some (.next st)) (some (.next (suspend fr st)))
  | exit (v h vs sn) : Suspended fr (some (.returned v vs sn)) (some (.next (resume fr v h vs sn)))
  | trap (c vs sn) : Suspended fr (some (.trapped c vs sn)) (some (.trapped c vs sn))

private theorem suspend_step (m : SinterModule) (fr : CallFrame) (st : ExecState) :
    Suspended fr (stepState m st) (stepState m (suspend fr st)) := by
  unfold suspend stepState stepWith
  by_cases hf : st.funcId.toNat < m.funcs.size
  case neg => simp only [dite_eq_right hf]; exact .missing
  by_cases hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size
  case neg => simp only [dite_eq_left hf,dite_eq_right hb]; exact .missing
  simp only [dite_eq_left hf,dite_eq_left hb]
  cases fetch : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat
  case none => exact .missing
  rename_i sl
  cases sl <;> dsimp only
  case ret ty r tok =>
    cases h : st.frames with
    | nil => exact .exit _ (rdReg st.regsHi r) _ _
    | cons f rest => exact .step _
  all_goals
    repeat' split
    all_goals try first | exact .missing | exact .step _ | exact .trap _ _ _
    all_goals simp_all only [Option.some.injEq,reduceCtorEq]
    all_goals first | exact .step _ | (rename_i bad; exact (bad _ _ rfl rfl).elim) | grind

private theorem remove_return {m : SinterModule} {fr : CallFrame} {k out} {st : ExecState}
    (continuation : ∀ v h vs sn,
      stepState m (resume fr v h vs sn) = some (.returned v vs sn))
    (ev : runSteps k m (suspend fr st) = some out) : runSteps k m st = some out := by
  induction k generalizing st with
  | zero => contradiction
  | succ k ih =>
    rw [runSteps] at ev ⊢
    generalize a : stepState m st = x
    generalize b : stepState m (suspend fr st) = y at ev
    have rel := suspend_step m fr st
    rw [a,b] at rel
    cases rel with
    | missing => contradiction
    | step u => exact ih ev
    | trap => exact ev
    | exit v h vs sn =>
      change runSteps k m (resume fr v h vs sn) = some out at ev
      cases k with
      | zero => contradiction
      | succ k =>
        rw [runSteps,continuation] at ev
        exact ev

def directTarget (fn : SinterFunc) : Option UInt16 := do
  guard (fn.numRegs == 4 && decide (fn.blocks[0]? = some ⟨0,2,0,1,1⟩) &&
    fn.getArgs 0 1 == some [0])
  let .call .i64 2 3 target 0 1 1 ← fn.getSlot? 0 | none
  let .ret .i64 2 3 ← fn.getSlot? 1 | none
  return target

theorem invoke_direct {m : SinterModule} {args vs hi fuel fn target out snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : directTarget fn = some target)
    (arityTarget : arity {m with entryFunc := target} = 1)
    (ev : invoke (fuel+1) m args vs hi snaps = some out) :
    ∃ hi', invoke fuel {m with entryFunc := target} args vs hi' snaps = some out := by
  unfold directTarget at check
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at check
  obtain ⟨_,g,sl,slot,h⟩ := check
  split at h <;> try contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_,ret,h⟩ := h
  split at h <;> try contradiction
  cases h
  simp only [guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  split at g <;> try contradiction
  rename_i ok
  obtain ⟨⟨regs,b⟩,formals⟩ := ok
  obtain ⟨hf,atFn⟩ := Array.getElem?_eq_some_iff.mp row
  obtain ⟨hb,atB⟩ := Array.getElem?_eq_some_iff.mp b
  unfold invoke at ev
  simp only [dite_eq_left hf,atFn,dite_eq_left hb,atB,formals,regs] at ev
  split at ev <;> try contradiction
  rename_i len
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp len).symm
  let fr : CallFrame := ⟨m.entryFunc,0,1,2,#[x,0,0,0],hi⟩
  have continuation : ∀ v h vs sn,
      stepState m (resume fr v h vs sn) = some (.returned v vs sn) := by
    intro v h vs sn
    simp only [stepState,stepWith,resume,fr,dite_eq_left hf,atFn,
      show (0 : UInt16).toNat = 0 from rfl,dite_eq_left hb,show (1 : UInt32).toNat = 1 from rfl,ret]
    rfl
  let st : ExecState := ⟨m.entryFunc,0,0,#[x,0,0,0],hi,[],vs,snaps⟩
  change runSteps (fuel+1) m st = _ at ev
  rw [runSteps] at ev
  unfold stepState stepWith at ev
  simp only [st,dite_eq_left hf,atFn,show (0 : UInt16).toNat = 0 from rfl,dite_eq_left hb,
    show (0 : UInt32).toNat = 0 from rfl,slot,formals] at ev
  have hc : target.toNat < m.funcs.size := by
    apply Classical.byContradiction; intro hn
    rw [dite_eq_right hn] at ev; contradiction
  rw [dite_eq_left hc] at ev
  have hcb : 0 < m.funcs[target.toNat].blocks.size := by
    apply Classical.byContradiction; intro hn
    rw [ite_eq_right hn] at ev; contradiction
  rw [ite_eq_left hcb,getElem!_pos m.funcs[target.toNat].blocks 0 hcb] at ev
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
      (Array.replicate m.funcs[target.toNat].numRegs.toNat 0) ys ([0].map (rdReg hi)),?_⟩
    simp only [invoke,dite_eq_left hc,dite_eq_left hcb,formal,arityTarget,List.length_singleton,
      beq_self_eq_true,↓reduceIte]
    rw [← reroot]
    apply remove_return continuation
    exact ev

end Sinter.Cert.Cfg
