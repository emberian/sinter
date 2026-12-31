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
  obtain ⟨hi',run⟩ := invoke_tail (pc := 1) row hb slot formals arityTarget step
  exact ⟨rfl,hi',next,run⟩

def relayTarget (fn : SinterFunc) := Cfg.forward fn <|> Cfg.observedForward fn

theorem invoke_relay {m : SinterModule} {args vs hi fuel fn target out snaps}
    (row : m.funcs[m.entryFunc.toNat]? = some fn) (check : relayTarget fn = some target)
    (arity : Cfg.arity {m with entryFunc := target} = 1)
    (ev : Cfg.invoke fuel m args vs hi snaps = some out) :
    args.length = 1 ∧ ∃ fuel' hi' sn',
      Cfg.invoke fuel' {m with entryFunc := target} args vs hi' sn' = some out := by
  cases fuel with
  | zero => rw [Cfg.invoke_zero] at ev; contradiction
  | succ fuel =>
    unfold relayTarget at check
    cases e : Cfg.forward fn with
    | some t =>
      rw [e] at check
      cases check
      obtain ⟨one,_,run⟩ := Cfg.invoke_forward row e arity ev
      exact ⟨one,_,_,_,run⟩
    | none =>
      rw [e] at check
      have obs : Cfg.observedForward fn = some target := check
      cases fuel with
      | zero => rw [Cfg.invoke_observedForward_one row obs] at ev; contradiction
      | succ k =>
        obtain ⟨one,_,_,run⟩ := Cfg.invoke_observedForward row obs arity ev
        exact ⟨one,k,_,_,run⟩

end Sinter.Cert.Cfg
