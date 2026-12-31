/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarMachine
import Sinter.Assurance.PhysicalReplay

/-! Ordinary scalar calls. A procedure summary is parametric in the
entire suspended stack and both input and output high banks. This lets
the same code run as the external entry and under nested calls. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Sinter.Assurance.Lowering.Calls
open Ir Perceus Perceus.RcSound ScalarFlow Cert Cert.LogicalRelation

def resume (vs : Arenas) (log : List ObserveSnap) (result high : UInt64) :
    List CallFrame → StepOutcome
  | [] => .returned result vs log
  | f :: fs =>
    let rs := wrReg f.callerRegs f.retDst result
    .next ⟨f.callerFunc,f.callerBlk,f.resumePc,rs,
      wrRegHi rs.size f.callerRegsHi f.retDst high,fs,vs,log⟩

/-- Stop at the return instruction. The last transition either resumes
the top frame or produces a terminal observation for an empty stack. -/
def Returns (m : SinterModule) (id : UInt16) (c : Cursor) (v : UInt64) :=
  ∀ vs, Preserved vs vs → ∀ fs hi log, ∃ n t sn high,
    SafeSteps m vs n (c.stateAt id vs fs hi log) t ∧ t.arenas = vs ∧
    stepState m t = some (resume vs sn v high fs)

variable {m : SinterModule} {id target : UInt16} {f g : SinterFunc}
  {c d : Cursor} {v x : UInt64}

theorem Returns.ret {ty r tok} (row : m.funcs[id.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (slot : Slot f c (.ret ty r tok))
    (out : rdReg c.regs r = v) : Returns m id c v := by
  intro vs frame fs hi log
  refine ⟨0,_,log,rdReg hi r,.zero _ frame,rfl,?_⟩
  obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp row
  unfold Slot at slot
  rw [← indexedStep_eq]
  simp only [indexedStep,stepWith,Cursor.stateAt,bound,block,slot,↓reduceDIte,out]
  cases fs <;> rfl

theorem Returns.prepend {op} (row : m.funcs[id.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (slot : Slot f c op)
    (update : Update f c op d) (next : Returns m id d v) : Returns m id c v := by
  intro vs frame fs hi log
  obtain ⟨hi',log',step⟩ := update.stepAt (vs := vs) row block slot fs hi log
  obtain ⟨n,t,sn,h,path,last,ret⟩ := next vs frame fs hi' log'
  exact ⟨_,t,sn,h,.step step frame path,last,ret⟩

def beginAt (f : SinterFunc) (b : SinterBlock) (ps : List VReg) (args : AbiWords) : Cursor :=
  ⟨0,b.startOp,bindParams (Array.replicate f.numRegs.toNat 0) ps args⟩

/-- The same entry convention for calls from SSA and the external
caller. Arity counts only value registers, excluding the block token. -/
structure Procedure (m : SinterModule) (id : UInt16) (args : AbiWords) (v : UInt64) : Prop where
  enter : ∃ g b ps, m.funcs[id.toNat]? = some g ∧ g.blocks[0]? = some b ∧
    g.getArgs b.paramsOff b.paramsCnt = some ps ∧ ps.length = args.length ∧
    Returns m id (beginAt g b ps args) v

/-- An arbitrary ordinary call, including a callee that makes further
calls. The continuation starts with the caller's low bank patched at
exactly the result register. Its high bank is the one restored by SSA. -/
theorem Returns.call {ty dst tok off cnt input actuals}
    (row : m.funcs[id.toNat]? = some f) (block : c.block.toNat < f.blocks.size)
    (slot : Slot f c (.call ty dst tok target off cnt input))
    (args : f.getArgs off cnt = some actuals)
    (callee : Procedure m target (actuals.map (rdReg c.regs)) x)
    (next : Returns m id (c.write dst x) v) : Returns m id c v := by
  obtain ⟨g,b,ps,found,head,params,_,body⟩ := callee.enter
  intro vs frame fs hi log
  let save : CallFrame := ⟨id,c.block,c.pc+1,dst,c.regs,hi⟩
  let hs := bindParamsHi g.numRegs.toNat (Array.replicate g.numRegs.toNat 0) ps
    (actuals.map (rdReg hi))
  have push : stepState m (c.stateAt id vs fs hi log) =
      some (.next ((beginAt g b ps (actuals.map (rdReg c.regs))).stateAt target
        vs (save::fs) hs log)) := by
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp row
    obtain ⟨valid,rfl⟩ := Array.getElem?_eq_some_iff.mp found
    obtain ⟨pos,rfl⟩ := Array.getElem?_eq_some_iff.mp head
    unfold Slot at slot
    rw [← indexedStep_eq]
    simp only [indexedStep,stepWith,Cursor.stateAt,bound,block,slot,valid,pos,↓reduceDIte,↓reduceIte,
      getElem!_pos,args,params]
    rfl
  obtain ⟨n,t,sn,h,path,eq,pop⟩ := body vs frame (save::fs) hs log
  let hi' := wrRegHi (wrReg c.regs dst x).size hi dst h
  obtain ⟨k,u,sn',high,tail,last,ret⟩ := next vs frame fs hi' sn
  have keep : Preserved t.arenas vs := by rw [eq]; exact frame
  have ext : SafeSteps m t.arenas (k+1) t u :=
    .step pop (eq.symm ▸ frame : Preserved t.arenas t.arenas) (tail.rebase keep)
  exact ⟨_,u,sn',high,.step push frame (path.append ext),last,ret⟩

theorem Procedure.safe {w : World} {args : AbiWords} (ok : HeapOK w)
    (proc : Procedure m m.entryFunc args v) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.result = .answer v ∧
      r.final = w.views ∧ r.exec m ∧ r.safe m := by
  obtain ⟨g,b,ps,row,head,params,len,body⟩ := proc.enter
  have init : start (CompositionalLink.closedEnv m) m.entryFunc args #[] w.views =
      some ((beginAt g b ps args).stateAt m.entryFunc w.views [] #[] []) := by
    obtain ⟨pos,rfl⟩ := Array.getElem?_eq_some_iff.mp head
    unfold start
    simp only [CompositionalLink.closedEnv,row,Option.bind_eq_bind,Option.bind_some,
      pos,↓reduceDIte,params,len,beq_self_eq_true,↓reduceIte]
    rfl
  obtain ⟨n,t,sn,_,steps,_,ret⟩ := body w.views (Preserved.refl ok.spatial) [] #[] []
  let r : Run := ⟨args,w,n+1,w.views,sn,.answer v⟩
  have safe : r.safe m := ⟨_,init,n,t,Nat.lt_succ_self n,steps,ret⟩
  exact ⟨r,rfl,rfl,rfl,rfl,Run.exec_of_safe safe,safe⟩

end Sinter.Assurance.Lowering.Calls
