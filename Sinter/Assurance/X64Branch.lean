/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.X86Moves

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Branch
open IsaSimulation.X86Moves

theorem source {m : SinterModule} {st : ExecState} {fn : SinterFunc}
    {target off : UInt16} {cnt : UInt8} {tok : VReg} {block : SinterBlock}
    {xs ys : List VReg}
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (blk : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some (.br target off cnt tok))
    (dest : fn.blocks[target.toNat]? = some block)
    (actual : fn.getArgs off cnt = some xs)
    (formal : fn.getArgs block.paramsOff block.paramsCnt = some ys) :
    stepState m st = some (.next {st with
      blkId := target,pc := block.startOp
      regs := bindParams st.regs ys (xs.map (rdReg st.regs))
      regsHi := bindParamsHi st.regs.size st.regsHi ys (xs.map (rdReg st.regsHi))}) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  obtain ⟨ht,tgt⟩ := Array.getElem?_eq_some_iff.mp dest
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact blk
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,slot]
  simp only [ht,↓reduceDIte,tgt,actual,formal]

/-- The value held at a block argument's location after the simultaneous
    assignment. The fold only updates destinations, not its source list. -/
private theorem bind_values (ρ : VReg → UInt64) (regs : Array UInt64) (xs ys : List VReg)
    (arity : xs.length = ys.length) (distinct : ys.Nodup)
    (valid : ∀ y ∈ ys, y.toNat < regs.size) :
    let out := bindParams regs ys (xs.map ρ)
    (∀ z ∈ xs.zip ys, rdReg out z.2 = ρ z.1) ∧ (∀ y ∉ ys, rdReg out y = rdReg regs y) := by
  induction xs generalizing ys regs with
  | nil =>
    cases ys <;> simp_all [bindParams]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
      have small := valid y (by simp)
      obtain ⟨hit,miss⟩ := ih (wrReg regs y (ρ x)) ys (by simpa using arity) nd
        (fun z hz => by rw [wrReg_size]; exact valid z (List.mem_cons_of_mem y hz))
      constructor
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | rest
        · exact (miss y fresh).trans (rdRegAt_wrRegAt_self _ _ _ small)
        · exact hit z rest
      · intro z hz
        simp only [List.mem_cons,not_or] at hz
        exact (miss z hz.2).trans (rdRegAt_wrRegAt_ne _ (Ne.symm hz.1) _)

private theorem of_distinct {p : AllocPlan} {ys : List VReg} (h : (ys.map p.locOf).Nodup) :
    ys.Nodup := by
  induction ys with
  | nil => exact .nil
  | cons a ys ih =>
    obtain ⟨ha,t⟩ := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun h => ha (List.mem_map_of_mem h),ih t⟩

def value (p : AllocPlan) (s : State) (v : VReg) := read s (loc (p.locOf v))

def moves (p : AllocPlan) (xs ys : List VReg) := view (X64.emitParallelMoves p p xs ys)

/-- Both forward and backward jumps, including moves with spill cycles.
    Stack words outside the current spill area (in particular every
    suspended return PC) are unchanged, as are live non-destinations. -/
theorem parallelJump {p : AllocPlan} {xs ys : List VReg} {s : State} {d : Rel}
    (edge : Edge p xs ys) (regs : Array UInt64) (valid : ∀ y ∈ ys, y.toNat < regs.size)
    (args : ∀ x ∈ xs, value p s x = (rdReg regs x).toBitVec)
    (fetch : IsaSimulation.X86Moves.Stream p.numSpills s (moves p xs ys ++ jmp d))
    (can : ((s.cpu.rip.add (moves p xs ys).length).add (jmp d).length +
      delta d).canonical prof.feat.la57 = true) (o : Oracle) (k : Nat) :
    ∃ n t j, runX64Steps prof o n s k = some (t,j) ∧
      t.cpu.rip = (s.cpu.rip.add (moves p xs ys).length).add (jmp d).length + delta d ∧
      t.cpu.gpr.rsp = s.cpu.gpr.rsp ∧ t.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      (∀ y ∈ ys, value p t y = (rdReg (bindParams regs ys (xs.map (rdReg regs))) y).toBitVec) ∧
      (∀ l, fits p.numSpills l → l ∉ ys.map p.locOf → read t (loc l) = read s (loc l)) ∧
      ∀ a, (∀ i, i < p.numSpills → Apart (address s.cpu.gpr.rbp i) a) →
        word t.proc.mm.mem a = word s.proc.mm.mem a := by
  obtain ⟨n,t,j,run,next,out,rest⟩ := parallelSteps edge fetch o k
  unfold moves at can ⊢
  rw [← next.pc] at can
  obtain ⟨u,l,step,b⟩ := branch next.stream.frame.tf d next.stream.code can o j
  have same (a : Loc) : read u a = read t a := by
    cases a <;> simp [IsaSimulation.X86Moves.read,b.gprs_eq,b.proc_eq]
  refine ⟨n+1,u,l,by rw [runX64Steps_add,run]; exact step,by rw [b.rip_eq,next.pc],
    by rw [b.gprs_eq,next.sp],by rw [b.gprs_eq,next.bp],?_,
    fun a ha away => (same _).trans (rest _ ha away),by rw [b.proc_eq]; exact next.other⟩
  intro y hy
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem hy
  have lt : i < xs.length := by rw [edge.arity]; exact hi
  have pair : (xs[i],y) ∈ xs.zip ys := by
    rw [← e]
    exact List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,by simp⟩
  have bound := (bind_values (rdReg regs) regs xs ys edge.arity (of_distinct edge.distinct)
    valid).1 _ pair
  change rdReg _ y = rdReg regs xs[i] at bound
  rw [bound]
  exact (same _).trans ((out _ pair).trans (args _ (List.getElem_mem lt)))

end Branch
end Sinter.Assurance
