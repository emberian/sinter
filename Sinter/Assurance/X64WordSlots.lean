/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Memory
import Sinter.Cert.CheckNative

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Arena.Mode

/-- Direct slots use the private heap emitter. Ordinary modules have a
    different register budget and always use the masked emitter here. -/
def emitted (a : Mode) (fn : SinterFunc) (p : AllocPlan) (offs : Array Nat)
    (cur : Nat) (sl : SinterSlot) :=
  let f := if a.direct then X64.heapBodySlot? else X64.emitBodySlot?
  (bodyView (f fn p offs) cur sl).map (List.map UInt8.toBitVec)

structure Site (m : SinterModule) (fn : SinterFunc) (st : ExecState) (v : ArenaView)
    (sl : SinterSlot) : Prop where
  func : m.funcs[st.funcId.toNat]? = some fn
  block : st.blkId.toNat < fn.blocks.size
  slot : fn.getSlot? st.pc.toNat = some sl
  view : st.arenas[0]? = some v

variable {m : SinterModule} {fn : SinterFunc} {st : ExecState} {v : ArenaView}
  {p : AllocPlan} {offs : Array Nat} {cur : Nat} {s : State} {a : Mode}
  {idx dst token tokOut src : VReg} {bytes : List Byte} {r : Reg} {z : Bool}

theorem sliceLoad (site : Site m fn st v (.sliceLoad .w64 z dst 0 idx token a.disp))
    (emit : a.emitted fn p offs cur (.sliceLoad .w64 z dst 0 idx token a.disp) = some bytes)
    (shape : a.emitted fn p offs cur (.sliceLoad .w64 z dst 0 idx token a.disp) = some (a.get r))
    (data : a.Input s v (rdReg st.regs idx))
    (perm : Access8 s (maskedAddress v (rdReg st.regs idx) a.disp) .read)
    (fetch : BytesAt prof.feat s s.cpu.rip bytes) (o : Oracle) (k : Nat) :
    let x := rdReg st.regs idx
    let val := v.readMasked .w64 z x a.disp
    stepState m st = some (StepOutcome.next {st with
      pc := st.pc+1, regs := wrReg st.regs dst val,
      regsHi := wrRegHi st.regs.size st.regsHi dst 0}) ∧
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add bytes.length)
      ((a.ready s.cpu.gpr v x).set r val.toBitVec) := by
  have eq := Option.some.inj (emit.symm.trans shape)
  subst bytes
  refine ⟨?_,loadWord data r z perm fetch o k⟩
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp site.func
  obtain ⟨hv,e⟩ := Array.getElem?_eq_some_iff.mp site.view
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact site.block
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,site.slot]
  change (if h : 0 < st.arenas.size then some (StepOutcome.next {st with
      pc := st.pc+1,
      regs := wrReg st.regs dst (st.arenas[0].readMasked .w64 z (rdReg st.regs idx) a.disp),
      regsHi := wrRegHi st.regs.size st.regsHi dst 0}) else some (StepOutcome.trapped 2 st.arenas st.snaps)) = _
  rw [dite_eq_left hv,e]

theorem sliceStore (site : Site m fn st v (.sliceStore .w64 tokOut 0 idx src token a.disp))
    (emit : a.emitted fn p offs cur (.sliceStore .w64 tokOut 0 idx src token a.disp) = some bytes)
    (shape : a.emitted fn p offs cur (.sliceStore .w64 tokOut 0 idx src token a.disp) = some (a.put r))
    (data : a.Input s v (rdReg st.regs idx))
    (val : (a.ready s.cpu.gpr v (rdReg st.regs idx)).get r = (rdReg st.regs src).toBitVec)
    (priv : Private s.proc.mm.mem)
    (perm : Access8 s (maskedAddress v (rdReg st.regs idx) a.disp) .write)
    (fetch : BytesAt prof.feat s s.cpu.rip bytes) (o : Oracle) (k : Nat) :
    let x := rdReg st.regs idx
    let v' := v.writeMasked .w64 x a.disp (rdReg st.regs src)
    stepState m st = some (StepOutcome.next {st with
      pc := st.pc+1,arenas := st.arenas.set! 0 v'}) ∧
    ∃ t, Reach o (s,k) t ∧ t.1.cpu.rip = s.cpu.rip.add bytes.length ∧
      t.1.cpu.gpr = a.ready s.cpu.gpr v x ∧ Contents t.1.proc.mm.mem v' ∧
      ∀ b, Apart (maskedAddress v x a.disp) b → word t.1.proc.mm.mem b = word s.proc.mm.mem b := by
  have eq := Option.some.inj (emit.symm.trans shape)
  subst bytes
  obtain ⟨t,run,pc,regs,_,_,_,_,_,contents,other⟩ := storeWord data r _ val priv perm fetch o k
  refine ⟨?_,t,run,pc,regs,contents,other⟩
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp site.func
  obtain ⟨hv,e⟩ := Array.getElem?_eq_some_iff.mp site.view
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact site.block
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,site.slot]
  change (if h : 0 < st.arenas.size then some (StepOutcome.next {st with
      pc := st.pc+1,
      arenas := st.arenas.set! 0 (st.arenas[0].writeMasked .w64 (rdReg st.regs idx) a.disp (rdReg st.regs src))})
      else some (StepOutcome.trapped 2 st.arenas st.snaps)) = _
  rw [dite_eq_left hv,e]

/-- Both versions of all three accesses in the same real allocated procedure. -/
theorem sample_encodings :
    ∀ heap : Bool,
      let p := linearScanAlloc sampleValidFunc (if heap then 9 else 10) 12
      let a : Mode := ⟨heap,rsi,0⟩
      let b : Mode := ⟨heap,rsi,8⟩
      a.emitted sampleValidFunc p #[] 0 (.sliceLoad .w64 true 2 0 0 1 0) = some (a.get rdi) ∧
      b.emitted sampleValidFunc p #[] 0 (.sliceStore .w64 3 0 0 2 1 8) = some (b.put rdi) ∧
      b.emitted sampleValidFunc p #[] 0 (.sliceLoad .w64 true 4 0 0 3 8) = some (b.get rsi) :=
  by decide +kernel

end Arena.Mode
end Sinter.Assurance
