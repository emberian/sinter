/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringEncoding

/-! The low registers, current block and PC are enough to compose scalar
instructions. High registers and the observation log remain live in the
real machine. Each edge preserves the entire caller arena array. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Lowering.ScalarFlow
open Ir Perceus Cert Cert.LogicalRelation

structure Cursor where
  block : UInt16
  pc : UInt32
  regs : Array UInt64

def Cursor.write (c : Cursor) (r : VReg) (x : UInt64) : Cursor :=
  ⟨c.block,c.pc+1,wrReg c.regs r x⟩

def Cursor.stateAt (c : Cursor) (id : UInt16) (vs : Arenas) (fs : List CallFrame)
    (hi : Array UInt64) (log : List ObserveSnap) : ExecState :=
  ⟨id,c.block,c.pc,c.regs,hi,fs,vs,log⟩

def Cursor.state (c : Cursor) (m : SinterModule) (vs : Arenas)
    (hi : Array UInt64) (log : List ObserveSnap) : ExecState :=
  c.stateAt m.entryFunc vs [] hi log

def Slot (f : SinterFunc) (c : Cursor) (i : SinterSlot) :=
  f.indexedReader c.pc.toNat = some i

theorem Slot.of_decode {f : SinterFunc} {c : Cursor} {i : SinterSlot} {ops}
    (decode : f.decodeAllSlots = some ops) (atPc : ops[c.pc.toNat]? = some i) :
    Slot f c i := by
  rw [Slot,SinterFunc.indexedReader_eq,SinterFunc.slotReader_eq,
    SinterFunc.getSlot?_eq_getElem? decode]
  exact atPc

/-- Transfer every block argument simultaneously, reading from the
old register file even if destination and source registers overlap. -/
inductive Jump (f : SinterFunc) (c : Cursor) (target off : UInt16) (count : UInt8) :
    Cursor → Prop where
  | bind {b as ps} (dest : f.blocks[target.toNat]? = some b)
      (actuals : f.getArgs off count = some as)
      (params : f.getArgs b.paramsOff b.paramsCnt = some ps) :
      Jump f c target off count
        ⟨target,b.startOp,bindParams c.regs ps (as.map (rdReg c.regs))⟩

def signExtend (n : UInt32) : UInt64 :=
  UInt64.ofBitVec ((Int32.ofBitVec n.toBitVec).toBitVec.signExtend 64)

/-- Register updates of the scalar fragment. The partial ALU cases
retain a local definedness obligation. -/
inductive Update (f : SinterFunc) (c : Cursor) : SinterSlot → Cursor → Prop where
  | observe {id tok} : Update f c (.observePt id tok) {c with pc := c.pc+1}
  | const {ty r x} : Update f c (.const64 ty r x) (c.write r x)
  | move {ty r a} : Update f c (.mov ty r a) (c.write r (rdReg c.regs a))
  | alu {op r a b x} (ok : evalAlu op (rdReg c.regs a) (rdReg c.regs b) = some x) :
      Update f c (.alu op r a b) (c.write r x)
  | imm {op r a n x} (ok : evalAlu op (rdReg c.regs a) (signExtend n) = some x) :
      Update f c (.aluImm op r a n) (c.write r x)
  | cmp {cc w r a b} : Update f c (.cmp cc w r a b)
      (c.write r (evalCmp cc w (rdReg c.regs a) (rdReg c.regs b)))
  | select {ty r test a b} : Update f c (.select ty r test a b)
      (c.write r (if rdReg c.regs test != 0 then rdReg c.regs a else rdReg c.regs b))
  | jump {t o n k d} : Jump f c t o n d → Update f c (.br t o n k) d
  | yes {r t o n u p q k d} : rdReg c.regs r ≠ 0 →
      Jump f c t o n d → Update f c (.brCond r t o n u p q k) d
  | no {r t o n u p q k d} : rdReg c.regs r = 0 →
      Jump f c u p q d → Update f c (.brCond r t o n u p q k) d

variable {f : SinterFunc} {m : SinterModule} {vs : Arenas} {c d : Cursor}
  {i : SinterSlot} {x : UInt64}

def Reaches (m : SinterModule) (vs : Arenas) (c : Cursor) (x : UInt64) :=
  ∀ hi log, ∃ n t sn, SafeSteps m vs n (c.state m vs hi log) t ∧
    stepState m t = some (.returned (tagScalar x) vs sn)

private theorem Jump.bound {t o n} (j : Jump f c t o n d) : d.block.toNat < f.blocks.size := by
  cases j with
  | bind dest => exact (Array.getElem?_eq_some_iff.mp dest).choose

theorem Update.bound (u : Update f c i d) (h : c.block.toNat < f.blocks.size) :
    d.block.toNat < f.blocks.size := by
  cases u with
  | jump j | yes _ j | no _ j => exact j.bound
  | _ => exact h

set_option maxHeartbeats 1500000 in
theorem Update.stepAt {id : UInt16} (row : m.funcs[id.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (atOp : Slot f c i) (u : Update f c i d)
    (fs hi log) : ∃ hi' log', stepState m (c.stateAt id vs fs hi log) =
      some (.next (d.stateAt id vs fs hi' log')) := by
  obtain ⟨bound,row⟩ := Array.getElem?_eq_some_iff.mp row
  subst f
  unfold Slot at atOp
  rw [← indexedStep_eq]
  unfold Cursor.stateAt indexedStep stepWith
  dsimp only
  simp only [bound,block,atOp,↓reduceDIte]
  cases u with
  | observe | const | move | cmp | select => exact ⟨_,_,rfl⟩
  | alu h | imm h =>
    try unfold signExtend at h
    simp only [h]
    exact ⟨_,_,rfl⟩
  | jump j =>
    cases j with
    | bind dest actuals params =>
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp dest
      simp [lt,actuals,params]
  | yes h j | no h j =>
    cases j with
    | bind dest actuals params =>
      obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp dest
      simp [h,lt,actuals,params]

theorem Update.step (row : m.funcs[m.entryFunc.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (atOp : Slot f c i) (u : Update f c i d)
    (hi log) : ∃ hi' log', stepState m (c.state m vs hi log) =
      some (.next (d.state m vs hi' log')) :=
  u.stepAt row block atOp [] hi log

theorem Reaches.prepend (row : m.funcs[m.entryFunc.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (atOp : Slot f c i) (u : Update f c i d)
    (frame : Preserved vs vs) (tail : Reaches m vs d x) : Reaches m vs c x := by
  intro hi log
  obtain ⟨hi',log',next⟩ := u.step (vs := vs) row block atOp hi log
  obtain ⟨n,t,sn,path,ret⟩ := tail hi' log'
  exact ⟨n+1,t,sn,.step next frame path,ret⟩

theorem Reaches.ret {ty r tok} (row : m.funcs[m.entryFunc.toNat]? = some f)
    (block : c.block.toNat < f.blocks.size) (atOp : Slot f c (.ret ty r tok))
    (frame : Preserved vs vs) (word : rdReg c.regs r = tagScalar x) : Reaches m vs c x := by
  intro hi log
  refine ⟨0,_,log,.zero _ frame,?_⟩
  obtain ⟨bound,row⟩ := Array.getElem?_eq_some_iff.mp row
  subst f
  unfold Slot at atOp
  rw [← indexedStep_eq]
  unfold Cursor.state Cursor.stateAt indexedStep stepWith
  dsimp only
  simp only [bound,block,atOp,↓reduceDIte,word]

end Sinter.Assurance.Lowering.ScalarFlow
