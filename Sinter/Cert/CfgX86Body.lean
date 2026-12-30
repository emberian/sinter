/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Slots

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

/-! # Constructing slot descriptions

This generator is outside the trust boundary. The byte and expression
checks apply even to its compact immediate and register-reuse choices. -/

def setReg (d : Reg) (i : Data) : Op := ⟨d,.dataOp i⟩

def moveTo (d r : Reg) : List Op := if d = r then [] else [setReg d (.mov r)]

def into (src : Place) (d : Reg) : List Op :=
  match src with
  | .inl r => moveTo d r
  | .inr j => [⟨d,.fetch j⟩]

def input (a : Place) (scratch : Reg) : List Op × Reg :=
  match a with
  | .inl r => ([],r)
  | .inr _ => (into a scratch,scratch)

def writeBack (a : Place) (r : Reg) (ops : List Op) : Program :=
  match a with
  | .inl d => ⟨ops ++ moveTo d r,none⟩
  | .inr j => ⟨ops,some (j,r)⟩

def workReg (a : Place) : Reg :=
  match a with
  | .inl d => d
  | .inr _ => rax

def literalOp (v : UInt64) : Data :=
  if v = 0 then .zero else if v < 0x100000000 then .li32 v.toUInt32 else .li v

def opcode : AluOp → X64AluOp
  | .add64 | .add32 => .add
  | .sub64 | .sub32 => .sub
  | .and64 | .and32 => .and
  | .or64 | .or32 => .or
  | _ => .xor

def narrow : AluOp → Bool
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .mul32 | .shl32 | .lshr32 | .ashr32 => true
  | _ => false

def regOp (op : AluOp) (r : Reg) : Data :=
  if narrow op then .rr32 (opcode op) r else .rr (opcode op) r

def shiftCode : AluOp → X64ShiftOp
  | .shl32 => .shl
  | .lshr32 => .shr
  | _ => .sar

def aluProg (op : AluOp) (d a b : Place) : Program :=
  let both := into a rax ++ into b rdx
  if op == .mul64 || op == .mul32 then
    writeBack d rax (both ++ [setReg rax (.mul (narrow op) rdx)])
  else if [.shl64,.lshr64,.ashr64,.shl32,.lshr32,.ashr32].contains op then
    let shift := if narrow op then Data.cl32 (shiftCode op)
      else if op == .ashr64 then Data.sar else Data.cl (op == .shl64)
    writeBack d rax (both ++ [setReg rcx (.mov rdx),setReg rax shift])
  else
    match d,b with
    | .inl r, .inl y =>
      if r ≠ y then ⟨into a r ++ [setReg r (regOp op y)],none⟩
      else if op == .sub64 || op == .sub32 then
        writeBack d rax (into a rax ++ [setReg rax (regOp op y)])
      else
        let (pre,x) := input a rax
        ⟨pre ++ [setReg r (regOp op x)],none⟩
    | _,_ => writeBack d rax (both ++ [setReg rax (regOp op rdx)])

def immProg (op : AluOp) (d a : Place) (k : UInt32) : Program :=
  let t := workReg d
  let imm := Int32.ofBitVec k.toBitVec
  if op == .mul64 || op == .mul32 then
    writeBack d t (into a t ++ [setReg rdx (literalOp (sext k)), setReg t (.mul (narrow op) rdx)])
  else if op == .add64 then
    let (pre,r) := input a t
    writeBack d t (pre ++ [setReg t (.addOffset r imm)])
  else
    let action := if op == .shl64 || op == .lshr64 then
        Data.si (op == .shl64) (sext k) (k &&& 63).toUInt8
      else if op == .ashr64 then Data.sari (sext k) (k &&& 63).toUInt8
      else if [.shl32,.lshr32,.ashr32].contains op then
        Data.si32 (shiftCode op) (sext k) (k &&& 31).toUInt8
      else if narrow op then Data.ri32 (opcode op) imm
      else Data.ri (opcode op) imm
    writeBack d t (into a t ++ [setReg t action])

def describe (p : AllocPlan) (sl : SinterSlot) : Program :=
  let loc := fun r => (place p r).getD (.inl rax)
  if (slotDefs sl).all (fun v => p.locOf v == .erased) then ⟨[],none⟩ else
  match sl with
  | .const64 _ d v =>
    let t := workReg (loc d)
    writeBack (loc d) t [setReg t (literalOp v)]
  | .mov _ d a =>
    match loc a with
    | .inl r => writeBack (loc d) r []
    | .inr j =>
      let t := workReg (loc d)
      writeBack (loc d) t [⟨t,.fetch j⟩]
  | .alu op d a b => aluProg op (loc d) (loc a) (loc b)
  | .aluImm op d a k => immProg op (loc d) (loc a) k
  | .select _ d c y n =>
    let (yes,rt) := input (loc y) rdx
    let (no,rf) := input (loc n) rax
    let (pre,rc) := input (loc c) rcx
    let t := workReg (loc d)
    writeBack (loc d) t (yes ++ no ++ pre ++ [⟨t,.select rc rt rf⟩])
  | .cmp c w d a b =>
    let (pre,x) := input (loc a) rax
    let (post,y) := input (loc b) rdx
    let t := workReg (loc d)
    writeBack (loc d) t (pre ++ post ++ [⟨t,.cmp c w x y⟩])
  | _ => ⟨[],none⟩

def supports (fn : SinterFunc) (p : AllocPlan) (offs : Array Nat) (cur : Nat)
    (pos : Point) (sl : SinterSlot) (live : List VReg) :=
  checkBodySlot fn p offs cur pos sl live (describe p sl) &&
  (outputs sl live).all (fun v => (place p v).isSome)

theorem bounds {fn : SinterFunc} {p : AllocPlan}
    (alloc : checkAllocNonAliasing fn p 10 = true) (v : VReg) :
    match p.locOf v with
    | .physGpr i => i.toNat < 10
    | .spill j => j < p.numSpills
    | _ => True := by
  unfold checkAllocNonAliasing checkStorage at alloc
  simp only [Id.run, pure, Pure.pure] at alloc
  split at alloc <;> try contradiction
  split at alloc <;> try contradiction
  rename_i h
  simp only [Bool.not_eq_true',Bool.not_eq_false] at h
  clear alloc
  by_cases lt : v.toNat < p.locs.size
  · simp only [AllocPlan.locOf,dite_eq_left lt]
    have hv := List.all_eq_true.mp h p.locs[v.toNat] (by
      exact Array.mem_toList_iff.mpr (Array.getElem_mem lt))
    cases he : p.locs[v.toNat] <;> rw [he] at hv <;>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hv ⊢ <;> first | trivial | exact hv.2
  · simp [AllocPlan.locOf,lt]

theorem loc_read {fn : SinterFunc} {p : AllocPlan} {v : VReg} {a : Place}
    (alloc : checkAllocNonAliasing fn p 10 = true) (s : State) (ha : place p v = some a) :
    locValX64 p s v = some (valueAt s a) := by
  have ok := bounds alloc v
  unfold place at ha
  unfold locValX64
  cases eq : p.locOf v <;> rw [eq] at ok ha <;> try contradiction
  · rename_i i
    have lt : i < 10 := by exact ok
    cases ha
    simp only [lt,↓reduceIte]
    rfl
  · cases ha
    simp only [ok,↓reduceIte,valueAt,word,address_eq]

theorem simulates_emitBodySlot_x64 {m : SinterModule} {fn : SinterFunc} {p : AllocPlan}
    {offs : Array Nat} {cur : Nat} {pos : Point} {sl : SinterSlot} {live : List VReg}
    {st : ExecState} {bs : List UInt8} {s : State}
    (alloc : checkAllocNonAliasing fn p 10 = true)
    (cert : supports fn p offs cur pos sl live = true)
    (emit : bodyView (X64.emitBodySlot? fn p offs) cur sl = some bs)
    (hm : m.funcs[0]? = some fn) (hs : Here fn pos st)
    (hb : pos.block.toNat < fn.blocks.size) (hi : fn.getSlot? pos.pc.toNat = some sl)
    (f : Frame p.numSpills s)
    (args : X64Live p s st.regs (slotUses fn sl ++ live))
    (fetch : BytesAt prof.feat s s.cpu.rip (bs.map UInt8.toBitVec)) (o : Oracle) (k : Nat) :
    ∃ st' steps t u, stepState m st = some (.next st') ∧
      runX64Steps prof o steps s k = some (t,u) ∧ Post p.numSpills s t bs.length (describe p sl).dest ∧
      X64Live p t st'.regs (slotDefs sl ++ live) := by
  obtain ⟨ok,placed⟩ := Bool.and_eq_true_iff.mp cert
  have ag : Agree p (slotUses fn sl ++ live) s (rdReg st.regs) := by
    intro v hv a ha
    exact Option.some.inj ((loc_read alloc s ha).symm.trans (args v hv))
  obtain ⟨st',n,t,u,hst,run,post,out⟩ :=
    simulates_x64_body_slot ok emit hm hs hb hi f ag fetch o k
  refine ⟨st',n,t,u,hst,run,post,?_⟩
  intro v hv
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp placed v hv)
  rw [loc_read alloc t ha,out v hv _ ha]
  rfl

namespace Examples

def fn (sl : SinterSlot) : SinterFunc :=
  SinterFunc.ofSlots "scalar" 2 .i64 #[.i64,.i64,.tok,.i64]
    #[⟨0,2,0,2,2⟩] #[sl,.ret .i64 3 2] #[0,1]

def spilled : AllocPlan :=
  { numPhysUsed := 0, numSpills := 17, locs := #[.spill 0,.spill 1,.erased,.spill 16], liveAtObs := [] }
def registers : AllocPlan :=
  { numPhysUsed := 10, numSpills := 0, locs := #[.physGpr 0,.physGpr 6,.erased,.physGpr 9], liveAtObs := [] }

def wordCases : List SinterSlot :=
  [.const64 .i64 3 0,.const64 .i64 3 77,.const64 .i64 3 0x8000000000000001,.mov .i64 3 0,
    .select .i64 3 0 1 0,.select .i64 3 1 0 1] ++
  ([AluOp.add64,.sub64,.and64,.or64,.xor64,.shl64,.lshr64,.ashr64,.mul64,
    .add32,.sub32,.and32,.or32,.xor32,.shl32,.lshr32,.ashr32,.mul32].flatMap fun op =>
    [SinterSlot.alu op 3 0 1,.aluImm op 3 0 0xffffffff,.aluImm op 3 0 257]) ++
  ([CmpCond.eq,.ne,.ult,.ule,.ugt,.uge,.slt,.sle,.sgt,.sge].flatMap fun cc =>
    [SinterSlot.cmp cc false 3 0 1,.cmp cc true 3 0 1])

def passesSlot (p : AllocPlan) (sl : SinterSlot) :=
  checkModuleWf {funcs := #[fn sl],entryFunc := 0} &&
  checkAllocNonAliasing (fn sl) p 10 && supports (fn sl) p #[] 0 ⟨0,0⟩ sl [0,1]

set_option maxRecDepth 32768 in
theorem spilled_slots : wordCases.all (passesSlot spilled) = true := by decide +kernel

set_option maxRecDepth 32768 in
theorem register_slots : wordCases.all (passesSlot registers) = true := by decide +kernel

theorem last_use :
    let p := { registers with locs := #[.physGpr 0,.physGpr 6,.erased,.physGpr 6] }
    [AluOp.add64,.sub64,.and64,.or64,.xor64].all (fun op =>
      let sl := SinterSlot.alu op 3 0 1
      checkAllocNonAliasing (fn sl) p 10 && supports (fn sl) p #[] 0 ⟨0,0⟩ sl [0]) = true := by
  decide +kernel

end Examples
end Sinter.Cert.Cfg.X
