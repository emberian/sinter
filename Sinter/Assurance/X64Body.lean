/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Paths
import Sinter.Cert.CfgX86Body
import Sinter.Cert.EmitCorrect

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

open X64Stack

/-- Caller storage in order from low to high addresses. The volatile registers
    are pushed after the fixed frame. A spill frame has five reserved words
    between its spills and saved RBP. -/
structure SavedFrame where
  resume : Addr
  volatile : List (Reg × Addr)
  spills : Words
  padding : Words
  callee : List (Reg × Addr)
  bp : Option Addr

def SavedFrame.words (f : SavedFrame) : Words :=
  f.resume :: (f.volatile.map Prod.snd).reverse ++
    f.spills.reverse ++ f.padding ++ (f.callee.map Prod.snd).reverse ++ f.bp.toList

structure FrameSpec where
  returnPC : CallFrame → Addr
  alloc : CallFrame → AllocPlan
  live : CallFrame → List VReg

def SavedFrame.matchesCaller (f : SavedFrame) (a : FrameSpec) (fr : CallFrame) : Prop :=
  f.resume = a.returnPC fr ∧
  (f.bp.isSome → f.padding.length + f.callee.length = 5) ∧
  (f.spills ≠ [] → f.bp.isSome) ∧
  ∀ v ∈ a.live fr, let val := (rdReg fr.callerRegs v).toBitVec
    match (a.alloc fr).locOf v with
    | .physGpr p => (regOf (X64.physGprOf p).toNat,val) ∈ f.volatile ++ f.callee
    | .spill i => f.spills[i.toNat]? = some val
    | _ => False

/-- Saved continuations below the currently executing function. The machine
    stack is read by StackAt, with the head at the lowest address. -/
inductive X64StackFramesInv (a : FrameSpec) : List CallFrame → Words → Prop
  | root : X64StackFramesInv a [] [0x100]
  | call {fr fs xs} (f : SavedFrame) : f.matchesCaller a fr → X64StackFramesInv a fs xs →
      X64StackFramesInv a (fr :: fs) (f.words ++ xs)

theorem X64StackFramesInv.resume {a : FrameSpec} {fr fs xs}
    (h : X64StackFramesInv a (fr :: fs) xs) :
    ∃ f : SavedFrame, ∃ ys, f.matchesCaller a fr ∧ xs = f.words ++ ys ∧ X64StackFramesInv a fs ys := by
  cases h with
  | call f ok rest => exact ⟨f,_,ok,rfl,rest⟩

namespace Body

def scalar : SinterSlot → Bool
  | .const64 .. | .mov .. | .alu .. | .aluImm .. | .cmp .. | .select .. | .observePt .. => true
  | _ => false

def AtNext (st : ExecState) (σ : Subst) (out : Option StepOutcome) : Prop :=
  ∃ st', out = some (.next st') ∧ st'.funcId = st.funcId ∧ st'.blkId = st.blkId ∧
    st'.pc = st.pc + 1 ∧ st'.frames = st.frames ∧ st'.arenas = st.arenas ∧
    st'.regs.size = st.regs.size ∧ Models (rdReg st.regs) σ st'.regs

variable {m : SinterModule} {fn : SinterFunc} {st : ExecState} {sl : SinterSlot}
  {pos dst : Point} {σ : Subst}

private theorem assignment (sz : st.regs.size = fn.numRegs.toNat) (d : VReg) (e : Term)
    (hi : Array UInt64) (ok : assign fn pos d e = some (.toPoint dst σ)) :
    AtNext st σ (some (.next {st with
      pc := st.pc + 1,
      regs := wrReg st.regs d (e.val (rdReg st.regs)), regsHi := hi})) := by
  unfold assign at ok
  split at ok <;> try contradiction
  rename_i lt
  cases ok
  have init : Models (rdReg st.regs) .var st.regs := fun _ => rfl
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,wrReg_size ..,init.write d e (by rw [sz]; exact lt)⟩

/-- No restriction on the function index, previous observations or callers. -/
theorem source (atFn : m.funcs[st.funcId.toNat]? = some fn)
    (blk : st.blkId.toNat < fn.blocks.size) (slot : fn.getSlot? st.pc.toNat = some sl)
    (sz : st.regs.size = fn.numRegs.toNat) (sc : scalar sl = true)
    (ok : target fn pos false sl = some (.toPoint dst σ)) :
    AtNext st σ (stepState m st) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atFn
  have hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by rw [eq]; exact blk
  unfold stepState stepWith
  rw [dite_eq_left lt,dite_eq_left hb,eq,slot]
  cases sl with
  | const64 _ d v => exact assignment sz d (.lit v) (wrRegHi st.regs.size st.regsHi d 0) ok
  | mov _ d x => exact assignment sz d (.var x) (wrRegHi st.regs.size st.regsHi d (rdReg st.regsHi x)) ok
  | alu op d a b =>
    cases op <;> simp only [target,allowed,Bool.false_eq_true,↓reduceIte,reduceCtorEq] at ok <;>
      first | contradiction | exact assignment sz _ _ st.regsHi ok
  | aluImm op d a k =>
    cases op <;> simp only [target,allowed,Bool.false_eq_true,↓reduceIte,reduceCtorEq] at ok <;>
      first | contradiction | exact assignment sz _ _ st.regsHi ok
  | select _ d c y n =>
    exact assignment sz d (.select (.var c) (.var y) (.var n)) (wrRegHi st.regs.size st.regsHi d
      (if rdReg st.regs c != 0 then rdReg st.regsHi y else rdReg st.regsHi n)) ok
  | cmp cc w d x y => exact assignment sz d (.cmp cc w (.var x) (.var y)) st.regsHi ok
  | observePt =>
    simp only [target,Option.some.injEq,Dest.toPoint.injEq] at ok
    rw [← ok.2]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  | _ => contradiction

/-- Addresses specified here protect the suspended caller, descriptor
    table and arena contents from spills in this particular activation. -/
structure Context where
  code : ByteArray
  abi : FrameSpec
  saved : Words
  table : Addr
  heap : Option Addr
  protectedWords : List Addr

structure Inv (ctx : Context) (p : AllocPlan) (live : List VReg) (st : ExecState) (s : State) : Prop where
  world : World ctx.code s
  frame : Frame p.numSpills s
  liveRegs : X64Live p s st.regs live
  callers : X64StackFramesInv ctx.abi st.frames ctx.saved
  stack : StackAt s.proc.mm.mem ctx.saved
  table : s.cpu.gpr.r15 = ctx.table
  pin : ∀ addr, ctx.heap = some addr → s.cpu.gpr.r11 = addr
  area : ∀ i, i < p.numSpills → let a := address s.cpu.gpr.rbp i
    a.toNat + 8 ≤ 0x12000 ∧ (∀ n, n ≤ ctx.saved.length → Apart a (top n)) ∧
      (∀ b ∈ ctx.protectedWords, Apart a b)

private theorem stackPreserved {s t : State} {n len} {dest} {xs : Words}
    (post : Post n s t len dest) (h : StackAt s.proc.mm.mem xs)
    (away : ∀ i r, dest = some (i,r) → ∀ j, j ≤ xs.length → Apart (address s.cpu.gpr.rbp i) (top j)) :
    StackAt t.proc.mm.mem xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨(post.other _ (fun i r e => away i r e _ (by simp))).trans h.1,
      ih h.2 (fun i r e j hj => away i r e j (by simp; omega))⟩

variable {s t : State} {p : AllocPlan} {ctx : Context} {live : List VReg} {u : X.Program}

def pins (ctx : Context) (u : X.Program) :=
  ∀ a ∈ u.ops, a.d ≠ r15 ∧ (ctx.heap.isSome → a.d ≠ r11)

private theorem preserve {len : Nat} {st' : ExecState} {after : List VReg}
    (inv : Inv ctx p live st s) (same : st'.frames = st.frames)
    (post : Post p.numSpills s t len u.dest) (fx : Effects u s t) (safe : pins ctx u)
    (ok : u.ok p.numSpills = true) (out : X64Live p t st'.regs after) :
    Inv ctx p after st' t ∧ ∀ a ∈ ctx.protectedWords, word t.proc.mm.mem a = word s.proc.mm.mem a := by
  have lim (i r) (e : u.dest = some (i,r)) : i < p.numSpills := by
    have hd := (Bool.and_eq_true_iff.mp ok).2
    rw [e] at hd
    exact of_decide_eq_true hd
  have w := inv.world
  have world : World ctx.code t := by
    refine ⟨post.frame.tf,post.frame.ac,by rw [post.thread,w.sh],fx.pk.trans w.pk,
      post.frame.privatePages,?_,?_⟩
    · intro a acc range
      rcases fx.mem with eq | ⟨i,r,v,_,eq⟩
      · rw [eq,w.checks a acc range]
      · rw [eq,writeCheck w.priv,w.checks a acc range]
    · intro a ha range
      rcases fx.mem with eq | ⟨i,r,v,hd,eq⟩
      · rw [eq,w.text a ha range]
      · rw [eq,untouched w.priv,w.text a ha range]
        intro j hj e
        have b := (inv.area i (lim _ _ hd)).1
        simp only [toBytesLE,List.length_map,List.length_range] at hj
        rw [e,Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat] at ha
        omega
  refine ⟨⟨world,post.frame,out,by rw [same]; exact inv.callers,
    stackPreserved post inv.stack (fun i r e => (inv.area i (lim _ _ e)).2.1),
    (fx.regs r15 (by decide) (fun a ha => (safe a ha).1)).trans inv.table,?_,?_⟩,?_⟩
  · intro addr eq
    exact (fx.regs r11 (by decide) (fun a ha => (safe a ha).2 (by rw [eq]; rfl))).trans (inv.pin _ eq)
  · rw [post.bp]; exact inv.area
  · intro a ha
    exact post.other a (fun i r e => (inv.area i (lim _ _ e)).2.2 a ha)

/-- A program can implement an SSA assignment or the simultaneous
substitution on a block edge. Only live outputs need a denotation. -/
def realizes (p : AllocPlan) (before after : List VReg) (u : X.Program) (σ : Subst) : Bool :=
  let ini := initial p before
  let g := fun r => ini (.inl r)
  let z := fun i => ini (.inr i)
  after.all fun v =>
    match place p v with
    | none => false
    | some (.inl r) => denotes (u.regs g z r) (σ v)
    | some (.inr i) => denotes (u.cells g z i) (σ v)

theorem program_inv {after : List VReg} {st' : ExecState}
    (alloc : checkAllocNonAliasing fn p 10 = true) (inv : Inv ctx p live st s)
    (same : st'.frames = st.frames) (models : Models (rdReg st.regs) σ st'.regs)
    (verified : realizes p live after u σ = true) (safe : pins ctx u)
    (ok : u.ok p.numSpills = true) (fetch : BytesAt prof.feat s s.cpu.rip u.bytes)
    (o : Oracle) (k : Nat) :
    ∃ t j, Reach o (s,k) (t,j) ∧ t.cpu.rip = s.cpu.rip.add u.bytes.length ∧
      t.cpu.gpr.rsp = s.cpu.gpr.rsp ∧ t.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      Inv ctx p after st' t ∧
      ∀ a ∈ ctx.protectedWords, word t.proc.mm.mem a = word s.proc.mm.mem a := by
  have args : Agree p live s (rdReg st.regs) :=
    fun v hv _ ha => Option.some.inj ((loc_read alloc s ha).symm.trans (inv.liveRegs v hv))
  let ini := initial p live
  have hg : Holds (rdReg st.regs) (fun r => ini (.inl r)) (file s) :=
    fun r => args.initial (.inl r)
  have hz : Tracks (rdReg st.regs) (fun i => ini (.inr i)) s :=
    fun i => args.initial (.inr i)
  obtain ⟨⟨t,j⟩,⟨steps,run⟩,post,g,z,fx⟩ := runProgramEffects o k u inv.frame hg hz ok fetch
  refine ⟨t,j,⟨steps,run⟩,post.pc,post.sp,post.bp,preserve inv same post fx safe ok ?_⟩
  intro v hv
  have valid := List.all_eq_true.mp verified v hv
  cases ha : place p v with
  | none => rw [ha] at valid; contradiction
  | some a =>
    rw [loc_read alloc t ha]
    change some _ = some (rdReg st'.regs v)
    rw [models v]
    rw [ha] at valid
    cases a with
    | inl r =>
      obtain ⟨e,he,vEq⟩ := denotes_sound (rdReg st.regs) valid
      exact congrArg some ((g r e he).trans vEq)
    | inr i =>
      obtain ⟨e,he,vEq⟩ := denotes_sound (rdReg st.regs) valid
      exact congrArg some ((z i e he).trans vEq)

/-- A static description is checked once, independently of registers, arena
    contents, the call stack, oracle, and cursor. -/
theorem allocated_slot {offs : Array Nat} {cur : Nat} {bs : List UInt8}
    (alloc : checkAllocNonAliasing fn p 10 = true)
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (blk : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some sl) (sz : st.regs.size = fn.numRegs.toNat)
    (sc : scalar sl = true) (cert : supports fn p offs cur ⟨st.blkId,st.pc⟩ sl live = true)
    (safe : pins ctx (describe p sl)) (emit : bodyView (X64.emitBodySlot? fn p offs) cur sl = some bs)
    (inv : Inv ctx p (slotUses fn sl ++ live) st s)
    (fetch : BytesAt prof.feat s s.cpu.rip (bs.map UInt8.toBitVec)) (o : Oracle) (k : Nat) :
    ∃ st' steps t j, stepState m st = some (.next st') ∧ st'.funcId = st.funcId ∧
      st'.blkId = st.blkId ∧ st'.pc = st.pc+1 ∧ st'.frames = st.frames ∧ st'.arenas = st.arenas ∧
      st'.regs.size = fn.numRegs.toNat ∧ runX64Steps prof o steps s k = some (t,j) ∧
      t.cpu.rip = s.cpu.rip.add bs.length ∧ t.cpu.gpr.rsp = s.cpu.gpr.rsp ∧ t.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      Inv ctx p (outputs sl live) st' t ∧
      ∀ a ∈ ctx.protectedWords, word t.proc.mm.mem a = word s.proc.mm.mem a := by
  obtain ⟨cert,placed⟩ := Bool.and_eq_true_iff.mp cert
  unfold checkBodySlot at cert
  simp only [Bool.and_eq_true,decide_eq_true_eq,emit,Option.map_some,Option.some.injEq] at cert
  obtain ⟨⟨⟨_,ok⟩,eq⟩,out⟩ := cert
  rw [eq] at fetch
  split at out <;> try contradiction
  rename_i pt σ tg
  obtain ⟨st',step,funEq,bEq,pcEq,same,arenas,size,models⟩ := source atFn blk slot sz sc tg
  have verified : realizes p (slotUses fn sl ++ live) (outputs sl live) (describe p sl) σ = true := by
    apply List.all_eq_true.mpr
    intro v hv
    have valid := List.all_eq_true.mp out v hv
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp placed v hv)
    rw [ha] at valid
    rw [ha]
    cases a <;> exact valid
  obtain ⟨t,j,⟨steps,run⟩,pc,sp,bp,last⟩ :=
    program_inv alloc inv same models verified safe ok fetch o k
  have len : bs.length = (describe p sl).bytes.length := by rw [← eq,List.length_map]
  exact ⟨st',steps,t,j,step,funEq,bEq,pcEq,same,arenas,size.trans sz,run,by rw [len]; exact pc,
    sp,bp,last⟩

/-- A static description is checked once, independently of registers, arena
    contents, the call stack, oracle, and cursor. -/
theorem simulates_emitBodySlot {offs : Array Nat} {cur : Nat} {bs : List UInt8}
    (wf : checkFuncWf m.funcs fn = true) (plan : p = linearScanAlloc fn 10 12)
    (atFn : m.funcs[st.funcId.toNat]? = some fn) (blk : st.blkId.toNat < fn.blocks.size)
    (slot : fn.getSlot? st.pc.toNat = some sl) (sz : st.regs.size = fn.numRegs.toNat)
    (sc : scalar sl = true) (cert : supports fn p offs cur ⟨st.blkId,st.pc⟩ sl live = true)
    (safe : pins ctx (describe p sl)) (emit : bodyView (X64.emitBodySlot? fn p offs) cur sl = some bs)
    (inv : Inv ctx p (slotUses fn sl ++ live) st s)
    (fetch : BytesAt prof.feat s s.cpu.rip (bs.map UInt8.toBitVec)) (o : Oracle) (k : Nat) :
    ∃ st' steps t j, stepState m st = some (.next st') ∧ st'.funcId = st.funcId ∧
      st'.blkId = st.blkId ∧ st'.pc = st.pc+1 ∧ st'.frames = st.frames ∧ st'.arenas = st.arenas ∧
      st'.regs.size = fn.numRegs.toNat ∧ runX64Steps prof o steps s k = some (t,j) ∧
      t.cpu.rip = s.cpu.rip.add bs.length ∧ t.cpu.gpr.rsp = s.cpu.gpr.rsp ∧ t.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      Inv ctx p (outputs sl live) st' t ∧
      ∀ a ∈ ctx.protectedWords, word t.proc.mm.mem a = word s.proc.mm.mem a := by
  have alloc : checkAllocNonAliasing fn p 10 = true := by
    rw [plan]; exact RegAlloc.linearScanAlloc_nonAliasing fn wf _ _ _
  exact allocated_slot alloc atFn blk slot sz sc cert safe emit inv fetch o k

end Body
end Sinter.Assurance
