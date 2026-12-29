/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgScheduler
import Sinter.Cert.CfgX86
import Sinter.Cert.CfgArm

/-!
# Simultaneous block arguments

Use distinct symbols for the incoming values and follow the actual scheduler
in order. The final test compares every destination to its *original* source.
This works for cycles, fanout and identity edges. The prefix may contain a
conditional guard. The suffix may be a jump or empty for fallthrough.
-/
set_option autoImplicit false
namespace Sinter.Cert.Cfg
open Sinter.Ir Sinter.Backend Compositional ZellicX86

structure Copies (I : Type) where
  isa : ISA I
  reg : UInt8 → Option Reg
  tmp : Reg
  mov : Reg → Reg → I

def xCopies : Copies X.Ins :=
  ⟨X.isa,fun p => if p < 10 then some (regOf (X64.physGprOf p).toNat) else none,
    2,fun d s => .set d (.mov s)⟩

def aCopies : Copies A.Ins :=
  ⟨A.isa,fun p => if p < 12 then some (regOf (Arm64.physGprOf p).toNat) else none,
    14,fun d s => .set d (.mov s)⟩

variable {I S : Type}

def physical (a : Copies I) (plan : AllocPlan) (x : VReg) : Option Reg :=
  match plan.locOf x with
  | .physGpr p => a.reg p
  | _ => none

def lowerMove (a : Copies I) (plan : AllocPlan) : ParallelMove → Option I
  | .copy x y => do return a.mov (← physical a plan y) (← physical a plan x)
  | .save x => do return a.mov a.tmp (← physical a plan x)
  | .restore y => do return a.mov (← physical a plan y) a.tmp

def scheduled (a : Copies I) (p : AllocPlan) (xs ys : List VReg) :=
  (scheduleParallelMoves p p xs ys false).mapM (lowerMove a p)

/-- Concrete program counters allow the same lemma for a local conditional
    skip, a taken backward jump, or an edge to the very next instruction. -/
structure Edge (I : Type) where
  before : List I
  after : List I
  pc : Addr
  offsets : Array Nat
  dest : UInt16
  live : List (Reg × VReg)
  cond : Guard

def checkTransfer (a : Copies I) (code : ByteArray) (p : AllocPlan) (xs ys : List VReg)
    (e : Edge I) : Bool :=
  xs.length == ys.length &&
  match scheduled a p xs ys, e.offsets[e.dest.toNat]? with
  | some moves, some off =>
    match walk a.isa code e.cond ⟨e.pc,inputs e.live⟩ (e.before ++ moves ++ e.after) with
    | none => false
    | some endPoint =>
      endPoint.addr == a.isa.base.add off &&
      (xs.zip ys).all fun (x,y) =>
        match physical a p x, physical a p y with
        | some r,some d =>
          decide (inputs e.live r = some (.var x)) && decide (endPoint.bank d = some (.var x))
        | _, _ => false
  | _, _ => false

def Transfer (a : Copies I) (p : AllocPlan) (xs ys : List VReg) (ρ : Values) (f g : File) :=
  xs.length = ys.length ∧ ∀ z ∈ xs.zip ys, ∃ r d,
    physical a p z.1 = some r ∧ physical a p z.2 = some d ∧ f r = ρ z.1 ∧ g d = f r

theorem schedule_sound {a : Copies I} {code : ByteArray} {p : AllocPlan} {xs ys : List VReg}
    {e : Edge I} {ρ : Values} {s : S} (M : Semantics a.isa code S)
    (ok : checkTransfer a code p xs ys e = true)
    (hr : M.ready s e.pc) (cond : Enabled ρ e.cond)
    (live : Holds ρ (inputs e.live) (M.file s)) :
    ∃ t off, e.offsets[e.dest.toNat]? = some off ∧ M.reach s t ∧ M.ready t (a.isa.base.add off) ∧
      Transfer a p xs ys ρ (M.file s) (M.file t) := by
  unfold checkTransfer at ok
  obtain ⟨len,ok⟩ := Bool.and_eq_true_iff.mp ok
  split at ok <;> try contradiction
  rename_i moves off hmov hoff
  split at ok <;> try contradiction
  rename_i v hv
  obtain ⟨addr,regs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨t,rt,ht,gt⟩ := walk_sound M hv hr cond live
  refine ⟨t,off,hoff,rt,(beq_iff_eq.mp addr) ▸ ht,beq_iff_eq.mp len,?_⟩
  rintro ⟨x,y⟩ hxy
  have h := List.all_eq_true.mp regs _ hxy
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i r d hx hy
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have eq : M.file s r = ρ x := live _ _ (of_decide_eq_true h1)
  exact ⟨r,d,hx,hy,eq,(gt _ _ (of_decide_eq_true h2)).trans eq.symm⟩

theorem scheduleParallelMoves_x64 {code : ByteArray} {p : AllocPlan} {xs ys : List VReg}
    {e : Edge X.Ins} {ρ : Values} {s : State} (o : Oracle) (k : Nat)
    (ok : checkTransfer xCopies code p xs ys e = true)
    (hr : X.Ready code s e.pc) (cond : Enabled ρ e.cond)
    (live : Holds ρ (inputs e.live) (X.file s)) :
    ∃ steps t u off, e.offsets[e.dest.toNat]? = some off ∧
      runX64Steps Scalar.baseProfile o steps s k = some (t,u) ∧
      t.cpu.rip = X.isa.base.add off ∧ t.cpu.gpr.rsp = s.cpu.gpr.rsp ∧
      t.cpu.gpr.rbp = s.cpu.gpr.rbp ∧ t.proc.mm.mem = s.proc.mm.mem ∧
      Transfer xCopies p xs ys ρ (X.file s) (X.file t) := by
  obtain ⟨⟨t,u⟩,off,hof,⟨n,run⟩,ht,hf⟩ :=
    schedule_sound (s := (s,k)) (X.machine code o) ok hr cond live
  change X.Ready code t _ at ht
  exact ⟨n,t,u,off,hof,run,ht.rip,ht.sp.trans hr.sp.symm,ht.bp.trans hr.bp.symm,
    ht.mem.trans hr.mem.symm,hf⟩

theorem scheduleParallelMoves_arm64 {code : ByteArray} {p : AllocPlan} {xs ys : List VReg}
    {e : Edge A.Ins} {ρ : Values} {s : ArmState}
    (ok : checkTransfer aCopies code p xs ys e = true)
    (hr : A.Ready code s e.pc) (cond : Enabled ρ e.cond)
    (live : Holds ρ (inputs e.live) (A.file s)) :
    ∃ steps t off, e.offsets[e.dest.toNat]? = some off ∧
      runArm64Steps steps s = t ∧ read_err t = .None ∧ read_pc t = A.isa.base.add off ∧
      r (.GPR 31#5) t = r (.GPR 31#5) s ∧ r (.GPR 29#5) t = r (.GPR 29#5) s ∧
      r (.GPR 30#5) t = r (.GPR 30#5) s ∧ Transfer aCopies p xs ys ρ (A.file s) (A.file t) := by
  obtain ⟨t,off,hof,⟨n,run⟩,ht,hf⟩ :=
    schedule_sound (s := s) (A.machine code) ok hr cond live
  change A.Ready code t _ at ht
  exact ⟨n,t,off,hof,run,ht.err,ht.pos,ht.sp.trans hr.sp.symm,ht.fp.trans hr.fp.symm,
    ht.lr.trans hr.lr.symm,hf⟩

#trjitt_verify_axioms schedule_sound
#trjitt_verify_axioms scheduleParallelMoves_x64
#trjitt_verify_axioms scheduleParallelMoves_arm64
end Sinter.Cert.Cfg
