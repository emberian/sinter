/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Cycle
import Sinter.Assurance.X64CycleCheck
import Sinter.Assurance.X64Saves
import Sinter.Assurance.X64WordSlots
import Sinter.Assurance.X64Control
import Sinter.Assurance.X64FrameRead
import Sinter.Assurance.X64Spill
import Sinter.Assurance.X64Entry
import Sinter.Assurance.X64Recursive
import Sinter.Assurance.X64Source
import Sinter.Assurance.X64Branch
import Sinter.Assurance.NativeX64Boundary
import Sinter.Assurance.NativeX64Adjust
import Sinter.Assurance.NativeX64Recursive

/-! The inductive paths cover Example.recursive and Cycle.program.
    X64Entry covers procedure selection and the incoming argument page.
    Native.CheckedCall.simulation runs at the public mapping address with
    an explicit loader, a relative stack and arbitrary monitor budget.
    Native.Recursion.simulation lifts the recursive example below to
    that contract with 16 bytes per nested call and 8 for the base. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Example

def spec : FrameSpec :=
  { returnPC := fun _ => 0x20029
    alloc := fun _ => linearScanAlloc triple 10 12
    live := fun _ => [] }

theorem saveCaller {fs : List CallFrame} {xs : Words} (h : X64StackFramesInv spec fs xs)
    (x : UInt64) (saved : Addr) :
    X64StackFramesInv spec (caller x :: fs) (0x20029 :: saved :: xs) := by
  let f : SavedFrame := ⟨0x20029,[],[],[],[(r15,saved)],none⟩
  exact .call f (by simp [SavedFrame.matchesCaller,f,spec]) h

/-- Induction on the argument, with an arbitrary suspended caller chain,
    return address, remaining IR fuel, registers and arena array. Each level
    pushes exactly one callee-save and one return address. -/
theorem recursive_segment (n : Nat) (x : UInt64) (count : x.toNat = n)
    (g : Gprs) (arg : g.rsi = x.toBitVec)
    (ra : Addr) (can : ra.canonical prof.feat.la57 = true) (xs : Words) (fs : List CallFrame)
    (chain : X64StackFramesInv spec fs (ra :: xs)) (room : xs.length + 2*n + 2 ≤ 512)
    (fuel : Nat) (ar : Array ArenaView) :
    ∃ y f, runSteps (fuel + 5*n + 2) recursive (enter x fs ar) = leave fuel y fs ar ∧
      Segment image 0x2000f g (ra :: xs) ra f xs ∧ f.rax = y.toBitVec ∧ f.r15 = g.r15 := by
  induction n generalizing x g ra xs fs fuel with
  | zero =>
    have hx : x = 0 := UInt64.toNat_inj.mp count
    subst x
    obtain ⟨u,start,a,_⟩ := dispatch g (ra :: xs) (by simp; omega)
    have z : g.rsi = 0 := arg
    rw [ite_eq_left z] at start
    obtain ⟨f,last,v,saved⟩ := baseCase u g.r15 ra xs can
    exact ⟨0,f,baseEval fuel fs ar,start.trans last,v.trans (a.trans z),saved⟩
  | succ n ih =>
    have nz : x ≠ 0 := by intro e; rw [e] at count; change 0 = _ at count; omega
    have pred : (x-1).toNat = n := by
      rw [UInt64.toNat_sub,show (1 : UInt64).toNat = 1 from rfl,count]
      omega
    obtain ⟨u,start,a,_⟩ := dispatch g (ra :: xs) (by simp; omega)
    have nz' : g.rsi ≠ 0 := by
      rw [arg]; intro h; exact nz (UInt64.eq_of_toBitVec_eq h)
    rw [ite_eq_right nz'] at start
    obtain ⟨v,call,b,_,_⟩ := descend u (g.r15 :: ra :: xs) (by simp; omega)
    have arg' : v.rsi = (x-1).toBitVec := by rw [b,a,arg]; rfl
    obtain ⟨y,f,ev,exec,ans,_⟩ := ih (x-1) pred v arg' 0x20029 (by decide +kernel)
      (g.r15 :: ra :: xs) (caller x :: fs) (saveCaller chain x g.r15) (by simp; omega) (fuel+2)
    obtain ⟨t,last,r,saved⟩ := resume f g.r15 ra xs can
    refine ⟨y+3,t,?_,start.trans (call.trans (exec.trans last)),by rw [r,ans]; rfl,saved⟩
    rw [show fuel + 5*(n+1) + 2 = (fuel+2 + 5*n + 2) + 3 by omega,
      nextEval x nz,ev,leaveEval]

end Example

open Example

/-- The emitted public wrapper and recursive three-block procedure, for all
    arguments fitting the mapped stack, all terminating fuels and all oracles.
    No machine execution is used to establish an input premise. -/
theorem emitModuleX64_multifunc_simulates_zellic
    {code : ByteArray} {w : X64.X64ModWitness} (emit : X64.emitModuleX64 recursive = some (code,w))
    (o : Oracle) {x rv : UInt64} {a a' : Array ArenaView} {sn : List ObserveSnap} {fuel : Nat}
    (bound : x.toNat ≤ 255) (ev : evalModule fuel recursive [x] a = some (.returned rv a' sn)) :
    ∃ n s k, runX64Steps prof o n (x64ModuleCallEntry recursive code w [x] a) 0 = some (s,k) ∧
      s.cpu.gpr.rax = rv.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  obtain ⟨wit,real,zero⟩ := emitted
  rw [emit] at real
  obtain ⟨e1,e2⟩ := Prod.mk.inj (Option.some.inj real)
  subst code wit
  have initial := X64MachineInv.entry recursive image w [x] a
  rw [zero] at initial
  cases fuel with
  | zero => contradiction
  | succ fuel =>
    rw [enterEval] at ev
    obtain ⟨u,jump,arg,_,_⟩ := tail (x64ModuleCallEntry recursive image w [x] a).cpu.gpr [0x100] (by decide)
    obtain ⟨y,f,e,run,r,_⟩ := recursive_segment x.toNat x rfl u arg 0x100 (by decide +kernel)
      [] [] .root (by simp; omega) 0 a
    have same : rv = y := return_unique ev e
    obtain ⟨⟨s,k⟩,⟨n,steps⟩,inv⟩ := jump.trans run _ initial o 0
    have regs : s.cpu.gpr = f := inv.regs
    exact ⟨n,s,k,steps,by rw [regs,same,r],inv.rip,by rw [regs,inv.sp]; rfl⟩

theorem recursive_witness (o : Oracle) :
    checkModuleWf recursive = true ∧ evalModule 23 recursive [4] #[] = some (.returned 12 #[] []) ∧
    ∃ code w, X64.emitModuleX64 recursive = some (code,w) ∧ checkNativeModuleX64 recursive code w = true ∧
      ∃ n s k, runX64Steps prof o n (x64ModuleCallEntry recursive code w [4] #[]) 0 = some (s,k) ∧
        s.cpu.gpr.rax = 12 ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  obtain ⟨w,ok,_⟩ := emitted
  have ev : evalModule 23 recursive [4] #[] = some (.returned 12 #[] []) := by
    rw [evalModule_eq_indexed]; rfl
  exact ⟨by decide +kernel,ev,image,w,ok,X64.emitModuleX64_sound ok,
    emitModuleX64_multifunc_simulates_zellic ok o (by decide) ev⟩

namespace Body
open X64Stack

def rootContext (code : ByteArray) (abi : FrameSpec) (protectedWords : List Addr) : Context :=
  ⟨code,abi,[0x100],BitVec.ofNat 64 (CallImage.table code),none,protectedWords⟩

/-- A frameless procedure whose incoming arguments are already in the
allocated locations. The return word, descriptor register and code
mapping come from the public module entry itself. -/
theorem module_path {m : SinterModule} {fn : SinterFunc} {code : ByteArray} {w : X64.X64ModWitness}
    {p : AllocPlan} {G : Sites} {args : List UInt64} {ar : Array ArenaView}
    {b : SinterBlock} {params : List VReg} {n : Nat} {t : ExecState}
    {abi : FrameSpec} {protectedWords : List Addr}
    (checked : checkNativeModuleX64 m code w = true)
    (atFn : m.funcs[m.entryFunc.toNat]? = some fn) (first : fn.blocks[0]? = some b)
    (formals : fn.getArgs b.paramsOff b.paramsCnt = some params) (len : params.length = args.length)
    (plan : p = w.funcs[m.entryFunc.toNat]!.alloc) (spills : p.numSpills = 0)
    (address : G.addr ⟨0,b.startOp⟩ =
      BitVec.ofNat 64 (0x20000 + w.funcs[m.entryFunc.toNat]!.entryOff))
    (incoming : X64Live p (x64ModuleCallEntry m code w args ar)
      (start m fn b params args ar).regs (G.live ⟨0,b.startOp⟩))
    (path : Path m (Covered (rootContext code abi protectedWords) fn p G) n
      (start m fn b params args ar) t) (o : Oracle) :
    (∀ fuel, evalModule (fuel+n) m args ar = runSteps fuel m t) ∧
    ∃ steps s k, runX64Steps prof o steps (x64ModuleCallEntry m code w args ar) 0 = some (s,k) ∧
      s.cpu.rip = G.addr (point t) ∧ s.cpu.gpr.rsp = 0x11ff8 ∧
      Inv (rootContext code abi protectedWords) p (G.live (point t)) t s ∧
      ∀ a ∈ protectedWords, word s.proc.mm.mem a =
        word (x64ModuleCallEntry m code w args ar).proc.mm.mem a := by
  let s := x64ModuleCallEntry m code w args ar
  have init := X64MachineInv.entry m code w args ar
  have no (i : UInt16) (h : i < p.numSpills) : False := by rw [spills] at h; exact Nat.not_lt_zero i.toNat h
  have frame : Frame p.numSpills s :=
    ⟨init.world.tf,init.world.ac,init.world.priv,fun i hi => (no i hi).elim,
     fun i hi => (no i hi).elim,fun i hi => (no i hi).elim⟩
  have h : AtSite (rootContext code abi protectedWords) fn p G m.entryFunc
      (start m fn b params args ar) (s,0) :=
    ⟨rfl,start_size ..,init.rip.trans address.symm,init.world,frame,incoming,.root,init.stack,
      rfl,by intros; contradiction,fun i hi => (no i hi).elim⟩
  obtain ⟨⟨u,k⟩,⟨⟨steps,run⟩,sp,_,words⟩,out⟩ := path_checked checked atFn plan path h o
  exact ⟨Path.entry atFn first formals len path,steps,u,k,run,out.rip,sp,out.inv,words⟩

end Body
end Sinter.Assurance
