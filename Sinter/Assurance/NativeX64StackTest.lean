/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64StackGraph
import Sinter.Assurance.X64Examples

/-! The selected entry sums SysV arguments six through eight. Their
nonzero offsets are relative to the incoming return address. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

namespace Sinter.Assurance.Native.Incoming
open Sinter.Ir Sinter.Cert Sinter.Backend ZellicX86 Example
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

/-- The register-only validator rejects this function. Redirecting the
first load to the second slot must fail under the stack validator. -/
theorem eight_certified :
    checkModuleWf eightM = true ∧
    (X64.emitModuleX64 eightM).any (fun (code,w) =>
      w.funcs[eightM.entryFunc.toNat]!.entryOff == 2 &&
      !RegGraph.validate eightM code w && validate eightM code w &&
      !validate eightM (code.set! 6 16) w) = true := by
  decide +kernel

theorem eight_eval (a b c d e x y z : UInt64) (vs : Arenas) :
    evalModule 3 eightM [a,b,c,d,e,x,y,z] vs = some (.returned (x+y+z) vs []) := by
  witness_refl

theorem eight_execution {code w origin img vs reserve table sp}
    (em : X64.emitModuleX64 eightM = some (code,w))
    (mapped : XMapping code w.funcs[eightM.entryFunc.toNat]!.entryOff origin img)
    (a b c d e x y z : UInt64)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code [a,b,c,d,e,x,y,z] vs reserve table sp)
    (can : accessible sp (transfers eightM w) = true) :
    ∃ s : State, Placement.x64 origin img code [a,b,c,d,e,x,y,z] vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code 2 [a,b,c,d,e,x,y,z] vs (.returned (x+y+z) vs []) s := by
  have h := eight_certified.2
  simp only [em,Option.any_some,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1.1.1]
  exact validate_sound h.1.2 mapped iso placed can (eight_eval ..)

/-- A positive counterpart to the placement obstruction below. For
the same code, all eight argument words and any caller reservation up
to 2^45 bytes, exhibit the initial state and the complete execution. -/
theorem eight_raw (a b c d e x y z : UInt64) {reserve : Nat} (room : reserve ≤ 2^45) :
    ∃ code w, X64.emitModuleX64 eightM = some (code,w) ∧
      ∃ s : State, Placement.x64 xBase code code [a,b,c,d,e,x,y,z] #[] reserve
        s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
        XExecutionFrom xBase code code 2 [a,b,c,d,e,x,y,z] #[] (.returned (x+y+z) #[] []) s := by
  have shape : (X64.emitModuleX64 eightM).any (fun (code,_) => code.size == 27) = true := by
    decide +kernel
  cases em : X64.emitModuleX64 eightM with
  | none => rw [em] at shape; contradiction
  | some pair =>
    obtain ⟨code,w⟩ := pair
    simp only [em,Option.any_some,beq_iff_eq] at shape
    have place : Placement.x64 xBase code code [a,b,c,d,e,x,y,z] #[] (2^45) 0 0x7ffffff00008 := by
      refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
      all_goals simp [Placement.Span.clear,Placement.Span.apart,xBase,
        Object.Elf64Exe.base,Object.Elf64Exe.codeOff,shape]
    have iso : LogicalRelation.Isolated #[] := by simp [LogicalRelation.Isolated]
    exact ⟨code,w,rfl,eight_execution em .raw a b c d e x y z iso
      (place.shrink room) (accessible_low (by decide) _)⟩

def edgeSP : Addr := 0x7ffffffffff8

private theorem denied (s : State) (a : Addr) (ac : s.cpu.rflags.ac = false) (sp : a = edgeSP) :
    checkAccess profile.feat s ⟨a+8,true⟩ .read 8 = Pure.pure (some (.ok (.ss 0))) := by
  rw [sp,checkAccess,checkBytes,ite_eq_right (by simp [ac])]
  rfl

theorem stack_fault {s : State} {o : Oracle} (quiet : IsaSimulation.X86.Quiet profile o)
    (k : Nat) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (bus : (s.proc.sighand Signal.SIGBUS).disp = .default) (sp : s.cpu.gpr.rsp = edgeSP)
    (fetch : BytesAt profile.feat s s.cpu.rip (mov64rm r8 rsp 8)) :
    ((ZellicX86.step profile s).runStream o k).1 =
      .stopped (.killed Signal.SIGBUS (.exception (.ss 0))) := by
  rw [IsaSimulation.X86.quiet_step quiet]
  suffices h : ReqAll (fun r => r = .stopped (.killed Signal.SIGBUS (.exception (.ss 0))))
      (instruction profile s) from h.runStream o _
  unfold instruction
  simp only [tf,Bool.false_eq_true,↓reduceIte,decode_mov64rm _ _ r8 rsp 8 fetch.toFetchMatches]
  change ReqAll _ (Req.bind _ _)
  apply ReqAll.bind (P := fun r => r = .exception (.ss 0))
  · dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
    trjitt_x86_req
    rw [show (64 / 8 : Nat) = 8 from rfl,
      show ((some rsp.val == some 4 || some rsp.val == some 5) && !false && !false) = true from rfl,
      show s.cpu.gpr.get rsp + 0 * BitVec.ofNat 64 1 +
        BitVec.ofNat 64 (Decode.sext 32 64 (8 : Int32).toUInt32.toNat) =
        s.cpu.gpr.rsp + 8 from by simp; rfl,
      denied _ _ (by exact ac) (by exact sp)]
    exact .pure rfl
  rintro _ rfl
  change ReqAll _ (signalException profile s (.ss 0))
  simp only [signalException,exceptionSignal,bus]
  exact .pure rfl

/-- A canonical return word alone is insufficient. The very next
word is noncanonical, although separation and the full entry relation
hold. This obstructs execution from the normal loader state. -/
theorem tooth_stack_argument :
    ∃ code w, X64.emitModuleX64 eightM = some (code,w) ∧
      w.funcs[eightM.entryFunc.toNat]!.entryOff = 2 ∧ validate eightM code w = true ∧
      accessible edgeSP (transfers eightM w) = false ∧ RegGraph.ReturnSlot edgeSP ∧
      evalModule 3 eightM eightArgs #[] = some (.returned 42 #[] []) ∧
      let L : Loader.Layout := ⟨xBase,code,code,2,eightArgs,#[],0,0,edgeSP⟩
      L.Placed ∧ XEntry xBase code code 2 eightArgs #[] L.state ∧
        ¬ XExecutionFrom xBase code code 2 eightArgs #[] (.returned 42 #[] []) L.state := by
  have shape : (X64.emitModuleX64 eightM).any (fun (code,w) =>
      code.size == 27 && !accessible edgeSP (transfers eightM w) &&
      Loader.bytes code (BitVec.ofNat 64 (xBase+2)) (mov64rm r8 rsp 8)) = true := by
    decide +kernel
  have checked := eight_certified.2
  cases em : X64.emitModuleX64 eightM with
  | none => rw [em] at shape; contradiction
  | some pair =>
    obtain ⟨code,w⟩ := pair
    simp only [em,Option.any_some,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at shape checked
    obtain ⟨⟨size,refused⟩,bs⟩ := shape
    let L : Loader.Layout := ⟨xBase,code,code,2,eightArgs,#[],0,0,edgeSP⟩
    have place : L.Placed := by
      refine ⟨by change edgeSP.toNat % 16 = 8; decide,Nat.zero_le _,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
      all_goals simp [L,Placement.Span.clear,Placement.Span.apart,edgeSP,eightArgs,xBase,
        Object.Elf64Exe.base,Object.Elf64Exe.codeOff,size]
    have iso : LogicalRelation.Isolated #[] := by simp [LogicalRelation.Isolated]
    have can : RegGraph.ReturnSlot edgeSP := (RegGraph.returnSlot_iff (by decide)).mpr (by decide)
    have live := Loader.Live.start (L := L) place .raw iso can
    have fetch := live.world.fetch live.rip bs
    have ev : evalModule 3 eightM eightArgs #[] = some (.returned 42 #[] []) := by witness_refl
    exact ⟨code,w,rfl,checked.1.1.1,checked.1.2,refused,can,ev,place,
      (L.loaded place .raw iso (by change xBase + 2 < 2^64; decide)).2,
      stopped_no_return (stack_fault (o := quietOracle) (fun _ => rfl) 0 rfl rfl rfl rfl fetch)⟩

end Sinter.Assurance.Native.Incoming
