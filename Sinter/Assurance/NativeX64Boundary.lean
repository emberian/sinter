/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Call
import Sinter.Assurance.NativePlacement
import Sinter.Cert.QuietOracle

/-! A placement can force the first push into the noncanonical region.
This is a boundary for ordinary execution through the emitted instructions.
The stage statement allows arbitrary initial process state, including a
different signal disposition, so the scope of the negative result matters. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000
namespace Sinter.Assurance
open ZellicX86

/-- A larger separated stack can service a smaller reservation. This
does not change the initial machine or the monitor budget. -/
theorem Placement.x64.shrink {origin img code args vs r r' table sp}
    (p : Placement.x64 origin img code args vs r table sp) (small : r' ≤ r) :
    Placement.x64 origin img code args vs r' table sp := by
  obtain ⟨al,fit,s⟩ := p
  let n := 8 * (1 + (args.length - 5))
  have sub {a : Placement.Span} (h : a.apart ⟨sp.toNat-r,r+n⟩) :
      a.apart ⟨sp.toNat-r',r'+n⟩ := by
    have pos : 0 < n := by unfold n; omega
    simp only [Placement.Span.apart] at *
    omega
  refine ⟨al,by omega,s.image,s.code,s.descriptors,⟨?_,?_⟩,s.imageTable,
    sub s.imageStack,s.codeTable,sub s.codeStack,sub s.tableStack⟩
  · have limit := s.window.1
    change sp.toNat-r+(r+n) ≤ 2^64 at limit
    change sp.toNat-r'+(r'+n) ≤ 2^64
    omega
  intro i v atView
  have old := s.window.2 i v atView
  simp only [Placement.Span.apart] at old ⊢
  omega

theorem Native.Loader.canonical_low {sp : Addr} (low : sp.toNat + 8 ≤ 2^47)
    {a : Addr} (hi : a.toNat < sp.toNat + 8) : a.canonical profile.feat.la57 = true := by
  have z : a >>> 47 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by omega)
  change ((a >>> 47 == 0) || _) = true
  rw [z]
  rfl

/-- An actual process stop at the first transition precludes every
monitored return. Zero steps cannot consume the caller's return word. -/
theorem Native.stopped_no_return {s : State} {origin img code entry args vs value mem sn reason}
    (fault : ((ZellicX86.step profile s).runStream Cert.quietOracle 0).1 = .stopped reason) :
    ¬ XExecutionFrom origin img code entry args vs (.returned value mem sn) s := by
  rintro ⟨_,run⟩
  obtain ⟨n,states,_,_,start,steps,last,_⟩ := run Cert.quietOracle (fun _ => rfl) 0 (2^64)
  have blocked : ∀ k t j, ZellicX86.run profile Cert.quietOracle (k+1) s 0 ≠
      (.running t,[],j) := by
    intro k t j step
    cases e : (ZellicX86.step profile s).runStream Cert.quietOracle 0 with
    | mk r cursor =>
      rw [e] at fault
      change r = _ at fault
      subst r
      rw [ZellicX86.run,e] at step
      cases step
  cases n with
  | zero =>
    rcases last with exit | ⟨t,j,step,_⟩
    · rw [start] at exit
      have wrong := exit.2.2.1
      have he := congrArg (fun a => a - s.cpu.gpr.rsp) wrong
      rw [BitVec.sub_self,BitVec.add_comm,BitVec.add_sub_cancel] at he
      contradiction
    · exact blocked 0 t j step
  | succ k =>
    obtain ⟨j,step,_⟩ := steps (k+1) (Nat.le_refl _)
    exact blocked k _ j step

namespace Native.CheckedCall
open Sinter.Ir Sinter.Cert ZellicX86 Loader Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def highSP : Addr := 0x8000000000401028
def highArena := Placement.overlay (2^63+xBase+48)
def views : Arenas := #[highArena]

theorem isolated : LogicalRelation.Isolated views := Placement.isolated (by decide)

private theorem clear_one {span : Placement.Span} (room : span.start + span.bytes ≤ 2^64)
    (sep : span.apart ⟨2^63+xBase+48,32⟩) : span.clear views := by
  refine ⟨room,fun i v h => ?_⟩
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  obtain rfl : i = 0 := by simpa [views] using lt
  exact sep

theorem placed_high :
    Placement.x64 xBase text text [1] views (2^63) 0 highSP := by
  refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  all_goals first | apply clear_one | skip
  all_goals first | unfold Placement.Span.apart; decide +kernel | decide +kernel

/-- Even choosing the descriptor and stack addresses again cannot avoid
this RSP. The code bounds the stack below and the arena bounds it above. -/
theorem forced_sp {table sp : Addr}
    (h : Placement.x64 xBase text text [1] views (2^63) table sp) : sp = highSP := by
  obtain ⟨alignment,room,sep⟩ := h
  have bounded := sep.window.1
  have lower := sep.codeStack
  have upper := sep.window.2 0 highArena rfl
  change (sp.toNat-2^63) + (2^63+8) ≤ 2^64 at bounded
  change (Placement.Span.mk 0x401000 37).apart ⟨sp.toNat-2^63,2^63+8⟩ at lower
  change (Placement.Span.mk (sp.toNat-2^63) (2^63+8)).apart ⟨2^63+0x401000+48,32⟩ at upper
  simp only [Placement.Span.apart] at lower upper
  apply BitVec.toNat_inj.mp
  change sp.toNat = 0x8000000000401028
  omega

theorem no_stack_access {s : State}
    (h : Placement.x64 xBase text text [1] views (2^63) s.cpu.gpr.rdi s.cpu.gpr.rsp) :
    ¬ X.Accessible s (s.cpu.gpr.rsp-8) .write ∧ ¬ X.Accessible s s.cpu.gpr.rsp .read := by
  rw [forced_sp h]
  constructor
  all_goals
    intro perm
    have bad := (perm 0 (by decide)).1
    contradiction

def high (table : Addr) : Layout := ⟨xBase,text,text,0,[1],views,2^63,table,highSP⟩

private theorem denied (s : State) (a : Addr) (ac : s.cpu.rflags.ac = false)
    (sp : a = highSP) :
    checkAccess profile.feat s ⟨a-8,true⟩ .write 8 =
      Pure.pure (some (.ok (.ss 0))) := by
  rw [sp,checkAccess,checkBytes,ite_eq_right (by simp [ac])]
  rfl

/-- Every executable copy of the first instruction has the same fault
with the ordinary flags and default bus error disposition. No assumption
on private pages, initial scratch registers, or stack permissions. -/
theorem stack_fault {s : State} {o : Oracle} (quiet : IsaSimulation.X86.Quiet profile o)
    (k : Nat) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (bus : (s.proc.sighand Signal.SIGBUS).disp = .default) (sp : s.cpu.gpr.rsp = highSP)
    (fetch : BytesAt profile.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r15)) :
    ((ZellicX86.step profile s).runStream o k).1 =
      .stopped (.killed Signal.SIGBUS (.exception (.ss 0))) := by
  rw [IsaSimulation.X86.quiet_step quiet]
  suffices h : ReqAll (fun r => r = .stopped (.killed Signal.SIGBUS (.exception (.ss 0))))
      (instruction profile s) from h.runStream o _
  unfold instruction
  simp only [tf,Bool.false_eq_true,↓reduceIte,decode_push64 _ _ r15 fetch.toFetchMatches]
  change ReqAll _ (Req.bind _ _)
  apply ReqAll.bind (P := fun r => r = .exception (.ss 0))
  · dsimp only [exec,Sem.push,ZellicX86.push64,Prog.write]
    trjitt_x86_req
    rw [show (64 / 8 : Nat) = 8 from rfl,denied _ _ (by exact ac) (by exact sp)]
    exact .pure rfl
  rintro _ rfl
  change ReqAll _ (signalException profile s (.ss 0))
  simp only [signalException,exceptionSignal,bus]
  exact .pure rfl

theorem no_execution {s : State} (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (bus : (s.proc.sighand Signal.SIGBUS).disp = .default) (sp : s.cpu.gpr.rsp = highSP)
    (fetch : BytesAt profile.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r15)) :
    ¬ XExecutionFrom xBase text text 0 [1] views (.returned 1 views []) s := by
  exact stopped_no_return (stack_fault (o := quietOracle) (fun _ => rfl) 0 tf ac bus sp fetch)

private theorem fetch_high (table : Addr) (h : (high table).Placed) :
    BytesAt profile.feat (high table).state (high table).state.cpu.rip
      (Trjitt.Emit.X64Encoder.push64 r15) := by
  intro i hi
  rw [show (high table).state.cpu.rip = (0x401000 : Addr) from rfl]
  change i < 2 at hi
  have idx : i = 0 ∨ i = 1 := by omega
  rcases idx with rfl | rfl
  · refine ⟨by decide +kernel,?_,(high table).text h .raw 0 0x41 rfl⟩
    have fetch := (high table).fetch (a := 0x401000) (by decide)
      (by change (0x401000 : Nat) < xBase + 37; decide)
    exact congrArg Option.isNone fetch
  · refine ⟨by decide +kernel,?_,(high table).text h .raw 1 0x57 rfl⟩
    have fetch := (high table).fetch (a := 0x401001) (by decide)
      (by change (0x401001 : Nat) < xBase + 37; decide)
    exact congrArg Option.isNone fetch

/-- All source and placement premises hold. Every placement denies
ordinary PUSH and RET access. Every state produced by this loader from
one of those placements fails the actual monitored execution contract. -/
theorem tooth_noncanonical :
    checkModuleWf program = true ∧
    (∃ w, Backend.X64.emitModuleX64 program = some (text,w) ∧
      XMapping text w.funcs[program.entryFunc.toNat]!.entryOff xBase text) ∧
    LogicalRelation.Isolated views ∧
    (∃ table sp, Placement.x64 xBase text text [1] views (2^63) table sp) ∧
    evalModule 4 program [1] views = some (.returned 1 views []) ∧
    ∀ table sp, Placement.x64 xBase text text [1] views (2^63) table sp →
      let L : Layout := ⟨xBase,text,text,0,[1],views,2^63,table,sp⟩
      XEntry xBase text text 0 [1] views L.state ∧
      ¬ XExecutionFrom xBase text text 0 [1] views (.returned 1 views []) L.state := by
  obtain ⟨wf,w,em,_⟩ := emitted
  refine ⟨wf,⟨w,em,.raw⟩,isolated,⟨_,_,placed_high⟩,source 1 views,?_⟩
  intro table sp place
  have same := forced_sp place
  subst sp
  exact ⟨((high table).loaded place .raw isolated (by change xBase+0 < 2^64; decide)).2,
    no_execution rfl rfl rfl rfl (fetch_high table place)⟩

/-- With the same live view a low stack suffices for every input and
every requested reservation through 2^46 bytes, including zero. -/
theorem raw_simulation {x : UInt64} {fuel out reserve} (size : reserve ≤ 2^46)
    (ev : evalModule fuel program [x] views = some out) :
    ∃ s : State, Placement.x64 xBase text text [x] views reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom xBase text text 0 [x] views out s := by
  have place : Placement.x64 xBase text text [x] views (2^46) 0 0x7ffffffffff8 := by
    change Placement.x64 xBase text text [1] views (2^46) 0 0x7ffffffffff8
    refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | apply clear_one | skip
    all_goals first | unfold Placement.Span.apart; decide +kernel | decide +kernel
  obtain ⟨_,w,em,offset⟩ := emitted
  obtain ⟨s,p,run⟩ := simulation em .raw isolated place (by decide)
    (fun _ _ hi => canonical_low (by decide) hi) ev
  rw [offset] at run
  exact ⟨s,p.shrink size,run⟩

end Native.CheckedCall
end Sinter.Assurance
