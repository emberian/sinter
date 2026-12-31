/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringDischarge
import Sinter.Cert.UpfrontElfSound
import Sinter.Cert.UpfrontMachOSound

set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Frontend Sinter.Perceus Sinter.Cert Sinter.Object Sinter.Backend
open Elf64Exe DebugSym NativePorts

/-- Factor the two universal contracts through one safe trace per RC
evaluation. Static validation remains mandatory even for unused code. -/
theorem lowering_and_heap_iff :
    AnfToSsaLoweringSound ∧ AllocatorRuntimeHeapSound ↔
    (∀ p, PureWf p → TableFits (perceusCompileModule p) →
      checkModuleWf (linked (perceusCompileModule p)) = true) ∧
    (∀ {p xs v h k args w}, PureWf p → TableFits (perceusCompileModule p) →
      Lowering.ScalarSteps (perceusCompileModule p) xs →
      RcSound.evalRcModule k (perceusCompileModule p) xs = .ok (v,h) → ScalarArgs xs args w →
      ∃ r : Run, r.args = args ∧ r.initial = w ∧
        r.safe (linked (perceusCompileModule p)) ∧ r.decoded v h) := by
  constructor
  · rintro ⟨lower,heap⟩
    refine ⟨lower.wf,?_⟩
    intro p xs v h k args w wf fits range run packed
    obtain ⟨r,a,b,exec⟩ := lower.lower wf fits range run packed
    exact ⟨r,a,b,heap.heap r wf fits range run (by rwa [a,b]) exec⟩
  · rintro ⟨check,simulate⟩
    refine ⟨⟨check,?_⟩,⟨?_⟩⟩
    · intro p xs v h k args w wf fits range run packed
      exact (Run.physical_iff.mp (simulate wf fits range run packed)).1
    · intro p xs v h k r wf fits range run packed exec
      exact (Run.physical_iff.mp (simulate wf fits range run packed)).2 r rfl rfl exec

theorem middle_equivalence (start : Nat) (m : SinterModule) :
    Equivalence m (checkedMiddleEndFrom start m) :=
  fun args mem o => ⟨fun _ run => Core.RegionLower.middle_forward start run,
    checkedMiddleEndFrom_eval start m args mem o⟩

instance middleEnd : MiddleEndRegionSound where
  region := Core.elaborateRegion_ok
  lower := Core.RegionLower.lower_eval
  equivalent := middle_equivalence
  preserve k ok := ⟨checkedMiddleEndFrom_wf k ok,middle_equivalence k _⟩
  wasm h := apex_wasm_binary_all_inputs h

private theorem launch_layout {cfg : Launch} {code img : ByteArray}
    (launch : checkLaunch cfg code img = true) : ElfLayout img code cfg := by
  obtain ⟨hdr,arity,payload,targets,stub⟩ := checkLaunch_sound _ _ _ launch
  obtain ⟨magic,ty,arch,_,_,_,ph,flags,off,file,mem,pc,lt,_⟩ :=
    checkStandaloneElf64Exe_sound _ hdr
  exact ⟨magic,ty,arch,ph,flags,off,file,mem,pc,lt,payload,arity,stub,targets⟩

theorem elf_layout {cfg : Launch} {code img : ByteArray} {xs : Symbols}
    (ok : writeWithSymbols cfg code xs = some img) :
    ElfLayout (img.extract 0 (codeOff+code.size)) code cfg ∧ ElfSymbols img (xs.size+1) := by
  obtain ⟨launch,bounds⟩ := writeWithSymbols_certified ok
  refine ⟨launch_layout launch,?_⟩
  simp only [elfBounds,Bool.false_eq_true,↓reduceIte,Nat.reduceMul,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at bounds
  unfold ElfSymbols
  dsimp only
  refine ⟨by omega,by omega,fun i hi => ?_⟩
  omega

theorem mach_layout {code img : ByteArray} {xs : Symbols} {entry : Nat}
    (ok : writeStandaloneMachO64Exe code xs entry = some img) : MachLayout img := by
  obtain ⟨magic,arch,kind,n,sz,hEnd⟩ := mach_header ok
  obtain ⟨va,file,page,limit⟩ := mach_data_aligned ok
  obtain ⟨main,pc,sigId,sigSz,str⟩ := mach_load_commands ok
  obtain ⟨alignSig,last,extent⟩ := mach_signature_extent ok
  refine ⟨magic,arch,kind,n,sz,hEnd,va,file,page,limit,main,pc,sigId,sigSz,?_,str,
    alignSig,last,extent,mach_signed ok⟩
  have h := (mach_structure ok).2.2.1
  simp only [Darwin.commandsOK,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1.2

instance containers : ContainerLoaderSound where
  elf := elf_layout
  elfDebug := elf_debug_layout
  static h := by
    obtain ⟨⟨stub,pad,ok,_,len,bytes⟩,sz,_⟩ := writeStandaloneElf64Exe_sound _ _ _ h
    exact ⟨launch_layout (writeStandaloneElf64Exe_certified _ _ _ h),sz,stub,pad,ok,len,bytes⟩
  mach := mach_layout
  darwin ok := by
    obtain ⟨_,_,h⟩ := Darwin.executable_image ok
    exact mach_layout h
  symbols h := ⟨(emitMachO64Symtab_bounds h).2.2.1,fun _ hi => mach_entry_extent h hi⟩
  elfHost := Elf64Host.writeHostElf64So_type_machine
  staticHost exports code rodata := fun fits =>
    elfAuditOfCheck exports code (Elf64Host.writeHostElf64So_certified exports code rodata fits)
  machHost name exports code := fun count fits =>
    darwinAuditOfCheck name exports code
      (MachO64Host.writeHostMachO64Dylib_certified name exports code count fits)

/-- The monitor cannot explain away an unsupported instruction or a
bad answer on an unbounded call. Specialize the two contracts to the
entire address space and recover genuine terminating machine runs. -/
private theorem full_stack (top next : BitVec 64) : ¬ StackLimit top next (2^64) := by
  have lt := top.isLt
  unfold StackLimit
  omega

theorem XExecution.complete {origin img code entry args vs o}
    (h : XExecution origin img code entry args vs o) :
    ∃ s, XEntry origin img code entry args vs s ∧
    ∀ oracle, IsaSimulation.X86.Quiet profile oracle → ∀ cursor,
      ∃ n t j, ZellicX86.run profile oracle n s cursor = (.running t,[],j) ∧
        XExit s t o ∧ ∃ events, ∃ g : Memory.ImmExec (Fin events),
          Memory.ImmConsistent g ∧ ∃ states : Nat → ZellicX86.State, states 0 = s ∧ states n = t ∧
            (∀ k ≤ n, ∃ j, ZellicX86.run profile oracle k s cursor = (.running (states k),[],j)) ∧
            Projection g n (fun k => XRead (states k)) := by
  obtain ⟨s,loaded,run⟩ := h
  refine ⟨s,loaded,fun oracle quiet cursor => ?_⟩
  obtain ⟨n,states,events,g,init,steps,last,project,⟨replay⟩⟩ := run oracle quiet cursor (2^64)
  obtain ⟨j,exec,_⟩ := steps n (Nat.le_refl _)
  rcases last with exit | ⟨_,_,_,overflow⟩
  · exact ⟨n,_,j,exec,exit,events,g,Memory.Tso.imm_to_x86 replay.consistent,
      states,init,rfl,fun k hk => let ⟨time,hk,_⟩ := steps k hk; ⟨time,hk⟩,project⟩
  · exact False.elim (full_stack _ _ overflow)

theorem AExecution.complete {origin img code entry args vs o}
    (h : AExecution origin img code entry args vs o) :
    ∃ s, AEntry origin img code entry args vs s ∧
    ∃ n, read_err (_root_.run n s) = .None ∧ AExit s (_root_.run n s) o ∧
      ∃ events, ∃ g : Memory.ImmExec (Fin events), Memory.ImmCore g ∧
        Projection g n (fun k => ARead (_root_.run k s)) := by
  obtain ⟨s,loaded,run⟩ := h
  obtain ⟨n,events,g,steps,last,project,consistent,compiled⟩ := run (2^64)
  rcases last with exit | ⟨_,overflow⟩
  · exact ⟨s,loaded,n,(steps n (Nat.le_refl _)).1,exit,events,g,
      Memory.Arm.immCore_to_arm consistent compiled,project⟩
  · exact False.elim (full_stack _ _ overflow)

end Sinter.Assurance
