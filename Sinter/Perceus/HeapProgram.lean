/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Dictionary
import Sinter.Opt.PruneRuntime
import Sinter.Runtime.Allocator

/-!
The native heap ABI is a closed-world choice of the compiler driving the
backend. There is no bit on an SSA module, view, allocation plan, or binary
witness that opts in. Only the fixed runtime and complete Perceus lowering
pipelines can supply the proof for a particular module. Appending foreign
code, changing one instruction or substituting a runtime loses the proof.

Use this ABI only with trusted, typed source and a private runtime slab.
As with the allocator itself, the host supplies valid object arguments,
well-formed control words and enough worklist space. Compiler provenance
does not establish this dynamic invariant. In particular, the kernel input
here is a trusted compiler input, never a foreign module loader.
-/

set_option autoImplicit false

namespace Sinter.Perceus
open Sinter.Ir Sinter.Frontend

/-- Compose the actual linked user pipeline. The optimizer can change the
    step count. Restoring procedure IDs gives the original complete result. -/
theorem checkedRuntimeSlice_eval {src : SinterModule} {roots : List Nat} {count : Nat}
    {p : Opt.RuntimeSlice} (linked : Opt.pruneUnreachableRuntime count roots src = some p)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k src args mem = some o) ↔
    (∃ out, p.restore out = o ∧
      ∃ k, evalModule k (checkedMiddleEndFrom p.rtCount p.ir) args mem = some out) := by
  simp only [Opt.pruneReachableFuncs_eval_sound linked, checkedMiddleEndFrom_eval,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨k,out,run,eq⟩
    exact ⟨out,eq,k,run⟩
  · rintro ⟨out,eq,k,run⟩
    exact ⟨k,out,run,eq⟩

/-- IO programs use the process allocator and a port stub. Keep the same
    closed-source requirement as library compilation. -/
inductive ProcessInput : ExecutableArtifact → Prop where
  | indexed {plan : Dictionary.UnitPlan} {discover : Bool} {env : KEnv}
      {specs : List (String × KName)} {fuel : Nat} {allowPartial : Bool}
      {ops : OperationalBodies} {a : ExecutableArtifact}
      (compiled : Dictionary.lowerIndexed env specs Runtime.processRuntime fuel allowPartial ops discover plan true =
        .ok a) : ProcessInput a

inductive HeapOrigin : SinterModule → Prop where
  | runtime : HeapOrigin Runtime.allocatorModule
  | anf (m : AnfModule) :
      HeapOrigin (lowerAnfToSinterModule (perceusCompileModule m) Runtime.runtimeFuncs)
  | executable {env : KEnv} {specs : List (String × KName)} {fuel : Nat}
      {allowPartial : Bool} {ops : OperationalBodies} {a : ExecutableArtifact}
      {roots : List Nat} {p : Opt.RuntimeSlice}
      (compiled : lowerExecutableEntries env specs Runtime.runtimeFuncs fuel allowPartial ops = .ok a)
      (linked : Opt.pruneUnreachableRuntime Runtime.runtimeFuncs.size roots a.ssa = some p) :
      HeapOrigin (checkedMiddleEndFrom p.rtCount p.ir)
  | indexed {plan : Dictionary.UnitPlan} {discover : Bool} {env : KEnv} {specs : List (String × KName)} {fuel : Nat}
      {allowPartial : Bool} {ops : OperationalBodies} {a : ExecutableArtifact}
      {roots : List Nat} {p : Opt.RuntimeSlice}
      (compiled : Dictionary.lowerIndexed env specs Runtime.runtimeFuncs fuel allowPartial ops discover plan = .ok a)
      (linked : Opt.pruneUnreachableRuntime Runtime.runtimeFuncs.size roots a.ssa = some p) :
      HeapOrigin (checkedMiddleEndFrom p.rtCount p.ir)
  | process {a : ExecutableArtifact} {roots : List Nat} {p : Opt.RuntimeSlice}
      (compiled : ProcessInput a)
      (linked : Opt.pruneUnreachableRuntime Runtime.processRuntime.size roots a.ssa = some p) :
      HeapOrigin (checkedMiddleEndFrom p.rtCount p.ir)
  | kernel {bin : ByteArray} {specs : List (String × KName)} {fuel : Nat}
      {ir : SinterModule} {exports : List (String × Nat)}
      (compiled : compileKernelBinEntriesToMachSsa bin specs Runtime.runtimeFuncs fuel =
        .ok (ir, exports)) : HeapOrigin ir

structure HeapProgram where
  ir : SinterModule
  origin : HeapOrigin ir

def compileHeapProgram (bin : ByteArray) (entries : List (String × KName)) (fuel : Nat) :
    Except String (HeapProgram × List (String × Nat)) :=
  match h : compileKernelBinEntriesToMachSsa bin entries Runtime.runtimeFuncs fuel with
  | .ok (ir, exports) => .ok (⟨ir, .kernel h⟩, exports)
  | .error e => .error e

/-- The common displacement subset fits an unsigned scaled ARM64 immediate
    and a positive x86 disp32. Other accesses retain the full slice template. -/
def heapWord (vid : UInt16) (disp : UInt32) : Bool :=
  vid == Runtime.heapViewId && disp % 8 == 0 && disp < 32768

theorem heapWord_view {vid disp} (h : heapWord vid disp = true) :
    vid = 0 ∧ disp % 8 = 0 ∧ disp < 32768 := by
  simp only [heapWord, Runtime.heapViewId, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Raw Float bits use w64 in the heap. Neither byte nor word loads
    require an aligned displacement on the supported targets. -/
def directAccess (w : MemWidth) (vid : UInt16) (disp : UInt32) : Bool :=
  (w == .w64 || w == .w8) && vid == Runtime.heapViewId && disp < 32768

theorem directAccess_view {w vid disp} (h : directAccess w vid disp = true) :
    (w = .w64 ∨ w = .w8) ∧ vid = 0 ∧ disp < 32768 := by
  simp only [directAccess, Runtime.heapViewId, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

end Sinter.Perceus
