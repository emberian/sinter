/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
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

inductive HeapOrigin : SinterModule → Prop where
  | runtime : HeapOrigin Runtime.allocatorModule
  | anf (m : AnfModule) :
      HeapOrigin (lowerAnfToSinterModule (perceusCompileModule m) Runtime.runtimeFuncs)
  | executable {env : KEnv} {specs : List (String × KName)} {fuel : Nat}
      {allowPartial : Bool} {ops : OperationalBodies} {a : ExecutableArtifact}
      (compiled : lowerExecutableEntries env specs Runtime.runtimeFuncs fuel allowPartial ops = .ok a) :
      HeapOrigin (checkedMiddleEnd a.ssa)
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

#trjitt_verify_axioms heapWord_view

end Sinter.Perceus
