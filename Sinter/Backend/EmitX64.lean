/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ParallelProcess
import Sinter.Cert.ReplayPlans

/-! Process replay for a mix of checked templates and freshly allocated code.
The allocation evidence is indexed by the actual input, independent of text
placement. Only the checker at the final addresses can authorize publication. -/
set_option autoImplicit false
namespace Sinter.Backend.EmitX64
open Sinter.Ir Sinter.Cert Sinter.Core.ParallelScc

/-- Only the allocator can issue this witness without running the storage
checker. Serialized register assignments do not carry a Lean proof. -/
structure Allocation where
  fn : SinterFunc
  plan : AllocPlan
  valid : ∀ {mods}, checkFuncWf mods fn = true → checkAllocNonAliasing fn plan 9 12 = true

def allocate (fn : SinterFunc) (d : ReplayData) (hd : d = replayData fn) : Allocation :=
  ⟨fn, d.allocate fn 9 12 [0,1,2,3], by
    intro mods wf
    rw [hd]
    exact RegAlloc.linearScanAlloc_nonAliasing fn wf 9 12 [0,1,2,3]⟩

abbrev Allocations := Array (Option Allocation)

private def storage (m : SinterModule) (wf : checkModuleWf m = true)
    (known : Allocations) (i : Nat) (fn : SinterFunc)
    (plan : AllocPlan) (d : ReplayData) (hd : d = replayData fn) :
    {b // b = checkAllocNonAliasing fn plan 9 12} :=
  let fallback := fun _ : Unit => (⟨checkStorage fn plan 9 12 d, by rw [hd]; rfl⟩ :
    {b // b = checkAllocNonAliasing fn plan 9 12})
  match known[i]?.join with
  | none => fallback ()
  | some a =>
    let same := withPtrEq plan a.plan (fun _ => decide (plan = a.plan))
      (by intro e; exact decide_eq_true e)
    if h : same && Opt.Dce.exactFuncEq fn a.fn && i < m.funcs.size &&
        Opt.Dce.exactFuncEq m.funcs[i]! a.fn then
      ⟨true,by
        simp only [same, withPtrEq, Bool.and_eq_true, decide_eq_true_eq] at h
        have hi := h.1.2
        have mem : a.fn ∈ m.funcs.toList := by
          rw [← Opt.Dce.exactFuncEq_eq h.2, getElem!_pos m.funcs i hi]
          simp
        have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp wf).2 a.fn mem
        rw [Opt.Dce.exactFuncEq_eq h.1.1.2,h.1.1.1]
        exact (a.valid valid).symm⟩
    else fallback ()

private abbrev Publish := NativeLayout → Option NativeLayout

/-- Replay one linked body at its claimed address. Placement below checks
the cursor or a prior complete body in case of identical code folding. -/
private def row (os : Array Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (known : Allocations) (cache : Option (ModuleReplay m)) (w : X64.X64ModWitness) (port : Nat) (text : List UInt8)
    (i : Nat) : Option Publish := do
  let ⟨fn,data⟩ ← ParallelProcess.rowAt m cache i
  let fw ← w.funcs[i]?
  guard (Core.preservesPin false fw.alloc)
  if i == port then
    return fun l => do
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor &&
        fw.blkOffs.isEmpty && fw.shortFlags.isEmpty)
      let bytes := X64.processBridge.view ++ text
      return { l with cursor := l.cursor + bytes.length, text := l.text ++ ⟨bytes.toArray⟩ }
  let d := data.val
  guard (storage m wf known i fn fw.alloc d data.property).val
  let part ← stepX64Cached os (fun _ _ => d) true m w {cursor := fw.entryOff} i
  return fun l => Replay.place true l ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩

private def publish (l : NativeLayout) (job : Option Publish) := job.bind (· l)

private theorem publish_row (os : Array Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (known : Allocations) (cache : Option (ModuleReplay m)) (w : X64.X64ModWitness) (port : Nat) (text : List UInt8)
    (l : NativeLayout) (i : Nat) :
    publish l (row os m wf known cache w port text i) = (do
      let fn ← m.funcs[i]?
      let fw ← w.funcs[i]?
      guard (Core.preservesPin false fw.alloc)
      if i == port then
        guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor &&
          fw.blkOffs.isEmpty && fw.shortFlags.isEmpty)
        let bytes := X64.processBridge.view ++ text
        return { l with cursor := l.cursor + bytes.length, text := l.text ++ ⟨bytes.toArray⟩ }
      guard (checkAllocNonAliasing fn fw.alloc 9 12)
      stepX64Cached os (fun _ => replayData) true m w l i) := by
  unfold publish row
  simp only [(storage ..).property,ParallelProcess.rowAt_eq]
  cases hf : m.funcs[i]? with
  | none => rfl
  | some fn =>
    simp only [Option.map_some]
    cases hw : w.funcs[i]? with
    | none => rfl
    | some fw =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases (guard (Core.preservesPin false fw.alloc) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        split
        · rfl
        · cases (guard (checkAllocNonAliasing fn fw.alloc 9 12) : Option Unit) with
          | none => rfl
          | some v =>
            simp only [Option.bind_some,stepX64Cached,withReplay,hf,hw,Option.bind_eq_bind]
            cases (guard (fw.shortFlags.size == fn.blocks.size) : Option Unit) with
            | none => rfl
            | some x =>
              simp only [Option.bind_some,Option.bind_assoc,Option.pure_def]
              exact Replay.place_eq true fn _ l _

def check (jobs : Nat) (p : Perceus.HeapProgram) (wf : checkModuleWf p.ir = true)
    (known : Allocations) (port : Nat) (text : List UInt8) (code : ByteArray)
    (w : X64.X64ModWitness) (cache : Option (ModuleReplay p.ir) := none) : Bool :=
  let m := p.ir
  let os := offsetsX64 true m w
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  code.size < 2147483648 && w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((stripedMap jobs (row os m wf known cache w port text) (List.range m.funcs.size)).foldlM
    publish {}) code w.observeTable

/-- Arbitrary ordering or omission of the supplied evidence cannot change
acceptance. This includes a mix of relocated stencils and new procedures. -/
theorem check_eq (jobs : Nat) (p : Perceus.HeapProgram) (wf : checkModuleWf p.ir = true)
    (known : Allocations) (port : Nat) (text : List UInt8) (code : ByteArray)
    (w : X64.X64ModWitness) (cache : Option (ModuleReplay p.ir) := none) :
    check jobs p wf known port text code w cache = checkHeapProcessX64 p wf port text code w := by
  simp only [check,stripedMap_eq,List.foldlM_map,publish_row]
  rfl

end Sinter.Backend.EmitX64
