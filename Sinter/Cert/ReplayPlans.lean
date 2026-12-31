/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.RuntimeReplay
import Sinter.Cert.RegAlloc

/-! Fresh plans already have an allocation theorem. Share the thunk used by
the emitter and discharge storage replay only for that exact plan. No such
evidence is assumed of plans loaded from a declaration cache. -/
set_option autoImplicit false
namespace Sinter.Cert.Replay
open Sinter.Ir Sinter.Backend

structure Plan (ng nv : Nat) where
  fn : SinterFunc
  alloc : AllocPlan
  valid : checkAllocNonAliasing fn alloc ng nv = true

abbrev Plans (ng nv : Nat) := Array (Thunk (Option (Plan ng nv)))

def plans (m : SinterModule) (c : ModuleReplay m) (wf : checkModuleWf m = true)
    (start ng nv : Nat) (saved : List UInt8) : Plans ng nv :=
  (List.range m.funcs.size).toArray.map fun i => Thunk.mk fun _ => do
    guard (start ≤ i)
    let some ⟨fn,hf⟩ := m.funcs[i]?.attach | none
    let d := c.fetch i fn
    let p := TreeScan.allocateWith fn d.flow d.points ng nv saved
    return ⟨fn,p,by
      have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp wf).2 fn
        (by simpa using Array.mem_of_getElem? hf)
      have eq : p = linearScanAlloc fn ng nv saved := by
        simp only [p,d,c.fetch_eq hf]
        rfl
      rw [eq]
      exact RegAlloc.linearScanAlloc_nonAliasing _ valid ..⟩

def forX64 (m : SinterModule) (c : ModuleReplay m) (wf : checkModuleWf m = true)
    (start : Nat) (heap : Bool) :=
  plans m c wf start (if heap then 9 else 10) 12 [0,1,2,3]

def forArm64 (m : SinterModule) (c : ModuleReplay m) (wf : checkModuleWf m = true)
    (start : Nat) :=
  plans m c wf start 16 16 [12,13,14,15]

variable {ng nv : Nat}

def supplied (ps : Plans ng nv) (i : Nat) : Option AllocPlan :=
  (ps[i]?.bind Thunk.get).map Plan.alloc

private def storage (ps : Plans ng nv) (m : SinterModule) (c : ModuleReplay m)
    (plan : Nat → AllocPlan) (i : Nat) :
    {v : Bool // v = checkStorage m.funcs[i]! (plan i) ng nv (c.fetch i m.funcs[i]!)} :=
  let fallback := fun _ : Unit =>
    checkStorage m.funcs[i]! (plan i) ng nv (c.fetch i m.funcs[i]!)
  match ps[i]?.bind Thunk.get with
  | none => ⟨fallback (),rfl⟩
  | some known =>
    let a := plan i
    let same := withPtrEq a known.alloc (fun _ => decide (a = known.alloc)) (by intro e; exact decide_eq_true e)
    if h : same && Opt.Dce.exactFuncEq m.funcs[i]! known.fn && i < m.funcs.size then
      ⟨true,by
        simp only [same,withPtrEq,Bool.and_eq_true,decide_eq_true_eq] at h
        have f := Opt.Dce.exactFuncEq_eq h.1.2
        have hget : m.funcs[i]? = some known.fn := by
          rw [← f,getElem!_pos m.funcs i h.2,getElem?_pos m.funcs i h.2]
        change true = checkStorage _ a _ _ _
        rw [f,c.fetch_eq hget,h.1.1]
        exact known.valid.symm⟩
    else ⟨fallback (),rfl⟩

private def withPlans (ps : Plans ng nv) (m : SinterModule) (c : ModuleReplay m)
    (plan : Nat → AllocPlan) (render : Row) :
    {row : Row // row = guarded (fun i =>
      checkStorage m.funcs[i]! (plan i) ng nv (c.fetch i m.funcs[i]!)) render} :=
  ⟨guarded (fun i => (storage ps m c plan i).val) render, by
    simp only [(storage ps m c plan _).property]⟩

def plannedX64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool) (w : X64.X64ModWitness)
    (ps : Plans (if heap then 9 else 10) 12) : {row : Row // row = rowsX64 m c heap w} :=
  withPlans ps m c (fun i => w.funcs[i]!.alloc) (renderX64 m c heap (offsetsX64 heap m w) w)

def plannedArm64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool) (w : Arm64.Arm64ModWitness)
    (ps : Plans 16 16) : {row : Row // row = rowsArm64 m c heap w} :=
  withPlans ps m c (fun i => w.funcs[i]!.alloc) (renderArm64 m c heap (offsetsArm64 heap m w) w)

end Sinter.Cert.Replay
