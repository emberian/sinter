/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarGenerateExamples
import Sinter.Assurance.GraphIdentity
import Sinter.Assurance.NativeX64StackGraph
import Sinter.Assurance.Arm64Infer

/-! Scalar ANF through both installed public entries. Validate each
incoming register shuffle and body graph once for an arbitrary sequence
of calls. Stack-passed arguments require a different placement proof. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Lowering.ScalarFlow
open Ir Perceus Cert Object LogicalRelation Backend
open Sinter.Assurance.Native

def registerInputs (ts : List Incoming.Transfer) := ts.all fun t =>
  match t.src with
  | .copy _ => true
  | .stack _ => false

private theorem accessible {sp : ZellicX86.Addr} {ts : List Incoming.Transfer}
    (can : sp.canonical profile.feat.la57 = true) (regs : registerInputs ts = true) :
    Incoming.accessible sp ts = true := by
  refine Bool.and_eq_true_iff.mpr ⟨can,List.all_eq_true.mpr ?_⟩
  intro t member
  have h := List.all_eq_true.mp regs t member
  cases a : t.src <;> rw [a] at h <;> first | contradiction | rfl

def table (p : AnfModule) := optimized (perceusCompileModule p)

structure Package (p : AnfModule) where
  files : Images
  built : Built (table p) files Project.Identity.format
  size : Project.Identity.fits files
  regs : registerInputs (Incoming.transfers (table p) files.xWitness) = true
  x : Incoming.validate (table p) files.xCode files.xWitness = true
  a : ArmLoader.validate (table p) files.aCode files.aWitness = true

def package (p : AnfModule) : Option (Package p) := do
  let m := table p
  let ⟨b,built⟩ ← buildNumericImages m
  if h : registerInputs (Incoming.transfers m b.xWitness) = true ∧
      Incoming.validate m b.xCode b.xWitness = true ∧
      ArmLoader.validate m b.aCode b.aWitness = true ∧
      b.elf.size ≤ 2^30 ∧ b.xCode.size ≤ 2^30 ∧ b.mach.size ≤ 2^30 ∧ b.aCode.size ≤ 2^30 then
    return ⟨b,built,h.2.2.2,h.1,h.2.1,h.2.2.1⟩
  else none

def invocation (xs : AbiWords) (v : UInt64) : Call :=
  ⟨⟨xs.map fun x => .core (.scalar x),.core (.scalar v)⟩,
    xs.map PureVal.scalar,xs.map tagScalar,Boxed.world,4096,4096⟩

private theorem ready {b : Images} (size : Project.Identity.fits b)
    {xs : AbiWords} (short : xs.length ≤ 5) (v : UInt64) :
    (invocation xs v).ready b := by
  have h := Project.Identity.ready size 0
  unfold Call.ready Placement.x64 Placement.arm64 at h ⊢
  simp only [invocation,List.length_map,Nat.sub_eq_zero_of_le short,
    Nat.sub_eq_zero_of_le (Nat.le_trans short (by decide : 5 ≤ 7))]
  exact h

variable {p : AnfModule} {xs : AbiWords} {v : UInt64}

theorem Package.installation (pkg : Package p) :
    Installation (table p) pkg.files Project.Identity.format := by
  have h := X64.emitModuleX64_sound pkg.built.x
  simp only [checkNativeModuleX64,Bool.and_eq_true] at h
  exact pkg.built.install h.1.1.1

/-- The target result and views in both execution theorems are those
of the same safe SSA trace, including all observable snapshots. -/
theorem Package.execute (pkg : Package p) (verified : Verified p xs v)
    (short : xs.length ≤ 5) :
    ∃ r, Delivered p (perceusCompileModule p) pkg.files (invocation xs v) r ∧
      r.result = .answer (tagScalar v) ∧ r.final = Boxed.world.views := by
  obtain ⟨_,_,_,pure,_,own,runs⟩ := verified
  obtain ⟨ok,limit⟩ := Boxed.world_ok
  obtain ⟨_,r,args,init,answer,views,before,after,safe,dec⟩ := runs Boxed.world ok limit
  unfold Run.exec at before after
  rw [args,init] at before after
  obtain ⟨⟨_,_,px,can⟩,pa⟩ := ready pkg.size short v
  obtain ⟨sx,_,ex⟩ := Incoming.validate_sound pkg.x pkg.built.mapping ok.spatial px
    (accessible can pkg.regs) after
  obtain ⟨sa,_,ea⟩ := ArmLoader.validate_sound pkg.built.a pkg.a
    (.file pkg.built.aEntry pkg.built.mach) ok.spatial pa after
  refine ⟨r,⟨args,init,⟨_,_,_,.core (.scalar v),pure,own,own.exactCounts.ownership,dec⟩,
    safe,before,after,?_,?_⟩,answer,views⟩
  · rw [pkg.built.xEntry]; exact ⟨sx,ex⟩
  · rw [pkg.built.aEntry]; exact ⟨sa,ea⟩

namespace Generate.Mask

def install := package program

abbrev Input := {x : UInt64 // x.toNat < 2^63}

def call (a : Input × Input) := invocation [a.1.val,a.2.val] (a.1.val &&& a.2.val)

theorem installed (pkg : Package program) (pairs : List (Input × Input)) :
    Installation (table program) pkg.files Project.Identity.format ∧
      ∃ runs, Replay (fun a r =>
        Delivered program (perceusCompileModule program) pkg.files (call a) r ∧
        r.result = .answer (tagScalar (a.1.val &&& a.2.val)) ∧ r.final = Boxed.world.views)
        pairs runs := by
  refine ⟨pkg.installation,replay_map ?_⟩
  intro a _
  exact pkg.execute (verified _ _ a.1.property a.2.property) (by change 2 ≤ 5; decide)

end Generate.Mask
end Sinter.Assurance.Lowering.ScalarFlow
