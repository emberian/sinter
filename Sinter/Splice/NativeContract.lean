-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Splice.NativeRun

/-! The allocation boundary checks only resource availability. No decoder,
interpreter or comparison of emitted bytes is run by the weaver. A binding
is a logical operand, including scratch, in the two independent allocations. -/
set_option autoImplicit false
namespace Sinter.Splice
open Sinter.Ir Sinter.Backend
open ZellicX86 hiding Op
open Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.LnsymSim

structure Site (g v : Nat) where
  xp : AllocPlan
  ap : AllocPlan
  gpr : Fin g → VReg
  simd : Fin v → VReg
  liveThrough : List VReg := []
  flagsLive : Bool := false

structure Effects (g v : Nat) where
  clobbersGpr : List (Fin g) := []
  clobbersSimd : List (Fin v) := []
  clobbersFlags : Bool := false
  outGpr : List (Fin g) := []
  outSimd : List (Fin v) := []

structure Values (g v : Nat) where
  gpr : Fin g → Limb
  simd : Fin v → F

variable {g v : Nat}

namespace Site

/-- The sentinel fails the bounds check before a register can be emitted. -/
def gp (p : AllocPlan) (r : VReg) : UInt8 :=
  match p.locOf r with
  | .physGpr i => i
  | _ => 255

def vec (p : AllocPlan) (r : VReg) : UInt8 :=
  match p.locOf r with
  | .physSimd i => i
  | _ => 255

variable (b : Site g v)

def xg (i : Fin g) : Reg := Fin.ofNat 16 (X64.physGprOf (gp b.xp (b.gpr i))).toNat
def ag (i : Fin g) : A64.V := .ofNat 5 (Arm64.physGprOf (gp b.ap (b.gpr i))).toNat
def xv (i : Fin v) : X86.V := Fin.ofNat 16 (X64.physSimdOf (vec b.xp (b.simd i))).toNat
def av (i : Fin v) : A64.V := .ofNat 5 (Arm64.physSimdOf (vec b.ap (b.simd i))).toNat

def readsX (s : State) : Values g v :=
  ⟨fun i => s.cpu.gpr.get (b.xg i), X86.view b.xv s⟩
def readsA (s : ArmState) : Values g v :=
  ⟨fun i => read_gpr 64 (b.ag i) s, A64.view b.av s⟩

abbrev distinct {n : Nat} {α : Type} (f : Fin n → α) := ∀ i j, f i = f j → i = j

def free (r : VReg) : Bool :=
  b.liveThrough.all fun l => b.xp.locOf l != b.xp.locOf r && b.ap.locOf l != b.ap.locOf r

/-- Physical distinctness includes backend remapping. Live-through values
may coincide with read-only inputs. All written locations must be free. -/
abbrev Fits (e : Effects g v) : Prop :=
  distinct b.xv ∧ distinct b.av ∧ distinct b.xg ∧ distinct b.ag ∧
  (∀ i, gp b.xp (b.gpr i) < 10 ∧ gp b.ap (b.gpr i) < 16) ∧
  (∀ i, vec b.xp (b.simd i) < 12 ∧ vec b.ap (b.simd i) < 16) ∧
  (e.clobbersGpr.all fun i => b.free (b.gpr i)) = true ∧
  (e.clobbersSimd.all fun i => b.free (b.simd i)) = true ∧
  (e.clobbersFlags && b.flagsLive) = false

end Site

abbrev Pure (g v : Nat) := Values g v → Values g v

def Outputs (e : Effects g v) (actual expected : Values g v) : Prop :=
  (∀ i ∈ e.outGpr, actual.gpr i = expected.gpr i) ∧
  (∀ i ∈ e.outSimd, actual.simd i = expected.simd i)

def XExit (e : Effects g v) (spec : Pure g v) (b : Site g v)
    (bs : List Byte) (s t : State) : Prop :=
  t.cpu.rip = s.cpu.rip.add bs.length ∧ t.proc = s.proc ∧ t.thread = s.thread ∧
      t.cpu.pkru = s.cpu.pkru ∧ Outputs e (b.readsX t) (spec (b.readsX s)) ∧
      (∀ j, (∀ i ∈ e.clobbersGpr, j ≠ b.xg i) → t.cpu.gpr.get j = s.cpu.gpr.get j) ∧
      (∀ j, (∀ i ∈ e.clobbersSimd, j ≠ xmmOf (b.xv i)) → t.cpu.vec.zmm j = s.cpu.vec.zmm j) ∧
      (e.clobbersFlags = false → t.cpu.rflags = s.cpu.rflags)

def AExit (e : Effects g v) (spec : Pure g v) (b : Site g v)
    (bs : List Byte) (s t : ArmState) : Prop :=
  read_err t = .None ∧ read_pc t = read_pc s + BitVec.ofNat 64 bs.length ∧
      t.mem = s.mem ∧ t.program = s.program ∧ Outputs e (b.readsA t) (spec (b.readsA s)) ∧
      (∀ j, (∀ i ∈ e.clobbersGpr, j ≠ b.ag i) → read_gpr 64 j t = read_gpr 64 j s) ∧
      (∀ j, (∀ i ∈ e.clobbersSimd, j ≠ b.av i) → read_sfp 128 j t = read_sfp 128 j s) ∧
      (e.clobbersFlags = false → ∀ j, read_flag j t = read_flag j s)

def XCorrect (e : Effects g v) (spec : Pure g v) (b : Site g v)
    (count : Nat) (bs : List Byte) : Prop :=
  ∀ (prof : Profile) (s : State), s.cpu.rflags.tf = false → s.cpu.rflags.rf = false →
    BytesAt prof.feat s s.cpu.rip bs →
    ∃ t, X86.steps prof count s = .pure (some t) ∧ XExit e spec b bs s t

def ACorrect (e : Effects g v) (spec : Pure g v) (b : Site g v)
    (count : Nat) (bs : List Byte) : Prop :=
  ∀ s : ArmState, read_err s = .None → ProgramLoadedAt s (read_pc s) (A64.words bs) →
    AExit e spec b bs s (_root_.run count s)

structure NativeSpliceSpec (g v : Nat) extends Effects g v where
  spec : Pure g v
  emitX64 : Site g v → List Byte
  emitArm64 : Site g v → List Byte
  stepsX64 : Nat
  stepsArm64 : Nat
  wholeWords : ∀ b, (emitArm64 b).length = 4 * (A64.words (emitArm64 b)).length
  aligned : ∀ b tail, A64.words (emitArm64 b ++ tail) = A64.words (emitArm64 b) ++ A64.words tail
  refineX64 : ∀ b, b.Fits toEffects → XCorrect toEffects spec b stepsX64 (emitX64 b)
  refineArm64 : ∀ b, b.Fits toEffects → ACorrect toEffects spec b stepsArm64 (emitArm64 b)

theorem arm_aligned (ρ : Fin v → A64.V) (p : List (Instr (Fin v))) (tail : List Byte) :
    A64.words (A64.bytes ρ p ++ tail) = A64.words (A64.bytes ρ p) ++ A64.words tail := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    unfold A64.bytes at *
    rw [List.flatMap_cons, List.append_assoc, A64.words_le, A64.words_le, ih]
    rfl

theorem arm_width (ρ : Fin v → A64.V) (p : List (Instr (Fin v))) :
    (A64.bytes ρ p).length = 4 * (A64.words (A64.bytes ρ p)).length := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    unfold A64.bytes at *
    rw [List.flatMap_cons, List.length_append, A64.words_le, List.length_cons, Nat.mul_succ, ih]
    exact Nat.add_comm _ _

/-- Lift an instruction-selection proof once. Every actual write (even a
temporary write restored before exit) must appear in the clobber mask. -/
def vectorSplice (p : List (Instr (Fin v))) (writes outs : List (Fin v))
    (f : (Fin v → F) → Fin v → F)
    (declared : ∀ i ∈ p, i.dst ∈ writes)
    (implements : ∀ a, ∀ i ∈ outs, interpret p a i = f a i) : NativeSpliceSpec g v where
  clobbersSimd := writes
  outSimd := outs
  spec a := { a with simd := f a.simd }
  emitX64 b := X86.bytes b.xv p
  emitArm64 b := A64.bytes b.av p
  stepsX64 := p.length
  stepsArm64 := p.length
  wholeWords b := arm_width b.av p
  aligned b := arm_aligned b.av p
  refineX64 := by
    intro b fit prof s ht hr code
    obtain ⟨t,ex,pc,pr,th,pk,gpr,flags,val,frame⟩ := X86.run_sound b.xv fit.1 p prof s ht hr code
    refine ⟨t,ex,pc,pr,th,pk,⟨by simp,?_⟩,?_,?_,fun _ => flags⟩
    · intro i hi
      exact (congrFun val i).trans (implements _ i hi)
    · intro j _; rw [gpr]
    · exact fun j h => frame j (fun i hi => h i.dst (declared i hi))
  refineArm64 := by
    intro b fit s ok code
    obtain ⟨e,pc,mem,pr,gpr,flags,val,frame⟩ := A64.run_sound b.av fit.2.1 p s ok code
    refine ⟨e,pc,mem,pr,⟨by simp,?_⟩,fun j _ => gpr j,?_,fun _ => flags⟩
    · intro i hi
      exact (congrFun val i).trans (implements _ i hi)
    · exact fun j h => frame j (fun i hi => h i.dst (declared i hi))

structure Image where
  x64 : List Byte
  arm64 : List Byte
  deriving DecidableEq, Repr

def Image.append (a b : Image) : Image := ⟨a.x64 ++ b.x64, a.arm64 ++ b.arm64⟩

def Image.binary (bs : List Byte) : ByteArray := ⟨(bs.map UInt8.ofBitVec).toArray⟩

/-- Static path. The resource proof is erased. -/
def weaveNativeSplice (k : NativeSpliceSpec g v) (b : Site g v) (_ : b.Fits k.toEffects)
    (tail : Image) : Image := (Image.mk (k.emitX64 b) (k.emitArm64 b)).append tail

/-- Explicit refusal at register selection for dynamically supplied plans. -/
def bindSite (e : Effects g v) (b : Site g v) : Option { s : Site g v // s.Fits e } :=
  if h : b.Fits e then some ⟨b,h⟩ else none

def weaveAllocated (k : NativeSpliceSpec g v) (b : Site g v) (tail : Image) : Option Image :=
  (bindSite k.toEffects b).map fun site => weaveNativeSplice k site.val site.property tail

/-- Execute the prefix of the linked image. The continuation remains
executable in the resulting machine state, starting at the new PC. -/
theorem weaveNativeSplice_sound (k : NativeSpliceSpec g v) (b : Site g v)
    (fit : b.Fits k.toEffects) (tail : Image) :
    let image := weaveNativeSplice k b fit tail
    (∀ (prof : Profile) (s : State), s.cpu.rflags.tf = false → s.cpu.rflags.rf = false →
      BytesAt prof.feat s s.cpu.rip image.x64 →
      ∃ t, X86.steps prof k.stepsX64 s = .pure (some t) ∧
        XExit k.toEffects k.spec b (k.emitX64 b) s t ∧ BytesAt prof.feat t t.cpu.rip tail.x64) ∧
    (∀ s : ArmState, read_err s = .None → ProgramLoadedAt s (read_pc s) (A64.words image.arm64) →
      let t := _root_.run k.stepsArm64 s
      AExit k.toEffects k.spec b (k.emitArm64 b) s t ∧
        ProgramLoadedAt t (read_pc t) (A64.words tail.arm64)) := by
  constructor
  · intro prof s ht hr h
    change BytesAt _ _ _ (k.emitX64 b ++ tail.x64) at h
    obtain ⟨t,ex,post⟩ := k.refineX64 b fit prof s ht hr h.append_left
    refine ⟨t,ex,post,?_⟩
    rw [post.1]
    exact h.append_right.of_same_mem_pkru (congrArg (fun p => p.mm.mem) post.2.1) post.2.2.2.1
  · intro s ok h
    change ProgramLoadedAt _ _ (A64.words (k.emitArm64 b ++ tail.arm64)) at h
    rw [k.aligned] at h
    have post := k.refineArm64 b fit s ok h.append_left
    refine ⟨post,?_⟩
    rw [post.2.1, k.wholeWords]
    exact h.append_right.of_program_eq post.2.2.2.1

theorem weaveAllocated_eq (k : NativeSpliceSpec g v) (b : Site g v) (tail : Image) (image : Image) :
    weaveAllocated k b tail = some image ↔
    ∃ fit, weaveNativeSplice k b fit tail = image := by
  unfold weaveAllocated bindSite
  split
  · rename_i h
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun e => ⟨h,e⟩, fun ⟨_,e⟩ => e⟩
  · rename_i h
    exact ⟨(fun e => nomatch e), fun ⟨fit,_⟩ => False.elim (h fit)⟩

#trjitt_verify_axioms arm_aligned
#trjitt_verify_axioms arm_width
#trjitt_verify_axioms weaveNativeSplice_sound
#trjitt_verify_axioms weaveAllocated_eq
end Sinter.Splice
