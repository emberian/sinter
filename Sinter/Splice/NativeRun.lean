-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.ArmPoly
import Sinter.Splice.X86Poly

/-! Composing register operations in arbitrary executable surroundings. -/
set_option autoImplicit false
namespace Sinter.Splice
open ZellicX86 hiding Op
open Trjitt.Tactics.ZellicX86Sim Trjitt.Tactics.LnsymSim

variable {α : Type} [DecidableEq α]

namespace X86

def bytes (ρ : α → V) (p : List (Instr α)) :=
  p.flatMap fun i => encode i.op (ρ i.dst) (ρ i.src)

def steps (prof : Profile) : Nat → State → Req (Option State)
  | 0, s => .pure (some s)
  | n+1, s => do
    match ← instructionPlus prof s with
    | .running t none => steps prof n t
    | _ => pure none

def view (ρ : α → V) (s : State) (i : α) := read s (xmmOf (ρ i))

theorem index (x y : V) : xmmOf x = xmmOf y ↔ x = y := by
  revert x y
  decide +kernel

theorem read_put (s : State) (n : Nat) (d i : Fin 32) (v : F) :
    read (put s n d v) i = if i = d then v else read s i := by
  change (withZmm s.cpu.vec.zmm d ((s.cpu.vec.zmm d).extractLsb' 128 384 ++ v.setWidth 128) i).setWidth 128 = _
  unfold withZmm
  split
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro j h
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append (x := (s.cpu.vec.zmm d).extractLsb' 128 384)
      (y := v.setWidth 128)]
    simp [h]
  · rfl

theorem run_sound (ρ : α → V) (inj : ∀ i j, ρ i = ρ j → i = j)
    (p : List (Instr α)) (prof : Profile) (s : State) (ht : s.cpu.rflags.tf = false)
    (hr : s.cpu.rflags.rf = false) (code : BytesAt prof.feat s s.cpu.rip (bytes ρ p)) :
    ∃ t, steps prof p.length s = .pure (some t) ∧
      t.cpu.rip = s.cpu.rip.add (bytes ρ p).length ∧
      t.proc = s.proc ∧ t.thread = s.thread ∧ t.cpu.pkru = s.cpu.pkru ∧
      t.cpu.gpr = s.cpu.gpr ∧ t.cpu.rflags = s.cpu.rflags ∧
      view ρ t = interpret p (view ρ s) ∧
      ∀ j, (∀ i ∈ p, j ≠ xmmOf (ρ i.dst)) → t.cpu.vec.zmm j = s.cpu.vec.zmm j := by
  induction p generalizing s with
  | nil => exact ⟨s,rfl,(addr_add_zero _).symm,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | cons i p ih =>
    let d := xmmOf (ρ i.dst)
    let enc := encode i.op (ρ i.dst) (ρ i.src)
    let val := i.op.eval (view ρ s i.dst) (view ρ s i.src)
    let u := put s enc.length d val
    change BytesAt _ _ _ (enc ++ bytes ρ p) at code
    have hstep : instructionPlus prof s = .pure (.running u none) :=
      step i.op _ _ prof s ht hr code.append_left.toFetchMatches
    have hu : view ρ u = i.step (view ρ s) := by
      funext j
      have hj : (ρ j = ρ i.dst) ↔ j = i.dst := ⟨inj _ _, congrArg ρ⟩
      simp only [view, u, read_put, d, index, hj, Instr.step, val]
    obtain ⟨t,e,pc,pr,th,pk,g,f,v,fr⟩ := ih u ht hr code.append_right
    refine ⟨t,?_,?_,pr,th,pk,g,f,?_,?_⟩
    · rw [List.length_cons, steps, hstep]
      exact e
    · change _ = s.cpu.rip.add (enc ++ bytes ρ p).length
      rw [List.length_append, ← addr_add_add]
      exact pc
    · rw [v,hu]; rfl
    · intro j hj
      rw [fr j (fun k hk => hj k (List.mem_cons_of_mem _ hk))]
      exact ite_eq_right (hj i (by simp))

end X86

namespace A64

def le (w : Word) : List Byte :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def words : List Byte → List Word
  | a::b::c::d::rest => (d ++ c ++ b ++ a) :: words rest
  | _ => []

theorem words_le (w : Word) (bs : List Byte) : words (le w ++ bs) = w :: words bs := by
  simp only [le, List.cons_append, List.nil_append, words]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
      BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  rw [BitVec.extractLsb'_eq_self]

def bytes (ρ : α → V) (p : List (Instr α)) :=
  p.flatMap fun i => le (encode i.op (ρ i.dst) (ρ i.src))

def view (ρ : α → V) (s : ArmState) (i : α) := read_sfp 128 (ρ i) s

theorem read_put (s : ArmState) (d i : V) (v : F) :
    read_sfp 128 i (put s d v) = if i = d then v else read_sfp 128 i s := by
  simp only [read_sfp, put, write_pc, write_sfp, BitVec.setWidth_eq]
  rw [r_of_w_different (by simp)]
  split
  · subst i; rw [r_of_w_same]
  · rw [r_of_w_different (by simp_all)]

theorem pc_put (s : ArmState) (d : V) (v : F) :
    read_pc (put s d v) = read_pc s + 4#64 := by
  simp only [read_pc, put, write_pc, write_sfp, r_of_w_same, r_of_w_different (by simp : StateField.PC ≠ .SFP d)]
  rfl

theorem run_sound (ρ : α → V) (inj : ∀ i j, ρ i = ρ j → i = j)
    (p : List (Instr α)) (s : ArmState) (ok : read_err s = .None)
    (code : ProgramLoadedAt s (read_pc s) (words (bytes ρ p))) :
    let t := _root_.run p.length s
    read_err t = .None ∧ read_pc t = read_pc s + BitVec.ofNat 64 (bytes ρ p).length ∧
      t.mem = s.mem ∧ t.program = s.program ∧
      (∀ j, read_gpr 64 j t = read_gpr 64 j s) ∧ (∀ j, read_flag j t = read_flag j s) ∧
      view ρ t = interpret p (view ρ s) ∧
      ∀ j, (∀ i ∈ p, j ≠ ρ i.dst) → read_sfp 128 j t = read_sfp 128 j s := by
  induction p generalizing s with
  | nil => exact ⟨ok, by simp [bytes, _root_.run], rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl⟩
  | cons i p ih =>
    let d := ρ i.dst
    let val := i.op.eval (view ρ s i.dst) (view ρ s i.src)
    let u := put s d val
    change ProgramLoadedAt s _ (words (le (encode i.op d (ρ i.src)) ++ bytes ρ p)) at code
    rw [words_le] at code
    have hstep : stepi s = u := step i.op _ _ s ok code.fetch_zero
    have hu : view ρ u = i.step (view ρ s) := by
      funext j
      have hj : (ρ j = ρ i.dst) ↔ j = i.dst := ⟨inj _ _, congrArg ρ⟩
      simp only [view, u, read_put, d, hj, Instr.step, val]
    have pc : read_pc u = read_pc s + 4#64 := pc_put ..
    have pr : u.program = s.program := by simp only [u, put, write_pc, write_sfp, w_program]
    have err : read_err u = .None := by
      unfold read_err at *
      simp [u, put, write_pc, write_sfp, r_of_w_different, ok]
    have tail : ProgramLoadedAt u (read_pc u) (words (bytes ρ p)) := by
      rw [pc]; exact code.tail.of_program_eq pr
    obtain ⟨e,pc',mem,pr',g,f,v,fr⟩ := ih u err tail
    simp only [List.length_cons, run_opener_general, hstep]
    refine ⟨e,?_,?_,pr'.trans pr,?_,?_,?_,?_⟩
    · rw [pc', pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [bytes, List.flatMap_cons, List.length_append]; rfl
    · rw [mem]; simp only [u, put, write_pc, write_sfp, ArmState.mem_w_eq_mem]
    · intro j; rw [g]; simp [read_gpr, u, put, write_pc, write_sfp, r_of_w_different]
    · intro j; rw [f]; simp [read_flag, u, put, write_pc, write_sfp, r_of_w_different]
    · rw [v,hu]; rfl
    · intro j hj
      rw [fr j (fun k hk => hj k (List.mem_cons_of_mem _ hk)), read_put, ite_eq_right (hj i (by simp))]

end A64
#trjitt_verify_axioms X86.index
#trjitt_verify_axioms X86.read_put
#trjitt_verify_axioms X86.run_sound
#trjitt_verify_axioms A64.words_le
#trjitt_verify_axioms A64.read_put
#trjitt_verify_axioms A64.pc_put
#trjitt_verify_axioms A64.run_sound
end Sinter.Splice
