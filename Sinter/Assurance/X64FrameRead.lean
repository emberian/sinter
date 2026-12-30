/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Body

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

open X64Stack
variable {mem : ZellicX86.Memory} {xs ys : Words}

private theorem dropPrefix (p : Words) (h : StackAt mem (p ++ xs)) : StackAt mem xs := by
  induction p with
  | nil => exact h
  | cons a p ih => exact ih h.2

private theorem indexed {v : Addr} {i : Nat} (h : StackAt mem (xs.reverse ++ ys))
    (atIndex : xs[i]? = some v) : word mem (top (ys.length + i + 1)) = v := by
  induction xs generalizing i ys with
  | nil => simp at atIndex
  | cons a xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    cases i with
    | zero =>
      have e : a = v := Option.some.inj atIndex
      exact (dropPrefix _ h).1.trans e
    | succ i =>
      have r := ih h (i := i) atIndex
      rw [List.length_cons,show ys.length + 1 + i + 1 = ys.length + (i+1) + 1 by omega] at r
      exact r

theorem savedAddress (height : Nat) (i : UInt16) :
    address (top (height+1)) i = top (height+6+i.toNat+1) := by
  have off : X64.spillDisp i = -((48+8*i.toNat : Nat) : Int) := by unfold X64.spillDisp; omega
  rw [address_eq,off,BitVec.ofInt_neg,BitVec.ofInt_natCast,← BitVec.sub_eq_add_neg,
    top,top,BitVec.sub_sub,← BitVec.ofNat_add]
  rw [show 8*(height+1)+(48+8*i.toNat) = 8*(height+6+i.toNat+1) by omega]

/-- Recover actual caller words from the suspended machine stack. The
    address of each spill uses the backend displacement relative to the
    caller's frame pointer, including the reserved callee-save area. -/
theorem X64StackFramesInv.readCaller {a : FrameSpec} {fr fs}
    (h : X64StackFramesInv a (fr :: fs) xs) (stack : StackAt mem xs) :
    word mem (top xs.length) = a.returnPC fr ∧
    ∃ f : SavedFrame, ∃ tail, f.matchesCaller a fr ∧ xs = f.words ++ tail ∧
      X64StackFramesInv a fs tail ∧ StackAt mem tail ∧
      (∀ bp, f.bp = some bp → word mem (top (tail.length+1)) = bp) ∧
      ∀ v ∈ a.live fr, ∀ i, (a.alloc fr).locOf v = .spill i →
        word mem (address (top (tail.length+1)) i) = (rdReg fr.callerRegs v).toBitVec := by
  obtain ⟨f,tail,ok,rfl,rest⟩ := h.resume
  refine ⟨stack.1.trans ok.1,f,tail,ok,rfl,rest,dropPrefix _ stack,?_,?_⟩
  · intro bp eq
    unfold SavedFrame.words at stack
    rw [eq] at stack
    simp only [List.append_assoc,List.cons_append,Option.toList_some,List.singleton_append] at stack
    exact (dropPrefix _ (dropPrefix _ (dropPrefix _ (dropPrefix _ stack.2)))).1
  · intro v hv i loc
    have seen := ok.2.2.2 v hv
    rw [loc] at seen
    have pos : f.spills ≠ [] := by intro e; rw [e] at seen; contradiction
    have present := ok.2.2.1 pos
    have len := ok.2.1 present
    have bpLen : f.bp.toList.length = 1 := by
      cases e : f.bp <;> rw [e] at present <;> first | rfl | contradiction
    unfold SavedFrame.words at stack
    simp only [List.append_assoc,List.cons_append] at stack
    have atSpills := dropPrefix _ stack.2
    have r := indexed (xs := f.spills) atSpills (i := i.toNat) seen
    simp only [List.length_append,List.length_reverse,List.length_map,bpLen] at r
    rw [savedAddress]
    have e : f.padding.length + (f.callee.length + (1 + tail.length)) = tail.length + 6 := by omega
    rw [e] at r
    exact r

end Sinter.Assurance
