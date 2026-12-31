/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Paths
import Sinter.Frontend.ForeignAbi

/-! Machine-level frame rule for the C trampoline. The external call is
open. The save, restore and return run in the existing x86 step semantics. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Sinter.Assurance.ForeignAbi
open Sinter.Cert Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open X64Stack Sinter.Frontend.ForeignAbi

private theorem addZero (pc : Addr) : pc.add 0 = pc := by simp [Addr.add]

private theorem byteAt {code : ByteArray} {pc : Addr} {bs : List Byte} {i : Nat} {b : Byte}
    (text : inText code pc bs = true) (atI : bs[i]? = some b) :
    inText code (pc.add i) [b] = true := by
  obtain ⟨ok,range⟩ := Bool.and_eq_true_iff.mp text
  obtain ⟨lo,hi⟩ := of_decide_eq_true range
  have lt : i < bs.length := by
    by_cases inside : i < bs.length
    · exact inside
    · rw [List.getElem?_eq_none (by omega)] at atI
      contradiction
  have one := List.all_eq_true.mp ok i (List.mem_range.mpr lt)
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    have : j = 0 := by simpa using hj
    subst j
    rw [addZero]
    rw [atI] at one
    exact one
  · apply decide_eq_true
    simp only [Addr.add,BitVec.toNat_add,BitVec.toNat_ofNat,List.length_cons,List.length_nil]
    omega

/-- The middle segment includes argument moves, the external call and the
return conversion. It may clobber RDI and set RAX arbitrarily. Provided
it returns to the saved stack word with the caller's stack intact, the
emitted frame restores RDI, delivers RAX and consumes the return address. -/
theorem arena_restored {x : Import} {target : Nat} {bs : List UInt8}
    {code : ByteArray} {pc ra : Addr} {g f : Gprs} {xs : Words}
    (emitted : trampoline x target = some bs)
    (text : inText code pc (bs.map UInt8.toBitVec) = true)
    (room : (ra :: xs).length < 512) (can : ra.canonical prof.feat.la57 = true)
    (aligned : g.rsp.toNat % 16 = 8)
    (middle : Segment code (pc.add 1) (g.set rsp (g.rsp - 8)) (g.rdi :: ra :: xs)
      (pc.add (bs.length-2)) f (g.rdi :: ra :: xs))
    (sp : f.rsp = g.rsp - 8) :
    ∃ u, Segment code pc g (ra :: xs) ra u xs ∧
      u.rdi = g.rdi ∧ u.rax = f.rax ∧ u.rsp = g.rsp + 8 := by
  obtain ⟨_,_,_,_,_,_,shape⟩ := trampoline_certified emitted _ aligned
  have frame : ∃ body : List UInt8, bs = [0x57] ++ body ++ [0x5f,0xc3] := by
    rw [shape]
    simp only [List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩
  obtain ⟨body,eq⟩ := frame
  let pre : List UInt8 := [0x57] ++ body
  have size : bs.length - 2 = pre.length := by rw [eq]; simp [pre]
  rw [size] at middle
  rw [eq] at text
  have first := byteAt (i := 0) (b := 0x57) text rfl
  rw [addZero] at first
  change inText code pc ((pre ++ [0x5f,0xc3]).map UInt8.toBitVec) = true at text
  rw [List.map_append] at text
  have restore := byteAt (i := pre.length) (b := 0x5f) text (by
    rw [List.getElem?_append_right (by simp),List.length_map,Nat.sub_self]; rfl)
  have finish := byteAt (i := pre.length+1) (b := 0xc3) text (by
    rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left]; rfl)
  rw [show pc.add (pre.length+1) = (pc.add pre.length).add 1 by
    simp only [Addr.add,BitVec.ofNat_add,BitVec.add_assoc]] at finish
  have save := Segment.push (g := g) rdi room first
  have call := save.trans middle
  have pop := call.trans (Segment.pop rdi (by decide) restore)
  have done := pop.trans (Segment.ret finish can)
  refine ⟨_,done,rfl,rfl,?_⟩
  change f.rsp + 8 + 8 = g.rsp + 8
  rw [sp,BitVec.sub_add_cancel]

end Sinter.Assurance.ForeignAbi
