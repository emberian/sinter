/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Paths

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Segment
open X64Stack

variable {code : ByteArray} {pc : Addr} {g f : Gprs} {xs : Words}

theorem idle : Segment code pc g xs pc g xs :=
  fun s h _ k => ⟨(s,k),⟨0,rfl⟩,h⟩

/-- A run of saves or restores at successive PCs. -/
def sequence (op : Reg → List Byte) (code : ByteArray) : Addr → List Reg → Prop
  | _, [] => True
  | p, r :: rs => inText code p (op r) = true ∧ sequence op code (p.add (op r).length) rs

def saves := sequence Trjitt.Emit.X64Encoder.push64
def pops := sequence Trjitt.Emit.X64Encoder.pop64

def endPC (op : Reg → List Byte) : Addr → List Reg → Addr
  | p, [] => p
  | p, r :: rs => endPC op (p.add (op r).length) rs

def saved (rs : List Reg) (g : Gprs) := rs.reverse.map g.get

theorem encodings : ∀ r : Reg,
    (X64.encPush r.val.toUInt8).view.map UInt8.toBitVec = Trjitt.Emit.X64Encoder.push64 r ∧
    (X64.encPop r.val.toUInt8).view.map UInt8.toBitVec = Trjitt.Emit.X64Encoder.pop64 r :=
  by decide +kernel

/-- Any save list, including the odd-length padding register RCX. -/
theorem saveAll (rs : List Reg) (g : Gprs) (xs : Words)
    (ok : rsp ∉ rs) (room : xs.length + rs.length ≤ 512) (bs : saves code pc rs) :
    ∃ f, Segment code pc g xs (endPC Trjitt.Emit.X64Encoder.push64 pc rs) f (saved rs g ++ xs) ∧
      ∀ r, r ≠ rsp → f.get r = g.get r := by
  induction rs generalizing pc g xs with
  | nil => exact ⟨_,idle,fun _ _ => rfl⟩
  | cons r rs ih =>
    simp only [List.mem_cons,not_or] at ok
    rw [List.length_cons] at room
    have one := push (g := g) (xs := xs) r (by omega) bs.1
    obtain ⟨f,next,kept⟩ := ih (g.set rsp (g.rsp-8)) (g.get r :: xs) ok.2
      (by simp; omega) bs.2
    have eq : saved rs (g.set rsp (g.rsp-8)) = saved rs g := by
      apply List.map_congr_left
      intro d hd
      have ne : rsp ≠ d := by intro h; subst d; exact ok.2 (List.mem_reverse.mp hd)
      exact gprs_get_set_ne _ ne _
    rw [eq] at next
    refine ⟨f,?_,fun d ne => (kept d ne).trans (gprs_get_set_ne _ ne.symm _)⟩
    simp only [endPC,saved,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    exact one.trans next

/-- Restore the pushed words, in reverse order, even if the intervening
    code changed all volatile registers. RSP is tracked by the stack index. -/
theorem popAll (rs : List Reg) (g f : Gprs) (xs : Words)
    (ok : rsp ∉ rs) (bs : pops code pc rs) :
    ∃ u, Segment code pc f (rs.map g.get ++ xs) (endPC Trjitt.Emit.X64Encoder.pop64 pc rs) u xs ∧
      ∀ r, r ≠ rsp → u.get r = if r ∈ rs then g.get r else f.get r := by
  induction rs generalizing pc f with
  | nil => exact ⟨_,idle,by simp⟩
  | cons r rs ih =>
    simp only [List.mem_cons,not_or] at ok
    have one := pop (g := f) (xs := rs.map g.get ++ xs) (v := g.get r) r (Ne.symm ok.1) bs.1
    obtain ⟨u,next,kept⟩ := ih ((f.set rsp (f.rsp+8)).set r (g.get r)) ok.2 bs.2
    refine ⟨u,one.trans next,?_⟩
    intro d ne
    rw [kept d ne,gprs_get_set_eq_ite,gprs_get_set_ne _ ne.symm]
    by_cases e : d = r
    · subst d; simp
    · simp [e,Ne.symm e]

/-- Close an ordinary register-result continuation. The source of the MOV
    is the callee's RAX. Padding and saved registers are popped first. -/
theorem restoreResult (rs : List Reg) (g f : Gprs) (xs : Words) (dst : Reg)
    (ok : rsp ∉ rs) (ret : rax ∉ rs) (sp : dst ≠ rsp)
    (bs : pops code pc rs.reverse)
    (mov : inText code (endPC Trjitt.Emit.X64Encoder.pop64 pc rs.reverse)
      (mov64rr dst rax) = true) :
    ∃ u, Segment code pc f (saved rs g ++ xs)
        ((endPC Trjitt.Emit.X64Encoder.pop64 pc rs.reverse).add (mov64rr dst rax).length) u xs ∧
      u.get dst = f.rax ∧ ∀ r ∈ rs, r ≠ dst → u.get r = g.get r := by
  obtain ⟨u,path,keep⟩ := popAll rs.reverse g f xs (by simpa using ok) bs
  have step := path.trans (data dst (.mov rax) sp rfl mov)
  refine ⟨_,step,?_,?_⟩
  · rw [gprs_get_set_self]
    change u.get rax = f.get rax
    rw [keep _ (by decide),ite_eq_right (by simpa using ret)]
  · intro r hr ne
    have diff : r ≠ rsp := by intro h; subst r; contradiction
    rw [gprs_get_set_ne _ ne.symm,keep r diff,ite_eq_left (List.mem_reverse.mpr hr)]

end Segment
end Sinter.Assurance
