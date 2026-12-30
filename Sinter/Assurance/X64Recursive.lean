/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Examples
import Sinter.Assurance.X64Paths

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Example

/-- Public wrapper, recursive entry, nonzero block, continuation, base case.
    Both the bytes and their use below are checked by the kernel. -/
def image : ByteArray := ⟨#[
  65,87,73,137,255,76,137,255,65,95,233,0,0,0,0,
  65,87,73,137,255,72,133,246,15,132,25,0,0,0,
  72,141,118,255,76,137,255,232,230,255,255,255,
  72,137,198,72,141,118,3,72,137,240,65,95,195,
  72,137,240,65,95,195]⟩

theorem emitted : ∃ w, X64.emitModuleX64 recursive = some (image,w) := by
  have h : (X64.emitModuleX64 recursive).any (fun p => decide (p.1.data.toList = image.data.toList)) = true :=
    by decide +kernel
  cases e : X64.emitModuleX64 recursive with
  | none => rw [e] at h; contradiction
  | some pair =>
    obtain ⟨⟨⟨bytes⟩⟩,w⟩ := pair
    rw [e] at h
    have eq : bytes = image.data.toList := of_decide_eq_true h
    exact ⟨w,by rw [eq]⟩

/-- #tooth Damage the saved register, its restore or a byte of the recursive
    displacement. Each mutation has the original length and witness. -/
theorem mutations :
    (X64.emitModuleX64 recursive).any (fun (c,w) =>
      checkNativeModuleX64 recursive c w &&
      !checkNativeModuleX64 recursive (c.set! 16 0x56) w &&
      !checkNativeModuleX64 recursive (c.set! 52 0x5e) w &&
      !checkNativeModuleX64 recursive (c.set! 37 0xe7) w) = true := by decide +kernel

open X64Stack

/-- The wrapper restores the saved R15 before the tail jump. -/
theorem tail (g : Gprs) (xs : Words) (room : xs.length < 512) :
    ∃ f, Segment image 0x20000 g xs 0x2000f f xs ∧
      f.rsi = g.rsi ∧ f.rdi = g.rdi ∧ f.r15 = g.r15 := by
  have a := Segment.push (code := image) (pc := 0x20000) (g := g) r15 room (by decide +kernel)
  have b := a.trans (Segment.data r15 (.mov rdi) (by decide) rfl (by decide +kernel))
  have c := b.trans (Segment.data rdi (.mov r15) (by decide) rfl (by decide +kernel))
  have d := c.trans (Segment.pop r15 (by decide) (by decide +kernel))
  have e := d.trans (Segment.jump (.inr 0) (by decide +kernel) (by decide +kernel))
  exact ⟨_,e,rfl,rfl,rfl⟩

theorem dispatch (g : Gprs) (xs : Words) (room : xs.length < 512) :
    ∃ f, Segment image 0x2000f g xs (if g.rsi = 0 then 0x20036 else 0x2001d) f (g.r15 :: xs) ∧
      f.rsi = g.rsi ∧ f.r15 = g.rdi := by
  have a := Segment.push (code := image) (pc := 0x2000f) (g := g) r15 room (by decide +kernel)
  have b := a.trans (Segment.data r15 (.mov rdi) (by decide) rfl (by decide +kernel))
  have c := b.trans (Segment.testBranch rsi false (.inr 25)
    (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have eq : Segment.branchPC 0x20014 false (.inr 25) g.rsi =
      (if g.rsi = 0 then 0x20036 else 0x2001d) := by
    simp [Segment.branchPC]
    split <;> decide +kernel
  rw [← eq]
  exact ⟨_,c,rfl,rfl⟩

theorem descend (g : Gprs) (xs : Words) (room : xs.length < 512) :
    ∃ f, Segment image 0x2001d g xs 0x2000f f (0x20029 :: xs) ∧
      f.rsi = g.rsi - 1 ∧ f.rdi = g.r15 ∧ f.r15 = g.r15 := by
  have a := Segment.data (code := image) (pc := 0x2001d) (g := g) (xs := xs)
    rsi (.addOffset rsi (-1)) (by decide) rfl (by decide +kernel)
  have b := a.trans (Segment.data rdi (.mov r15) (by decide) rfl (by decide +kernel))
  have hop (z : Gprs) : Segment image 0x20024 z xs 0x2000f
      (z.set rsp (z.rsp - 8)) (0x20029 :: xs) := by
    have e := Segment.call (code := image) (pc := 0x20024) (g := z)
      (-26) room (by decide +kernel) (by decide +kernel)
    rw [show (0x20024 : Addr).add 5 + delta (.inr (-26)) = 0x2000f by decide +kernel] at e
    exact e
  have copied (p : Gprs) :
      let q := p.set rdi ((Data.mov r15).value p rdi)
      q.rsi = p.rsi ∧ q.rdi = p.r15 ∧ q.r15 = p.r15 := by
    exact ⟨rfl,rfl,rfl⟩
  have setup : ∃ z, Segment image 0x2001d g xs 0x20024 z xs ∧
      z.rsi = g.rsi + (ext (-1)).toBitVec ∧ z.rdi = g.r15 ∧ z.r15 = g.r15 :=
    by
      let u := g.set rsi ((Data.addOffset rsi (-1)).value g rsi)
      have step (v : Addr) : (g.set rsi v).r15 = g.r15 := rfl
      have kept : u.r15 = g.r15 := step _
      obtain ⟨a1,a2,a3⟩ := copied u
      exact ⟨_,b,a1,a2.trans kept,a3.trans kept⟩
  obtain ⟨z,path,dec,arg,pin⟩ := setup
  have c := path.trans (hop z)
  have eq : (ext (-1)).toBitVec = -(1 : BitVec 64) := by decide +kernel
  refine ⟨_,c,?_,arg,pin⟩
  change z.rsi = g.rsi - 1
  rw [dec,eq,BitVec.sub_eq_add_neg]

theorem baseCase (g : Gprs) (saved ra : Addr) (xs : Words) (can : ra.canonical prof.feat.la57 = true) :
    ∃ f, Segment image 0x20036 g (saved :: ra :: xs) ra f xs ∧ f.rax = g.rsi ∧ f.r15 = saved := by
  have a := Segment.data (code := image) (pc := 0x20036) (g := g) (xs := saved :: ra :: xs)
    rax (.mov rsi) (by decide) rfl (by decide +kernel)
  have b := a.trans (Segment.pop r15 (by decide) (by decide +kernel))
  have c := b.trans (Segment.ret (by decide +kernel) can)
  exact ⟨_,c,rfl,rfl⟩

theorem resume (g : Gprs) (saved ra : Addr) (xs : Words) (can : ra.canonical prof.feat.la57 = true) :
    ∃ f, Segment image 0x20029 g (saved :: ra :: xs) ra f xs ∧ f.rax = g.rax + 3 ∧ f.r15 = saved := by
  have a := Segment.data (code := image) (pc := 0x20029) (g := g) (xs := saved :: ra :: xs)
    rsi (.mov rax) (by decide) rfl (by decide +kernel)
  have b := a.trans (Segment.data rsi (.addOffset rsi 3) (by decide) rfl (by decide +kernel))
  have c := b.trans (Segment.data rax (.mov rsi) (by decide) rfl (by decide +kernel))
  have d := c.trans (Segment.pop r15 (by decide) (by decide +kernel))
  have e := d.trans (Segment.ret (by decide +kernel) can)
  exact ⟨_,e,rfl,rfl⟩

end Example
end Sinter.Assurance
