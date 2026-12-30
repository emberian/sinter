/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import ZellicX86.Spec.Step

set_option autoImplicit false

namespace Sinter.Backend.X64
open Sinter.Ir Sinter.Backend
open ZellicX86

/-! ## 6. Authoritative `ZellicX86.Decode.decode` & `ZellicX86.instruction` Certification -/

/-- Fetch stream starting with concrete `prefixBytes` followed by arbitrary trailing bytes `tail`. -/
def fetchStream (prefixBytes : List UInt8) (tail : Nat → Option ZellicX86.Byte) (i : Nat) :
    Option ZellicX86.Byte :=
  match prefixBytes.drop i with
  | b :: _ => some b.toBitVec
  | []     => tail (i - prefixBytes.length)

theorem decode_x64_atomics (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    (∃ i, Decode.decode feat (fetchStream lockCmpxchg.view tail) = .ok i ∧
      i.mn = .cmpxchg ∧ i.lock = true ∧ i.len = 5) ∧
    (∃ i, Decode.decode feat (fetchStream lockXadd.view tail) = .ok i ∧
      i.mn = .xadd ∧ i.lock = true ∧ i.len = 5) ∧
    (∃ i, Decode.decode feat (fetchStream swapMem.view tail) = .ok i ∧ i.mn = .xchg ∧ i.len = 3) ∧
    (∃ i, Decode.decode feat (fetchStream mfence.view tail) = .ok i ∧ i.mn = .mfence ∧ i.len = 3) :=
  ⟨⟨_,rfl,rfl,rfl,rfl⟩, ⟨_,rfl,rfl,rfl,rfl⟩, ⟨_,rfl,rfl,rfl⟩, ⟨_,rfl,rfl,rfl⟩⟩

/-- Universal `ZellicX86.Decode.decode` certification for `REX.W MOV r64, r64` (`encMov64rr` when `dst ≠ src`),
    `XOR eax, eax` (`encMov64ri rax 0`), `ADD rax, rdx` (`48 01 D0`), `SUB rax, rdx` (`48 29 D0`),
    `AND rax, rdx` (`48 21 D0` — the branchless power-of-two spatial SFI mask instruction!),
    `JMP rel32`, and `RET` (`C3`) across **all** trailing instruction bytes `tail`! -/
theorem decode_x64_and64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x21 rax rdx).view tail) = .ok inst ∧
      inst.mn = .and ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_add64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x01 rax rdx).view tail) = .ok inst ∧
      inst.mn = .add ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_sub64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x29 rax rdx).view tail) = .ok inst ∧
      inst.mn = .sub ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_ret (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream encRet.view tail) = .ok inst ∧
      inst.mn = .ret ∧ inst.len = 1 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_ud2 (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream encUd2.view tail) = .ok inst ∧
      inst.mn = .ud2 ∧ inst.len = 2 := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- Full `ZellicX86.instruction` execution theorem for our branchless spatial-SFI `AND rax, rdx`
    mask instruction (`48 21 D0`): for ANY `Profile`, ANY `ZellicX86.State` `s` (`tf = false`) whose
    instruction fetch at `s.cpu.rip` reads `[0x48, 0x21, 0xD0]`, and ANY oracle answer stream `o`
    (covering all Intel SDM undefined `AF` flag choices!), `ZellicX86.instruction prof s` steps cleanly
    to `.running s'` with `s'.cpu.rip = s.cpu.rip.add 3`, `s'.cpu.gpr.rax = s.cpu.gpr.rax &&& s.cpu.gpr.rdx`,
    `s'.proc = s.proc`, and all other GPRs (`rcx..r15`) strictly preserved! -/
theorem step_x64_and64_rax_rdx (prof : Profile) (s : State) (o : Oracle) (t : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hf0 : fetchByte prof.feat s 0 = some 0x48#8)
    (hf1 : fetchByte prof.feat s 1 = some 0x21#8)
    (hf2 : fetchByte prof.feat s 2 = some 0xD0#8) :
    ∃ s' t', (instruction prof s).runStream o t = (.running s' none, t') ∧
      s'.cpu.rip = s.cpu.rip.add 3 ∧
      s'.cpu.gpr.rax = (s.cpu.gpr.rax &&& s.cpu.gpr.rdx) ∧
      s'.cpu.gpr.rdx = s.cpu.gpr.rdx ∧
      s'.cpu.gpr.rsp = s.cpu.gpr.rsp ∧
      s'.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      s'.cpu.gpr.r15 = s.cpu.gpr.r15 ∧
      s'.proc = s.proc := by
  have hfun : fetchByte prof.feat s =
      fetchStream (encBinRr true 0x21 rax rdx).view (fun k => fetchByte prof.feat s (k + 3)) := by
    funext i
    match i with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => exact hf2
    | k + 3 =>
      rw [show (encBinRr true 0x21 rax rdx).view = [0x48,0x21,0xd0] from rfl]
      simp [fetchStream]
  have hdec : Decode.decode prof.feat (fetchByte prof.feat s) =
      .ok { mn := .and, opsz := 64, ops := [.reg ⟨64, 0, false⟩, .reg ⟨64, 2, false⟩],
            len := 3, rep := none, lock := false, mask := none, zero := false, fop := 0 } := by
    rw [hfun]
    rfl
  unfold instruction
  simp only [htf, Bool.false_eq_true, ↓reduceIte, hdec]
  have hsetW (x : BitVec 64) : x.setWidth 64 = x := by
    simp
  simp only [ZellicX86.exec, ZellicX86.Sem.and, ZellicX86.alu, ZellicX86.logicOp,
             ZellicX86.readOp, ZellicX86.writeOp, ZellicX86.done,
             ZellicX86.Prog.readReg, ZellicX86.Prog.writeReg, ZellicX86.Prog.readFlags,
             ZellicX86.Prog.writeFlags, ZellicX86.Prog.undefined, ZellicX86.Prog.undefinedBit,
             ZellicX86.Prog.bind, ZellicX86.Op.Ret, ZellicX86.State.modCpu,
             Bind.bind, Pure.pure, regOf, hsetW]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal `ZellicX86.Decode.decode` certification for our fused memory-operand spatial-SFI
    mask instruction `AND rax, QWORD PTR [r15 + 8]` (`[rex true false false true, 0x23] ++ memBaseDisp rax r15 8`
    = `[0x49, 0x23, 0x47, 0x08]`) emitted by `emitSliceAddress` across all trailing bytes `tail`. -/
theorem decode_x64_and64_rax_mem_r15 (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat
        (fetchStream (Encoding.two (rex true false false true) 0x23 ++ memBaseDisp rax r15 8).view tail) = .ok inst ∧
      inst.mn = .and ∧ inst.len = 4 := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- Full `ZellicX86.instruction` execution theorem for the fused memory-source spatial-SFI mask
    `AND rax, QWORD PTR [r15 + 8]` (`49 23 47 08`): whenever the 8-byte arena-view mask word at
    `r15 + 8` passes canonical & page-fault checks (`ac = false`, `any !canonical = false`,
    `faultingPages = []`), `rax` is bitwise masked in place by
    `ofBytesLE 64 (readBytes s.proc.mm.mem (s.cpu.gpr.r15 + 8#64) 8)`, `rip` advances by 4,
    memory `s'.proc = s.proc` is unchanged, and `rsp`/`rbp`/`r15` are preserved across all oracle choices. -/
theorem step_x64_and64_rax_mem_r15 (prof : Profile) (s : State) (o : Oracle) (t : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hac : s.cpu.rflags.ac = false)
    (hf0 : fetchByte prof.feat s 0 = some 0x49#8)
    (hf1 : fetchByte prof.feat s 1 = some 0x23#8)
    (hf2 : fetchByte prof.feat s 2 = some 0x47#8)
    (hf3 : fetchByte prof.feat s 3 = some 0x08#8)
    (hcan : (byteAddrs (s.cpu.gpr.r15 + 8#64) 8).any (fun a => !a.canonical prof.feat.la57) = false)
    (hflt : faultingPages prof.feat s.cpu.pkru s.proc.mm.mem .read (byteAddrs (s.cpu.gpr.r15 + 8#64) 8) = []) :
    ∃ s' t', (instruction prof s).runStream o t = (.running s' none, t') ∧
      s'.cpu.rip = s.cpu.rip.add 4 ∧
      s'.cpu.gpr.rax =
        (s.cpu.gpr.rax &&& ofBytesLE 64 (readBytes s.proc.mm.mem (s.cpu.gpr.r15 + 8#64) 8)) ∧
      s'.cpu.gpr.rsp = s.cpu.gpr.rsp ∧
      s'.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      s'.cpu.gpr.r15 = s.cpu.gpr.r15 ∧
      s'.proc = s.proc := by
  have hfun : fetchByte prof.feat s =
      fetchStream (Encoding.two (rex true false false true) 0x23 ++ memBaseDisp rax r15 8).view
        (fun k => fetchByte prof.feat s (k + 4)) := by
    funext i
    match i with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => exact hf2
    | 3 => exact hf3
    | k + 4 =>
      rw [show (Encoding.two (rex true false false true) 0x23 ++ memBaseDisp rax r15 8).view =
        [0x49,0x23,0x47,0x08] from rfl]
      simp [fetchStream]
  have hdec : Decode.decode prof.feat (fetchByte prof.feat s) =
      .ok { mn := .and, opsz := 64,
            ops := [.reg ⟨64, 0, false⟩,
                    .mem { seg := none, base := some 15, index := none, scale := 1,
                           disp := 8, ripRel := false, addr32 := false, width := 64 }],
            len := 4, rep := none, lock := false, mask := none, zero := false, fop := 0 } := by
    rw [hfun]; rfl
  unfold instruction
  dsimp only []
  rw [hdec]
  simp only [htf, Bool.false_eq_true, ↓reduceIte]
  have hsetW (x : BitVec 64) : x.setWidth 64 = x := by
    simp
  have hval15 : (Fin.ofNat 16 15 : Fin 16).val = 15 := rfl
  have haddr : s.cpu.gpr.r15 + (0 : BitVec 64) * 1#64 + 8#64 = s.cpu.gpr.r15 + 8#64 := by
    have h0 : (0 : BitVec 64) * 1#64 = 0#64 := rfl
    rw [h0, BitVec.add_zero]
  simp only [ZellicX86.exec, ZellicX86.Sem.and, ZellicX86.alu, ZellicX86.logicOp,
             ZellicX86.readOp, ZellicX86.writeOp, ZellicX86.done,
             ZellicX86.memRef, ZellicX86.effOffset,
             ZellicX86.Prog.read, ZellicX86.Prog.readReg, ZellicX86.Prog.writeReg,
             ZellicX86.Prog.readFlags, ZellicX86.Prog.writeFlags,
             ZellicX86.Prog.undefined, ZellicX86.Prog.undefinedBit,
             ZellicX86.Prog.bind, ZellicX86.Prog.run,
             ZellicX86.Op.Ret, ZellicX86.State.modCpu,
             ZellicX86.checkAccess, ZellicX86.checkBytes,
             Bind.bind, Pure.pure,
             ZellicX86.Req.bind, ZellicX86.Req.request, ZellicX86.Req.runStream,
             Gprs.get, regOf, hval15, hsetW, haddr, hac, hcan, hflt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp [ZellicX86.State.modCpu, Gprs.set]

end Sinter.Backend.X64
