/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.X64IsaProofs
import Sinter.Cert.Arm64IsaProofs
import Sinter.Backend.X64
import Sinter.Backend.Arm64

set_option autoImplicit false

namespace Sinter.Backend.Arm64
open Sinter.Ir

/-- The imported Arm decoder has no exclusive load/store forms. This
covers every ordering and both scratch data registers used by the emitter. -/
theorem exclusive_decode (o : MemOrder) :
    decode_raw_inst (exclusiveLoad o).toBitVec = none ∧
    decode_raw_inst (exclusiveStore o x14).toBitVec = none ∧
    decode_raw_inst (exclusiveStore o x15).toBitVec = none := by
  cases o <;> decide +kernel

/-- Once an unsupported word is fetched, the imported executor records an
error and every remaining step leaves the faulting state unchanged. -/
theorem unsupported_stuck (s : ArmState) (w : BitVec 32)
    (ok : read_err s = .None) (fetch : fetch_inst (read_pc s) s = some w)
    (missing : decode_raw_inst w = none) (n : Nat) :
    let t := _root_.run (n+1) s
    read_err t ≠ .None ∧ read_pc t = read_pc s ∧ t.mem = s.mem := by
  have first : read_err (stepi s) ≠ .None ∧ read_pc (stepi s) = read_pc s ∧
      (stepi s).mem = s.mem := by
    simp only [stepi,ok,fetch,missing]
    simp [state_simp_rules, minimal_theory]
  have stuck (u : ArmState) (h : read_err u ≠ .None) : stepi u = u := by
    unfold stepi
    cases e : read_err u <;> first | rfl | contradiction
  have fixed (k : Nat) : _root_.run k (stepi s) = stepi s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run_opener_general,stuck _ first.1,ih]
  rw [run_opener_general,fixed]
  exact first

theorem exclusive_load_stuck (s : ArmState) (o : MemOrder)
    (ok : read_err s = .None)
    (fetch : fetch_inst (read_pc s) s = some (exclusiveLoad o).toBitVec) (n : Nat) :
    let t := _root_.run (n+1) s
    read_err t ≠ .None ∧ read_pc t = read_pc s ∧ t.mem = s.mem :=
  unsupported_stuck s _ ok fetch (exclusive_decode o).1 n

/-- The status test is on W17, including when the high half of X17 is
nonzero. Both paths preserve X16, memory, flags and all other registers. -/
theorem retry_x17 (s : ArmState) (cas : Bool)
    (ok : read_err s = .None)
    (fetch : fetch_inst (read_pc s) s = some (if cas then 0x35ffff91#32 else 0x35ffffb1#32)) :
    stepi s = write_pc (if read_gpr 32 17#5 s ≠ 0#32 then
      read_pc s + (if cas then 0xfffffffffffffff0#64 else 0xfffffffffffffff4#64)
      else read_pc s + 4#64) s := by
  have dec : decode_raw_inst (if cas then 0x35ffff91#32 else 0x35ffffb1#32) =
      some (.BR (.Compare_branch { sf := 0, op := 1, Rt := 17, imm19 := if cas then 0x7fffc else 0x7fffd })) := by cases cas <;> rfl
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ ok rfl fetch dec]
  cases cas <;> by_cases z : read_gpr 32 17#5 s = 0#32 <;>
    simp [exec_inst,BR.exec_compare_branch,BR.Compare_branch_inst.condition_holds,
      BR.Compare_branch_inst.branch_taken_pc,read_gpr_zr,BitVec.zero,z] <;> rfl

/-- The actual OR between the load and store is supported by upstream Arm.Exec. -/
theorem step_rmw_or (s : ArmState) (herr : read_err s = StateError.None)
    (fetch : fetch_inst (read_pc s) s = some (rmwWord .or64).toBitVec) :
    let t := stepi s
    read_pc t = read_pc s + 4#64 ∧ t.mem = s.mem ∧
    r (StateField.GPR 15#5) t = (r (StateField.GPR 0#5) s ||| r (StateField.GPR 14#5) s) := by
  have dec : decode_raw_inst (rmwWord .or64).toBitVec =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b01#2, shift := 0b00#2, N := 0#1,
          Rm := 14#5, imm6 := 0#6, Rn := 0#5, Rd := 15#5 })) := by decide +kernel
  unfold stepi
  dsimp only
  rw [herr]
  dsimp only
  rw [fetch]
  dsimp only
  rw [dec]
  dsimp only
  unfold exec_inst DPR.exec_logical_shifted_reg
  dsimp only
  simp [state_simp_rules, minimal_theory, bitvec_rules]

end Sinter.Backend.Arm64

namespace Sinter.Backend.X64
open ZellicX86

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Decode and execute down to the model's single locked memory event.
    Faults, split locks and permissions are still handled by Prog.run. -/
theorem step_cmpxchg (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream lockCmpxchg.view tail) = .ok i ∧ i.len = 5 ∧
    ZellicX86.exec p i = (do
      let a ← readOp 64 (accOf 64 0)
      let v ← readOp 64 (.reg ⟨64,1,false⟩)
      let old ← (do
        let m ← memRef { seg := none, base := some 2, index := none, scale := 1, disp := 0, ripRel := false, addr32 := false, width := 64 }
        Prog.lockedRmw m 64 fun x => if x = a then v else x)
      let f ← Prog.readFlags
      let (_,f') ← subOp false a old f
      Prog.writeFlags f'
      if old = a then done else do
        writeOp (accOf 64 0) old
        done) := ⟨_,rfl,rfl,rfl⟩

theorem step_xchg (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream swapMem.view tail) = .ok i ∧ i.len = 3 ∧
    ZellicX86.exec p i = (do
      let v ← readOp 64 (.reg ⟨64,1,false⟩)
      let m ← memRef { seg := none, base := some 2, index := none, scale := 1, disp := 0, ripRel := false, addr32 := false, width := 64 }
      let old ← Prog.lockedRmw m 64 (fun _ => v)
      writeOp (.reg ⟨64,1,false⟩) old
      done) := ⟨_,rfl,rfl,rfl⟩

theorem step_xadd (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream lockXadd.view tail) = .ok i ∧ i.len = 5 ∧
    ZellicX86.exec p i = (do
      let y ← readOp 64 (.reg ⟨64,1,false⟩)
      let f ← Prog.readFlags
      let m ← memRef { seg := none, base := some 2, index := none, scale := 1, disp := 0, ripRel := false, addr32 := false, width := 64 }
      let old ← Prog.lockedRmw m 64 (fun x => x + y)
      let (_,f') ← addOp false old y f
      writeOp (.reg ⟨64,1,false⟩) old
      Prog.writeFlags f'
      done) := ⟨_,rfl,rfl,rfl⟩

theorem step_mfence (p : Profile) (s : State) (o : Oracle) (t : Nat)
    (tail : Nat → Option ZellicX86.Byte)
    (tf : s.cpu.rflags.tf = false)
    (fetch : fetchByte p.feat s = fetchStream mfence.view tail) :
    ∃ s', (instruction p s).runStream o t = (.running s' none,t) ∧
      s'.cpu.rip = s.cpu.rip.add 3 ∧ s'.proc = s.proc ∧ s'.cpu.gpr = s.cpu.gpr := by
  have dec : Decode.decode p.feat (fetchByte p.feat s) =
      .ok { mn := .mfence, opsz := 32, ops := [], len := 3, rep := none,
            lock := false, mask := none, zero := false, fop := 0 } := by
    rw [fetch]
    rfl
  unfold instruction
  simp only [tf, Bool.false_eq_true, ↓reduceIte, dec]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

end Sinter.Backend.X64
