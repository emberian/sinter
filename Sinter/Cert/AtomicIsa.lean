/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import Sinter.Backend.Arm64

set_option autoImplicit false

namespace Sinter.Backend.Arm64
open Sinter.Ir

/-- The pinned Arm.Exec release has no exclusive monitor. Extend its
    decoder only for the forms used by the emitter. The execution
    environment invalidates a reservation on interference and may
    fail an exclusive store spuriously. -/
inductive AtomicInst where
  | load (exclusive ordered : Bool)
  | store (exclusive ordered : Bool) (rt : BitVec 5)
  | clear
  | barrier
  deriving DecidableEq

open BitVec in
def decodeAtomic (w : BitVec 32) : Option AtomicInst :=
  match_bv w with
  | [1100100001011111, a:1, 111110110100000] => some (.load true (a == 1#1))
  | [1100100000010001, r:1, 1111101101, rt:5] => some (.store true (r == 1#1) rt)
  | [11001000110111111111110110100000] => some (.load false true)
  | [11001000100111111111110110100000] => some (.store false true 0#5)
  | [11010101000000110011111101011111] => some .clear
  | [11010101000000110011101110111111] => some .barrier
  | _ => none

def takesAcquire : MemOrder → Bool
  | .acquire | .acqRel | .seqCst => true
  | _ => false

def givesRelease : MemOrder → Bool
  | .release | .acqRel | .seqCst => true
  | _ => false

theorem decode_exclusives (o : MemOrder) :
    decodeAtomic (exclusiveLoad o).toBitVec = some (.load true (takesAcquire o)) ∧
    decodeAtomic (exclusiveStore o x14).toBitVec = some (.store true (givesRelease o) 14#5) ∧
    decodeAtomic (exclusiveStore o x15).toBitVec = some (.store true (givesRelease o) 15#5) := by
  cases o <;> decide +kernel

theorem decode_ordered :
    decodeAtomic 0xc8dffda0#32 = some (.load false true) ∧
    decodeAtomic 0xc89ffda0#32 = some (.store false true 0#5) ∧
    decodeAtomic 0xd5033f5f#32 = some .clear ∧
    decodeAtomic 0xd5033bbf#32 = some .barrier := by decide +kernel

abbrev Monitor := Option (BitVec 64)

def stepAtomic (w : BitVec 32) (s : ArmState) (reservation : Monitor)
    (grant : Bool) : Option (ArmState × Monitor) := do
  let op ← decodeAtomic w
  let a := read_gpr 64 13#5 s
  let next := write_pc (read_pc s + 4#64) s
  match op with
  | .load ex _ =>
    return (write_gpr 64 0#5 (read_mem_bytes 8 a s) next, if ex then some a else reservation)
  | .store ex _ rt =>
    let written := write_mem_bytes 8 a (read_gpr 64 rt s) next
    if !ex then return (written, none)
    if grant && reservation == some a then return (write_gpr 64 17#5 0#64 written, none)
    return (write_gpr 64 17#5 1#64 next, none)
  | .clear => return (next, none)
  | .barrier => return (next, reservation)

theorem step_exclusive_load (s : ArmState) (o : MemOrder) (m : Monitor) (g : Bool) :
    let a := read_gpr 64 13#5 s
    stepAtomic (exclusiveLoad o).toBitVec s m g =
      some (write_gpr 64 0#5 (read_mem_bytes 8 a s) (write_pc (read_pc s + 4#64) s),some a) := by
  unfold stepAtomic
  rw [(decode_exclusives o).1]
  rfl

theorem step_exclusive_store (s : ArmState) (o : MemOrder) :
    let a := read_gpr 64 13#5 s
    let next := write_pc (read_pc s + 4#64) s
    let w := (exclusiveStore o x15).toBitVec
    stepAtomic w s (some a) true =
      some (write_gpr 64 17#5 0#64 (write_mem_bytes 8 a (read_gpr 64 15#5 s) next),none) ∧
    stepAtomic w s none true = some (write_gpr 64 17#5 1#64 next,none) ∧
    stepAtomic w s (some a) false = some (write_gpr 64 17#5 1#64 next,none) ∧
    read_gpr 64 16#5 (write_gpr 64 17#5 0#64 (write_mem_bytes 8 a (read_gpr 64 15#5 s) next)) =
      read_gpr 64 16#5 s := by
  simp [stepAtomic, (decode_exclusives o).2.2, state_simp_rules, minimal_theory]

theorem step_ordered (s : ArmState) (m : Monitor) :
    let a := read_gpr 64 13#5 s
    let next := write_pc (read_pc s + 4#64) s
    stepAtomic 0xc8dffda0#32 s m true =
      some (write_gpr 64 0#5 (read_mem_bytes 8 a s) next,m) ∧
    stepAtomic 0xc89ffda0#32 s m true =
      some (write_mem_bytes 8 a (read_gpr 64 0#5 s) next,none) ∧
    stepAtomic 0xd5033f5f#32 s m true = some (next,none) ∧
    stepAtomic 0xd5033bbf#32 s m true = some (next,m) :=
  ⟨rfl,rfl,rfl,rfl⟩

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

#trjitt_verify_axioms decode_exclusives
#trjitt_verify_axioms decode_ordered
#trjitt_verify_axioms step_exclusive_load
#trjitt_verify_axioms step_exclusive_store
#trjitt_verify_axioms step_ordered
#trjitt_verify_axioms step_rmw_or
end Sinter.Backend.Arm64

namespace Sinter.Backend.X64
open ZellicX86

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Decode and execute down to the model's single locked memory event.
    Faults, split locks and permissions are still handled by Prog.run. -/
theorem step_cmpxchg (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream lockCmpxchg.view tail) = .ok i ∧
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
        done) := ⟨_,rfl,rfl⟩

theorem step_xchg (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream swapMem.view tail) = .ok i ∧
    ZellicX86.exec p i = (do
      let v ← readOp 64 (.reg ⟨64,1,false⟩)
      let m ← memRef { seg := none, base := some 2, index := none, scale := 1, disp := 0, ripRel := false, addr32 := false, width := 64 }
      let old ← Prog.lockedRmw m 64 (fun _ => v)
      writeOp (.reg ⟨64,1,false⟩) old
      done) := ⟨_,rfl,rfl⟩

theorem step_xadd (p : Profile) (tail : Nat → Option ZellicX86.Byte) :
    ∃ i, Decode.decode p.feat (fetchStream lockXadd.view tail) = .ok i ∧
    ZellicX86.exec p i = (do
      let y ← readOp 64 (.reg ⟨64,1,false⟩)
      let f ← Prog.readFlags
      let m ← memRef { seg := none, base := some 2, index := none, scale := 1, disp := 0, ripRel := false, addr32 := false, width := 64 }
      let old ← Prog.lockedRmw m 64 (fun x => x + y)
      let (_,f') ← addOp false old y f
      writeOp (.reg ⟨64,1,false⟩) old
      Prog.writeFlags f'
      done) := ⟨_,rfl,rfl⟩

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

#trjitt_verify_axioms step_cmpxchg
#trjitt_verify_axioms step_xchg
#trjitt_verify_axioms step_xadd
#trjitt_verify_axioms step_mfence
end Sinter.Backend.X64
