/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.IsaSimulation

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Examples
open Sinter.Ir Sinter.Cert Sinter.Backend

def relay : SinterFunc :=
  SinterFunc.ofSlots "relay" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
    #[.tailCall 1 0 1 1] #[0]

def count : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "count" 1 .i64
      #[.i64,.tok,.tok,.i64,.i64,.tok,.i64,.tok]
      #[⟨0,1,0,1,1⟩,⟨1,5,0,0,2⟩,⟨5,6,0,0,7⟩]
      #[.brCond 0 1 0 0 2 0 0 1,
        .aluImm .sub64 3 0 1, .call .i64 4 5 1 1 1 2, .aluImm .add64 6 4 1, .ret .i64 6 5,
        .ret .i64 0 7] #[0,3]], entryFunc := 0 }

def readByte : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "read_byte" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .sliceLoad .w8 true 3 0 0 2 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

def loop : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "loop" 1 .i64
      #[.i64,.tok,.i64,.tok,.tok,.i64,.tok]
      #[⟨0,1,0,1,1⟩,⟨1,3,1,1,3⟩,⟨3,5,0,0,4⟩,⟨5,6,0,0,6⟩]
      #[.br 1 0 1 1, .observePt 1 3, .brCond 2 2 0 0 3 0 0 3,
        .aluImm .sub64 5 2 1, .br 1 2 1 4, .ret .i64 2 6] #[0,2,5]], entryFunc := 0 }

def code (m : SinterModule) : ByteArray :=
  ((Arm64.emitModuleArm64 m).map Prod.fst).getD ByteArray.empty

def Emitted (m : SinterModule) : Prop :=
  ∃ w, Arm64.emitModuleArm64 m = some (code m,w) ∧ w.funcs[0]!.entryOff = 0 ∧
    (∀ f ∈ w.funcs.toList, Arm64.frameBytes f.alloc.numSpills f.alloc.numSpill128 ≤ 4080) ∧
    checkNativeModuleArm64 m (code m) w = true

private theorem certify (m : SinterModule)
    (h : ((Arm64.emitModuleArm64 m).any fun (_,w) => w.funcs[0]!.entryOff == 0 &&
      w.funcs.toList.all fun f => decide (Arm64.frameBytes f.alloc.numSpills f.alloc.numSpill128 ≤ 4080)) = true) :
    Emitted m := by
  cases e : Arm64.emitModuleArm64 m with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨b,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
    unfold Emitted code
    rw [e]
    exact ⟨w,rfl,h.1,h.2,Arm64.emitModuleArm64_sound e⟩

theorem count_emitted : Emitted count := certify _ (by decide +kernel)
theorem loop_emitted : Emitted loop := certify _ (by decide +kernel)
theorem byte_emitted : Emitted readByte := certify _ (by decide +kernel)

def byteEntry : ArmState :=
  write_mem_bytes 8 0x8000 42 <| write_mem_bytes 8 0x4010 16 <|
  write_mem_bytes 8 0x4008 15 <| write_mem_bytes 8 0x4000 0x8000 <|
  write_gpr 64 0 0x4000 (armCallEntry (code readByte) 0 [0])

def arena : ArenaView := ⟨0x8000,15,16,⟨(42 :: List.replicate 31 0).toArray⟩⟩

theorem byte_source : arena.wf = true ∧ checkModuleWf readByte = true ∧
    evalModule 4 readByte [0] #[arena] = some (.returned 42 #[arena] []) :=
  ⟨rfl,rfl,rfl⟩

theorem byte_at_load :
    let s := run 14 byteEntry
    read_err s = .None ∧ read_pc s = 56 ∧ read_gpr 64 15 s = 0x8000 ∧
    read_gpr 64 13 s = 0 ∧ read_mem_bytes 1 0x8000 s = 42 ∧
    fetch_inst (read_pc s) s = some (Arm64.encLdrReg .w8 true 1 15 13).toBitVec := by
  dsimp only
  decide +kernel

/-- #tooth A well-formed two-function image, using a tail transfer and
    a fallthrough. Even with the descriptor and payload installed, the
    upstream decoder cannot execute the indexed LDRB at byte 56. -/
theorem tooth_byte_no_return (n : Nat) :
    ¬(read_err (run n byteEntry) = .None ∧ read_pc (run n byteEntry) = 0x100) := by
  rintro ⟨ok,pc⟩
  by_cases small : n ≤ 14
  · have early : ((List.range 15).all fun i => read_pc (run i byteEntry) != 0x100) = true := by
      decide +kernel
    have ne := List.all_eq_true.mp early n (List.mem_range.mpr (by omega))
    simp [pc] at ne
  · obtain ⟨valid,_,_,_,_,fetch⟩ := byte_at_load
    rw [show n = 14 + (n - 15 + 1) by omega, run_plus] at ok
    exact (Arm64.unsupported_stuck _ _ valid fetch (by decide +kernel) (n-15)).1 ok

/-- The ordinary direct heap load at zero displacement has the same
    missing register-offset addressing mode as the narrow sandbox path. -/
theorem indexed_heap_word :
    let plan : AllocPlan := ⟨3,0,0,0,#[.physGpr 1,.erased,.physGpr 2],[]⟩
    let load := SinterSlot.sliceLoad .w64 true 2 0 0 1 0
    (Arm64.heapBodySlot? sampleValidFunc plan #[] 0 load).map Encoding.view =
      some (Encoding.word (Arm64.encLdrReg .w64 true 3 16 2)).view ∧
    decode_raw_inst (Arm64.encLdrReg .w64 true 3 16 2).toBitVec = none := by
  dsimp only
  decide +kernel

def compareSelf : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "equal" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .cmp .eq false 3 0 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

theorem compare_emitted : Emitted compareSelf := certify _ (by decide +kernel)

theorem compare_source : checkModuleWf compareSelf = true ∧
    evalModule 4 compareSelf [9] #[] = some (.returned 1 #[] []) := ⟨rfl,rfl⟩

def compareEntry := armCallEntry (code compareSelf) 0 [9]

theorem compare_fault :
    let s := run 8 compareEntry
    read_pc s = 32 ∧ read_err s = .None ∧
      fetch_inst (read_pc s) s = some (Arm64.encCset64 1 .eq).toBitVec ∧
      read_err (stepi s) ≠ .None := by
  dsimp only
  decide +kernel

private theorem stuck {s : ArmState} {cut n : Nat}
    (err : read_err (run cut s) ≠ .None) (later : cut ≤ n) :
    read_err (run n s) ≠ .None := by
  have fixed : stepi (run cut s) = run cut s := by
    generalize run cut s = t at *
    unfold stepi
    cases h : read_err t <;> first | rfl | contradiction
  have stay (k : Nat) : run k (run cut s) = run cut s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run_opener_general,fixed,ih]
  rw [show n = cut + (n-cut) by omega,run_plus,stay]
  exact err

/-- #tooth Even pure code with one input and an empty arena array can
    stop. CSET is CSINC, which the pinned conditional-select executor
    marks unimplemented. No later choice of fuel can repair this fault. -/
theorem tooth_cmp_no_return (n : Nat) :
    ¬(read_err (run n compareEntry) = .None ∧ read_pc (run n compareEntry) = 0x100) := by
  rintro ⟨ok,pc⟩
  by_cases small : n ≤ 8
  · have early : ((List.range 9).all fun i => read_pc (run i compareEntry) != 0x100) = true := by
      decide +kernel
    have ne := List.all_eq_true.mp early n (List.mem_range.mpr (by omega))
    simp [pc] at ne
  · have err : read_err (run 9 compareEntry) ≠ .None := compare_fault.2.2.2
    exact stuck err (by omega : 9 ≤ n) ok

def readWord : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "read_word" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .sliceLoad .w64 true 3 0 0 2 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

theorem word_emitted : Emitted readWord := certify _ (by decide +kernel)

def bare := armCallEntry (code readWord) 0 [0]

def installed :=
  write_mem_bytes 8 0x8000 42 <| write_mem_bytes 8 0x4010 16 <|
  write_mem_bytes 8 0x4008 15 <| write_mem_bytes 8 0x4000 0x8000 <|
  write_gpr 64 0 0x4000 bare

/-- #tooth Change only the initial ABI state. The whole-word addressing
    mode executes successfully in both runs. Only the initialized state
    returns the value from the evaluator's arena. -/
theorem word_entry :
    evalModule 4 readWord [0] #[arena] = some (.returned 42 #[arena] []) ∧
    read_err (run 20 installed) = .None ∧ read_pc (run 20 installed) = 0x100 ∧
    read_gpr 64 0 (run 20 installed) = 42 ∧ read_gpr 64 31 (run 20 installed) = armStackTop ∧
    read_err (run 20 bare) = .None ∧ read_pc (run 20 bare) = 0x100 ∧
    read_gpr 64 0 (run 20 bare) = 0 ∧ read_err (run 21 bare) ≠ .None := by
  refine ⟨rfl,?_⟩
  decide +kernel

theorem tooth_bare_no_result (n : Nat) :
    ¬(read_err (run n bare) = .None ∧ read_gpr 64 0 (run n bare) = 42) := by
  rintro ⟨ok,val⟩
  by_cases small : n ≤ 20
  · have early : ((List.range 21).all fun i => read_gpr 64 0 (run i bare) != 42) = true := by
      decide +kernel
    have ne := List.all_eq_true.mp early n (List.mem_range.mpr (by omega))
    exact (bne_iff_ne.mp ne) val
  · have err : read_err (run 21 bare) ≠ .None := word_entry.2.2.2.2.2.2.2.2
    exact stuck err (by omega : 21 ≤ n) ok

end Sinter.Assurance.Examples
