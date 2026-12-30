/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.EmitCorrect
import Sinter.Cert.AtomicIsa
import Sinter.Cert.X86Moves
import Sinter.Cert.CfgMoves
import Sinter.Cert.ArmMoves

/-! Process-level execution. The x86 environment is quiescent between instructions.
    Oracle answers *inside* each instruction are unrestricted. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Cert.IsaSimulation
open Sinter.Ir Sinter.Backend

/-- No execution oracle or layout hypothesis. The fragment is a predicate on
    source syntax, and the frame bound ensures encodable stack addresses. -/
theorem arm64_of_emission {m : SinterModule} {code : ByteArray} {w : Arm64.Arm64ModWitness}
    (emitted : Arm64.emitModuleArm64 m = some (code,w))
    (fragment : checkIsaSimFragment m = true)
    (frame : Arm64.frameBytes w.funcs[0]!.alloc.numSpills w.funcs[0]!.alloc.numSpill128 ≤ 4080)
    {args : List UInt64} {arenas : Array ArenaView} {fuel : Nat} {rv : UInt64}
    {after : Array ArenaView} {snaps : List ObserveSnap}
    (eval : evalModule fuel m args arenas = some (.returned rv after snaps)) :
    ∃ n, let s := run n (armCallEntry code w.funcs[0]!.entryOff args)
      read_err s = .None ∧ read_gpr 64 0 s = rv.toBitVec ∧
      read_pc s = 0x100#64 ∧ read_gpr 64 31 s = armStackTop := by
  simp only [arm_run]
  exact Compositional.simulates_straightline_func_arm64 _ _ _ _ _ _ _ _ _
    (Arm64.emitModuleArm64_sound emitted) fragment frame eval

namespace ArmLimit

def fetchAdd : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "fetch_add" 2 .i64
      #[.i64,.i64,.tok,.i64,.tok] #[⟨0,2,0,2,2⟩]
      #[.atomicRmw64 .add64 3 4 .acqRel 0 0 1 2 0,.ret .i64 3 4]
      #[0,1]], entryFunc := 0 }

def zeros : ArenaView :=
  ⟨0x8000, 15, 16, ⟨Array.replicate 32 0⟩⟩

def image : ByteArray := ((Arm64.emitModuleArm64 fetchAdd).map Prod.fst).getD ByteArray.empty

/-- X0 points to the arena descriptor. Its first two words are base and mask.
    The arena, descriptor, code, and stack do not overlap. -/
def entry : ArmState :=
  write_mem_bytes 8 0x4008 15 <| write_mem_bytes 8 0x4000 0x8000 <|
  write_gpr 64 0 0x4000 (armCallEntry image 0 [0,3])

theorem emitted : ∃ w, Arm64.emitModuleArm64 fetchAdd = some (image,w) ∧
    checkNativeModuleArm64 fetchAdd image w = true := by
  have ok : (Arm64.emitModuleArm64 fetchAdd).isSome = true := by decide +kernel
  unfold image
  cases h : Arm64.emitModuleArm64 fetchAdd with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨b,w⟩ := pair
    exact ⟨w,rfl,Arm64.emitModuleArm64_sound h⟩

theorem source_returns :
    zeros.wf = true ∧
    evalModule 8 fetchAdd [0,3] #[zeros] =
      some (.returned 0 #[zeros.writeMasked .w64 0 0 3] []) ∧
    (zeros.writeMasked .w64 0 0 3).readMasked .w64 true 0 0 = 3 := by
  exact ⟨rfl,rfl,rfl⟩

theorem at_exclusive :
    let s := run 17 entry
    read_err s = .None ∧ read_pc s = 68 ∧ read_gpr 64 13 s = 0x8000 ∧
    read_gpr 64 14 s = 3 ∧ read_mem_bytes 8 0x8000 s = 0 ∧
    fetch_inst (read_pc s) s = some (Arm64.exclusiveLoad .acqRel).toBitVec := by
  dsimp only
  decide +kernel

theorem no_return (n : Nat) :
    ¬(read_err (run n entry) = .None ∧ read_pc (run n entry) = 0x100) := by
  rintro ⟨ok,pc⟩
  by_cases small : n ≤ 17
  · have early : ((List.range 18).all fun i => read_pc (run i entry) != 0x100) = true := by
      decide +kernel
    have ne := List.all_eq_true.mp early n (List.mem_range.mpr (by omega))
    simp [pc] at ne
  · obtain ⟨valid,_,_,_,_,fetch⟩ := at_exclusive
    rw [show n = 17 + (n - 18 + 1) by omega, run_plus] at ok
    exact (Arm64.exclusive_load_stuck _ .acqRel valid fetch (n - 18)).1 ok

end ArmLimit

namespace X86
open ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Step Trjitt.Emit.X64Encoder

/-- A locked RMW is one transition of the *process*. The operation may
    fault on an inaccessible or split operand, hence the explicit bounds. -/
private theorem locked {s : State} {P : State → Prop} {bs : List UInt8}
    {tail : Nat → Option ZellicX86.Byte} {i : Decode.Inst}
    (tf : s.cpu.rflags.tf = false)
    (fetch : fetchByte prof.feat s = X64.fetchStream bs tail)
    (dec : Decode.decode prof.feat (X64.fetchStream bs tail) = .ok i)
    (effect : ReqAll (fun r => ∃ u, r = .ok .next u ∧ P u)
      ((exec prof i).run prof.feat prof.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add i.len, rflags := { c.rflags with rf := false } })))
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, (step prof s).runStream o k = (.running u none,t) ∧ P u := by
  rw [quiet_step quiet]
  have all : ReqAll (fun r => ∃ u, r = .running u none ∧ P u) (instruction prof s) := by
    unfold instruction
    simp only [tf, Bool.false_eq_true, ↓reduceIte, fetch, dec]
    change ReqAll _ (Req.bind _ _)
    apply effect.bind
    rintro _ ⟨u,rfl,hu⟩
    exact .pure ⟨u,rfl,hu⟩
  obtain ⟨u,hu,h⟩ := all.runStream o (k+1)
  exact ⟨u,_,Prod.ext hu rfl,h⟩

def old (s : State) := word s.proc.mm.mem s.cpu.gpr.rdx

theorem lock_xadd {s : State} {tail : Nat → Option ZellicX86.Byte}
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.rdx .write)
    (line : s.cpu.gpr.rdx.toNat % 64 + 8 ≤ 64)
    (fetch : fetchByte prof.feat s = X64.fetchStream X64.lockXadd.view tail)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, (step prof s).runStream o k = (.running u none,t) ∧
      u.cpu.rip = s.cpu.rip.add 5 ∧ u.cpu.gpr.rcx = old s ∧
      u.proc.mm.mem = writeBytes s.proc.mm.mem s.cpu.gpr.rdx
        (toBytesLE (old s + s.cpu.gpr.rcx) 8) := by
  obtain ⟨i,dec,len,ex⟩ := X64.step_xadd prof tail
  refine locked tf fetch dec ?_ quiet k
  rw [ex,len]
  dsimp only [readOp,writeOp,memRef,effOffset,Prog.lockedRmw]
  trjitt_x86_req
  have addr : s.cpu.gpr.get ⟨2,by decide⟩ + 0 * 1#64 + 0#64 = s.cpu.gpr.rdx := by simp; rfl
  rw [addr,Prog.run.eq_def]
  dsimp only
  rw [show (64 / 8 : Nat) = 8 from rfl]
  simp only [Nat.not_lt.mpr line, false_and, ↓reduceIte]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  simp only [State.withMem, setWidth_64_self]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem xchg {s : State} {tail : Nat → Option ZellicX86.Byte}
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.rdx .write)
    (line : s.cpu.gpr.rdx.toNat % 64 + 8 ≤ 64)
    (fetch : fetchByte prof.feat s = X64.fetchStream X64.swapMem.view tail)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, (step prof s).runStream o k = (.running u none,t) ∧
      u.cpu.rip = s.cpu.rip.add 3 ∧ u.cpu.gpr.rcx = old s ∧
      u.proc.mm.mem = writeBytes s.proc.mm.mem s.cpu.gpr.rdx
        (toBytesLE s.cpu.gpr.rcx 8) := by
  obtain ⟨i,dec,len,ex⟩ := X64.step_xchg prof tail
  refine locked tf fetch dec ?_ quiet k
  rw [ex,len]
  dsimp only [readOp,writeOp,memRef,effOffset,Prog.lockedRmw]
  trjitt_x86_req
  have addr : s.cpu.gpr.get ⟨2,by decide⟩ + 0 * 1#64 + 0#64 = s.cpu.gpr.rdx := by simp; rfl
  rw [addr,Prog.run.eq_def]
  dsimp only
  rw [show (64 / 8 : Nat) = 8 from rfl]
  simp only [Nat.not_lt.mpr line, false_and, ↓reduceIte]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  simp only [State.withMem, setWidth_64_self]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem lock_cmpxchg {s : State} {tail : Nat → Option ZellicX86.Byte}
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.rdx .write)
    (line : s.cpu.gpr.rdx.toNat % 64 + 8 ≤ 64)
    (fetch : fetchByte prof.feat s = X64.fetchStream X64.lockCmpxchg.view tail)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, (step prof s).runStream o k = (.running u none,t) ∧
      u.cpu.rip = s.cpu.rip.add 5 ∧ u.cpu.gpr.rax = old s ∧
      u.cpu.rflags.zf = decide (s.cpu.gpr.rax = old s) ∧
      u.cpu.rflags.tf = false ∧ u.cpu.pkru = s.cpu.pkru ∧
      u.proc.mm.mem = writeBytes s.proc.mm.mem s.cpu.gpr.rdx
        (toBytesLE (if old s = s.cpu.gpr.rax then s.cpu.gpr.rcx else old s) 8) := by
  obtain ⟨i,dec,len,ex⟩ := X64.step_cmpxchg prof tail
  refine locked tf fetch dec ?_ quiet k
  rw [ex,len]
  dsimp only [readOp,writeOp,memRef,effOffset,Prog.lockedRmw]
  trjitt_x86_req
  have addr : s.cpu.gpr.get ⟨2,by decide⟩ + 0 * 1#64 + 0#64 = s.cpu.gpr.rdx := by simp; rfl
  rw [addr,Prog.run.eq_def]
  dsimp only
  rw [show (64 / 8 : Nat) = 8 from rfl]
  simp only [Nat.not_lt.mpr line, false_and, ↓reduceIte]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  simp only [State.withMem, setWidth_64_self]
  simp only [show s.cpu.gpr.get ⟨0,by decide⟩ = s.cpu.gpr.rax from rfl,
    show s.cpu.gpr.get ⟨1,by decide⟩ = s.cpu.gpr.rcx from rfl, show ofBytesLE 64 (readBytes s.proc.mm.mem s.cpu.gpr.rdx 8) = old s from rfl]
  by_cases eq : old s = s.cpu.gpr.rax
  · simp only [eq,↓reduceIte]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,?_,tf,rfl,rfl⟩
    simp [Rflags.arith]
  · simp only [eq,↓reduceIte]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,?_,?_,tf,rfl,rfl⟩
    · simp; rfl
    · simp [Rflags.arith, Ne.symm eq]
      intro h
      apply Ne.symm eq
      simpa using BitVec.sub_eq_iff_eq_add.mp h

/-- The short JNE following CMPXCHG retries precisely when the comparison
    failed. The displacement is relative to the end of the two-byte JNE. -/
theorem retry {s : State} (tf : s.cpu.rflags.tf = false) (d : Int8)
    (bytes : BytesAt prof.feat s s.cpu.rip (jcc .ne (.inl d)))
    (can : (s.cpu.rip.add 2 + delta (.inl d)).canonical prof.feat.la57 = true)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, (step prof s).runStream o k = (.running u none,t) ∧
      StateAt s u (if !s.cpu.rflags.zf then s.cpu.rip.add 2 + delta (.inl d)
        else s.cpu.rip.add 2) s.cpu.gpr :=
  process_step (conditional tf .ne (.inl d) bytes can) quiet k

/-- Compose the locked transaction and the back edge. The branch bytes
    must not be in the written word. On failure RAX contains the new
    expected value for the next iteration. -/
theorem cmpxchg_retry {s : State} {tail : Nat → Option ZellicX86.Byte}
    (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.rdx .write)
    (line : s.cpu.gpr.rdx.toNat % 64 + 8 ≤ 64)
    (fetch : fetchByte prof.feat s = X64.fetchStream X64.lockCmpxchg.view tail)
    (d : Int8)
    (jne : BytesAt prof.feat s (s.cpu.rip.add 5) (jcc .ne (.inl d)))
    (can : (s.cpu.rip.add 7 + delta (.inl d)).canonical prof.feat.la57 = true)
    (priv : Private s.proc.mm.mem)
    (sep : ∀ j : Nat, j < 2 → ∀ i : Nat, i < 8 →
      (s.cpu.rip.add 5).add j ≠ Addr.add s.cpu.gpr.rdx i)
    {o : Oracle} (quiet : Quiet prof o) (k : Nat) :
    ∃ u t, ZellicX86.run prof o 2 s k = (.running u,[],t) ∧
      u.cpu.rip = (if s.cpu.gpr.rax = old s then s.cpu.rip.add 7
        else s.cpu.rip.add 7 + delta (.inl d)) ∧
      u.cpu.gpr.rax = old s ∧
      u.proc.mm.mem = writeBytes s.proc.mm.mem s.cpu.gpr.rdx
        (toBytesLE (if old s = s.cpu.gpr.rax then s.cpu.gpr.rcx else old s) 8) := by
  obtain ⟨v,j,first,pc,rax,zf,tf',pk,mw⟩ := lock_cmpxchg tf ac perm line fetch quiet k
  have bytes : BytesAt prof.feat v v.cpu.rip (jcc .ne (.inl d)) := by
    intro i hi
    rw [pc,mw,pk,writeCheck priv,untouched priv _ _ _ (fun l hl =>
      sep i hi l (by simpa [toBytesLE] using hl))]
    exact jne i hi
  obtain ⟨u,t,second,atEnd⟩ := retry tf' d bytes
    (by rw [pc,addr_add_add]; exact can) quiet j
  refine ⟨u,t,?_,?_,by rw [atEnd.gprs_eq,rax],by rw [atEnd.proc_eq,mw]⟩
  · simp only [ZellicX86.run,first,second]; rfl
  · rw [atEnd.rip_eq,pc,zf,addr_add_add]
    by_cases eq : s.cpu.gpr.rax = old s <;> simp [eq]

end X86

namespace Control
open Trjitt.Tactics.LnsymSim

/-- The encoder truncates to imm26. For any aligned target within reach,
    sign extension and scaling recover the exact signed byte delta. -/
private theorem offset (d : Int) (aligned : d % 4 = 0)
    (range : -134217728 ≤ d ∧ d < 134217728) :
    (((Int32.ofInt (d / 4)).toBitVec.setWidth 26 ++ 0#2).signExtend 64) =
      BitVec.ofInt 64 d := by
  have eq : ((Int32.ofInt (d / 4)).toBitVec.setWidth 26 ++ 0#2) =
      BitVec.ofInt 28 d := by
    apply BitVec.eq_of_toNat_eq
    rw [Int32.toBitVec_ofInt,BitVec.toNat_append,BitVec.toNat_setWidth,BitVec.toNat_ofInt,
      BitVec.toNat_ofInt,Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat,Nat.zero_mod,Nat.or_zero]
    omega
  rw [eq]
  change BitVec.ofInt 64 (BitVec.ofInt 28 d).toInt = _
  rw [BitVec.toInt_ofInt_eq_self (by decide : 0 < 28) (by omega) (by omega)]

private theorem decode (link : Bool) (d : Int) :
    decode_raw_inst (if link then Arm64.encBl d else Arm64.encB d).toBitVec =
      some (.BR (.Uncond_branch_imm {
        op := if link then 1 else 0
        imm26 := (Int32.ofInt (d / 4)).toBitVec.setWidth 26})) := by
  have mask (i : Int32) : (i.toUInt32 &&& 0x03ffffff).toBitVec =
      (i.toBitVec.setWidth 26).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    change (i.toBitVec &&& 0x03ffffff#32).toNat = _
    rw [BitVec.toNat_and,show (0x03ffffff#32).toNat = 2^26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
    omega
  cases link <;> simp only [Arm64.encBl,Arm64.encB,UInt32.toBitVec_or,mask,
    Bool.false_eq_true,↓reduceIte,show (0x14000000 : UInt32).toBitVec = 0x14000000#32 from rfl,
    show (0x94000000 : UInt32).toBitVec = 0x94000000#32 from rfl] <;>
    generalize (Int32.ofInt (d / 4)).toBitVec.setWidth 26 = i <;> trjitt_lnsym_decode
  all_goals
    have hi : (BitVec.extractLsb' 25 4 (BitVec.setWidth 32 i)).toNat ≤ 1 := by
      simp only [BitVec.extractLsb',BitVec.toNat_ofNat,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow]
      have := i.isLt
      omega
    have bit : BitVec.extractLsb' 25 4 (BitVec.setWidth 32 i) = 0#4 ∨
        BitVec.extractLsb' 25 4 (BitVec.setWidth 32 i) = 1#4 := by
      simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat]; omega
    rcases bit with h|h <;> rw [h] <;> rfl

/-- Emitted B/BL. BL installs the return PC, B leaves the caller's
    link untouched. Applies to forward and backward transfers. -/
theorem branch (s : ArmState) (link : Bool) (d : Int) (ok : read_err s = .None)
    (fetch : fetch_inst (read_pc s) s =
      some (if link then Arm64.encBl d else Arm64.encB d).toBitVec)
    (aligned : d % 4 = 0) (range : -134217728 ≤ d ∧ d < 134217728) :
    stepi s = write_pc (read_pc s + BitVec.ofInt 64 d)
      (if link then write_gpr 64 30 (read_pc s + 4#64) s else s) := by
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ ok rfl fetch (decode link d),
    ← offset d aligned range]
  cases link <;> rfl

open Compositional

set_option maxHeartbeats 300000 in
/-- A non-fallthrough scalar edge makes the parallel substitution before
    branching. The signed offset is measured after the last move. -/
theorem arm_edge {p : AllocPlan} {fb pc : Nat} {s : ArmState}
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (xs ys : List VReg) (arity : xs.length = ys.length)
    (distinct : (ys.map p.locOf).Nodup) (src : ∀ a ∈ xs, p.locOf a ≠ .erased)
    (frame : ArmMoves.Frame p fb s pc s)
    (moves : ArmBytesAt s pc (Arm64.emitParallelMoves p p xs ys).view)
    (d : Int) (aligned : d % 4 = 0) (range : -134217728 ≤ d ∧ d < 134217728)
    (fetch : fetch_inst (BitVec.ofNat 64 (pc + (Arm64.emitParallelMoves p p xs ys).view.length)) s =
      some (Arm64.encB d).toBitVec) :
    ∃ n, let u := run n s
      read_err u = .None ∧ read_pc u =
        BitVec.ofNat 64 (pc + (Arm64.emitParallelMoves p p xs ys).view.length) + BitVec.ofInt 64 d ∧
      (∀ z ∈ xs.zip ys, p.locOf z.2 ≠ .erased →
        locValArm64 p u z.2 = locValArm64 p s z.1) ∧
      (∀ v, p.locOf v ∉ ys.map p.locOf → locValArm64 p u v = locValArm64 p s v) := by
  obtain ⟨n,h,sub,rest⟩ := ArmMoves.parallel bound small xs ys arity distinct src frame moves
  have jump := branch (run n s) false d h.ok (by
    unfold fetch_inst
    rw [h.pos,h.prog]
    simpa only [fetch_inst,Bool.false_eq_true,↓reduceIte] using fetch) aligned range
  refine ⟨n+1,?_⟩
  rw [run_plus]
  dsimp only
  rw [show run 1 (run n s) = stepi (run n s) from rfl,jump]
  have unchanged (a) (t : ArmState) (v) :
      locValArm64 p (write_pc a t) v = locValArm64 p t v := by
    unfold locValArm64
    cases p.locOf v <;> simp [state_simp_rules, minimal_theory]
  simp only [Bool.false_eq_true,↓reduceIte,unchanged]
  refine ⟨?_,?_,sub,rest⟩
  · simpa [state_simp_rules, minimal_theory] using h.ok
  · simpa [state_simp_rules, minimal_theory] using h.pos

open ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Step

private theorem run_snoc {o : Oracle} {s u t : State} {k j l n : Nat}
    (first : ZellicX86.run prof o n s k = (.running u,[],j))
    (last : (ZellicX86.step prof u).runStream o j = (.running t none,l)) :
    ZellicX86.run prof o (n+1) s k = (.running t,[],l) := by
  induction n generalizing s k with
  | zero =>
    simp only [ZellicX86.run,Prod.mk.injEq,Status.running.injEq,true_and] at first
    obtain ⟨rfl,rfl⟩ := first
    simp only [ZellicX86.run,last]; rfl
  | succ n ih =>
    rw [ZellicX86.run] at first ⊢
    split at first <;> try cases first
    next v e j' _ =>
      cases e <;> cases he : ZellicX86.run prof o n v j' with
      | mk a pair =>
        obtain ⟨events,k'⟩ := pair
        simp [he] at first
        all_goals
          obtain ⟨rfl,rfl,rfl⟩ := first
          simp [ih he]

/-- The short or near jump consumes the suffix proved executable by the
    move theorem. It preserves the resulting register and spill values. -/
theorem x86_edge {p : AllocPlan} {s : State} {xs ys : List VReg}
    (edge : X86Moves.Edge p xs ys) (d : Rel)
    (loaded : X86Moves.Stream p.numSpills s
      (X86Moves.view (X64.emitParallelMoves p p xs ys) ++ jmp d))
    (can : (((s.cpu.rip.add (X86Moves.view (X64.emitParallelMoves p p xs ys)).length).add
      (jmp d).length) + delta d).canonical prof.feat.la57 = true)
    {o : Oracle} (quiet : X86.Quiet prof o) (k : Nat) :
    ∃ steps t j, ZellicX86.run prof o steps s k = (.running t,[],j) ∧
      t.cpu.rip = (s.cpu.rip.add (X86Moves.view (X64.emitParallelMoves p p xs ys)).length).add
        (jmp d).length + delta d ∧
      (∀ z ∈ xs.zip ys, X86Moves.read t (X86Moves.loc (p.locOf z.2)) =
        X86Moves.read s (X86Moves.loc (p.locOf z.1))) ∧
      (∀ l, X86Moves.fits p.numSpills l → l ∉ ys.map p.locOf →
        X86Moves.read t (X86Moves.loc l) = X86Moves.read s (X86Moves.loc l)) := by
  obtain ⟨n,u,j,run,h,sub,rest⟩ := X86Moves.parallel edge loaded quiet k
  obtain ⟨t,l,step,post⟩ := X86.process_step
    (Cfg.X.branch h.stream.frame.tf d h.stream.code (by rw [h.pc]; exact can)) quiet j
  have eq : X86Moves.read t = X86Moves.read u := by
    funext a
    cases a <;> simp [X86Moves.read,post.proc_eq,post.gprs_eq]
  exact ⟨n+1,t,l,run_snoc run step,by rw [post.rip_eq,h.pc],by rw [eq]; exact sub,
    by rw [eq]; exact rest⟩

end Control

end Sinter.Cert.IsaSimulation
