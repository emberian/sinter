/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Splice.Contract
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.SbpfEncode
import Trjitt.SvmSyscalls

/-!
# Zero-GC Contract Compiler & Inlined Parametric Splice Weaver to `sBPFv3` (`Sinter.Splice.SbpfBackend`)

Builds directly on `Trjitt.Sbpf` (`Version.v3`), `Trjitt.SbpfSem`, `Trjitt.SbpfEncode`, and
`Trjitt.SvmSyscalls` (zero duplicate sBPF decoders or encoders):

1. **Parametric `SbpfSplice` Contract & Forward Instruction-Level Auditor (`auditSpliceInsnsLoop`)**:
   - Tracks intact slice-base pointers (`intactSliceRegs`) forward across every emitted
     `Trjitt.Sbpf.Insn` in `sp.emitBody binding`, mechanically verifying:
     * **Register write confinement:** every written register lies in
       `binding.outRegs ++ binding.scratchRegs ++ sp.fixedClobbers`, is `< 9` (never clobbering
       pinned arena base `r9` or read-only frame pointer `r10`), and is disjoint from all
       `liveCallerRegs`.
     * **Spatial memory store & load confinement:** every `.stx`/`.stImm` targets an intact
       declared **mutable** slice base register within `[0, sliceParam.byteLen)`, and every `.ldx`
       reads within `[0, sliceParam.byteLen)` from an intact slice base register (allowing a
       `.consumablePtr` read-only slice base pointer to be reused as a scratch register *after*
       its loads complete!).
2. **Universal Frame & Weave Soundness (`auditSpliceInsnsLoop_frame_sound`, `checkSpliceWeave_sound`)**:
   - Proves over `Trjitt.Sbpf.stepInsn` / `ExecSteps` that any woven
     splice accepted by `checkSpliceWeave`, `checkSliceCallSite`, and `FactCtx.checkPreconds`
     refines its pure `pureSpec`, preserves **every** live caller register `r ∈ liveCallerRegs`,
     pinned `r9`, frame pointer `r10`, all caller stack-frame spill slots (`st'.mem.stack = st.mem.stack`),
     and all heap bytes outside declared mutable slice intervals, and advances `FactCtx` within its
     certified CU & stack budget!
3. **Zero-GC Contract Language (`ContractStm`) + Syscall-Aware Register Allocator + Inlined Weaver**:
   - Compiles typed high-level contract statements (with first-class inline `spliceCall` nodes!) to
     standalone `sBPFv3` bytecode verified by `Trjitt.Sbpf.verifyProgramWithConfig .v3`, with static
     `(cuBound, stackBytes ≤ 4096)` budget enforcement and pure target-independent evaluation
     (`evalContractPure`).
-/

set_option autoImplicit false

namespace Sinter.Splice

open Trjitt.Sbpf
open Trjitt.SvmSyscalls

/-! ## 1. Canonical Solana `sBPFv3` Virtual Memory Constants & Compositional `ExecSteps` -/

abbrev VADDR_RODATA_V3  : UInt64 := 0x000000000
abbrev VADDR_TEXT_V3    : UInt64 := 0x100000000
abbrev VADDR_STACK_V3   : UInt64 := 0x200000000
abbrev VADDR_FP_ENTRY   : UInt64 := 0x200001000
abbrev VADDR_HEAP_V3    : UInt64 := 0x300000000
abbrev VADDR_INPUT_V3   : UInt64 := 0x400000000

/-- Compositional `k`-step continuing transition relation over `Trjitt.Sbpf.stepInsn`. -/
inductive ExecSteps (prog : VerifiedProgram) (sys : SyscallHandler) :
    Nat → VmState → VmState → Prop where
  | zero (st : VmState) : ExecSteps prog sys 0 st st
  | step {k : Nat} {s0 s1 s2 : VmState} :
      stepInsn prog sys s0 = .cont s1 →
      ExecSteps prog sys k s1 s2 →
      ExecSteps prog sys (k + 1) s0 s2

namespace ExecSteps

theorem single {prog : VerifiedProgram} {sys : SyscallHandler} {s0 s1 : VmState}
    (h : stepInsn prog sys s0 = .cont s1) :
    ExecSteps prog sys 1 s0 s1 :=
  .step h (.zero s1)

theorem trans {prog : VerifiedProgram} {sys : SyscallHandler}
    {k1 k2 : Nat} {s0 s1 s2 : VmState}
    (h1 : ExecSteps prog sys k1 s0 s1) (h2 : ExecSteps prog sys k2 s1 s2) :
    ExecSteps prog sys (k1 + k2) s0 s2 := by
  induction h1 with
  | zero _ => simpa using h2
  | @step k _ _ _ hstep _ ih =>
    rw [Nat.add_right_comm k 1 k2]
    exact .step hstep (ih h2)

theorem prepend_runFuel {prog : VerifiedProgram} {sys : SyscallHandler}
    {k rem : Nat} {s0 s1 : VmState} {out : StepOutcome}
    (hsteps : ExecSteps prog sys k s0 s1)
    (hrun : runFuel prog sys rem s1 = out) :
    runFuel prog sys (k + rem) s0 = out := by
  induction hsteps with
  | zero _ => simpa using hrun
  | @step k' _ _ _ hstep _ ih =>
    have hsucc : (k' + 1) + rem = (k' + rem) + 1 := by omega
    rw [hsucc, runFuel, hstep]
    exact ih hrun

end ExecSteps

/-- Expand one `Trjitt.Sbpf.Insn` into 1 (or 2 for `lddw`) `Option Insn` slots. -/
def insnToSlots (i : Insn) : List (Option Insn) :=
  match i with
  | .lddw d v => [some (.lddw d v), none]
  | other     => [some other]

def insnsToSlots (is : List Insn) : List (Option Insn) :=
  is.flatMap insnToSlots

theorem insnsToSlots_append (a b : List Insn) :
    insnsToSlots (a ++ b) = insnsToSlots a ++ insnsToSlots b := by
  unfold insnsToSlots
  exact List.flatMap_append

theorem insnToSlots_length (i : Insn) : (insnToSlots i).length = i.slots := by
  cases i <;> rfl

/-- Position-independent slot embedding predicate: `slots` sits inside `prog.insns` starting at `pcBase`. -/
def SlotsEmbeddedAt (prog : VerifiedProgram) (pcBase : Nat) (slots : List (Option Insn)) : Prop :=
  prog.version = .v3 ∧
  prog.cfg.enableStackFrameGaps = false ∧
  pcBase + slots.length ≤ prog.numSlots ∧
  ∀ k (hk : k < slots.length), prog.insns[pcBase + k]? = some slots[k]

theorem slotsEmbeddedAt_append {prog : VerifiedProgram} {pcBase : Nat}
    {s1 s2 : List (Option Insn)}
    (h : SlotsEmbeddedAt prog pcBase (s1 ++ s2)) :
    SlotsEmbeddedAt prog pcBase s1 ∧ SlotsEmbeddedAt prog (pcBase + s1.length) s2 := by
  obtain ⟨hv, hg, hbnd, hget⟩ := h
  rw [List.length_append] at hbnd
  refine ⟨⟨hv, hg, by omega, ?_⟩, ⟨hv, hg, by omega, ?_⟩⟩
  · intro k hk
    have hk12 : k < (s1 ++ s2).length := by rw [List.length_append]; omega
    rw [hget k hk12, List.getElem_append_left hk]
  · intro k hk
    have hk12 : s1.length + k < (s1 ++ s2).length := by rw [List.length_append]; omega
    have hidx : pcBase + s1.length + k = pcBase + (s1.length + k) := by omega
    rw [hidx, hget (s1.length + k) hk12, List.getElem_append_right (Nat.le_add_right _ _)]
    simp

theorem slotsEmbeddedAt_cons_single {prog : VerifiedProgram} {pcBase : Nat}
    {i : Insn} {rest : List (Option Insn)}
    (h : SlotsEmbeddedAt prog pcBase (some i :: rest)) :
    prog.version = .v3 ∧
    prog.cfg.enableStackFrameGaps = false ∧
    pcBase < prog.numSlots ∧
    prog.insns[pcBase]! = some i ∧
    SlotsEmbeddedAt prog (pcBase + 1) rest := by
  obtain ⟨hv, hg, hbnd, hget⟩ := h
  simp only [List.length_cons] at hbnd
  have h0 := hget 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at h0
  obtain ⟨hInSz, hVal0⟩ := Array.getElem?_eq_some_iff.mp h0
  have hBang : prog.insns[pcBase]! = some i := by
    rw [getElem!_pos prog.insns pcBase hInSz, hVal0]
  refine ⟨hv, hg, by omega, hBang, ⟨hv, hg, by omega, ?_⟩⟩
  intro k hk
  have hk1 : k + 1 < (some i :: rest).length := by simp; omega
  have hidx : pcBase + 1 + k = pcBase + (k + 1) := by omega
  rw [hidx, hget (k + 1) hk1]
  rfl

/-! ## 2. Well-Formed Solana Guest Memory (`HeapMemWf`) & Direct Heap/Stack Lemmas -/

/-- Well-formedness of 4-region `sBPFv3` guest memory with writable heap at `0x3_0000_0000`
    and writable stack at `0x2_0000_0000`. -/
structure HeapMemWf (m : GuestMem) : Prop where
  stackVaddr  : m.stack.vaddr = VADDR_STACK_V3
  stackWrite  : m.stack.writable = true
  stackMin    : SOLANA_MAX_FRAME_BYTES ≤ m.stack.data.size
  stackMax    : m.stack.data.size ≤ 64 * SOLANA_MAX_FRAME_BYTES
  heapVaddr   : m.heap.vaddr = VADDR_HEAP_V3
  heapWrite   : m.heap.writable = true
  heapMax     : m.heap.data.size ≤ 0x80000000
  inputAbove  : VADDR_INPUT_V3.toNat ≤ m.input.vaddr.toNat
  rodataBelow : m.rodata.vaddr.toNat + m.rodata.data.size ≤ VADDR_STACK_V3.toNat

theorem heapMemWf_of_memLayoutEq {m1 m2 : GuestMem} (hm1 : HeapMemWf m1)
    (hlay : MemLayoutEq m1 m2) : HeapMemWf m2 := by
  unfold MemLayoutEq at hlay
  rcases hlay with ⟨sv, ss, sw, iv, _, _, hv, hs, hw, rv, rs, _⟩
  exact {
    stackVaddr  := sv.symm.trans hm1.stackVaddr
    stackWrite  := sw.symm.trans hm1.stackWrite
    stackMin    := ss ▸ hm1.stackMin
    stackMax    := ss ▸ hm1.stackMax
    heapVaddr   := hv.symm.trans hm1.heapVaddr
    heapWrite   := hw.symm.trans hm1.heapWrite
    heapMax     := hs ▸ hm1.heapMax
    inputAbove  := iv ▸ hm1.inputAbove
    rodataBelow := by rw [← rv, ← rs]; exact hm1.rodataBelow }

theorem sextInt64_ofNat_int16 {n : Nat} (hn : n < 32768) :
    Int64.toUInt64 (Int64.ofInt (Int16.ofNat n).toInt) = UInt64.ofNat n := by
  have hi16 : (Int16.ofNat n).toInt = (n : Int) := by
    change (BitVec.ofNat 16 n).toInt = (n : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt16 : (BitVec.ofNat 16 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 16)]
    rw [hlt16]
    have h2 : 2 * n < 2 ^ 16 := by omega
    simp [h2]
  rw [hi16]
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n
  exact BitVec.ofInt_natCast 64 n

theorem sextInt64_nonneg_int16 {off : Int16} (hnn : 0 ≤ off.toInt) :
    Int64.toUInt64 (Int64.ofInt off.toInt) = UInt64.ofNat off.toInt.toNat := by
  have hcast : (off.toInt.toNat : Int) = off.toInt := Int.toNat_of_nonneg hnn
  rw [← hcast]
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (off.toInt.toNat : Int) = BitVec.ofNat 64 off.toInt.toNat
  exact BitVec.ofInt_natCast 64 off.toInt.toNat

theorem heap_addr_toNat {off : Nat} (hoff : off ≤ 0x80000000) :
    (VADDR_HEAP_V3 + UInt64.ofNat off).toNat = 0x300000000 + off := by
  have h1 : VADDR_HEAP_V3.toNat = 0x300000000 := rfl
  have husz : UInt64.size = 18446744073709551616 := rfl
  rw [uint64_add_toNat_of_lt VADDR_HEAP_V3 off (by rw [h1, husz]; omega), h1]

theorem heap_load_word {cfg : AgaveConfig} (hgaps : cfg.enableStackFrameGaps = false)
    {m : GuestMem} (hm : HeapMemWf m) (w : MemWidth) {off : Nat}
    (hbnd : off + w.bytes.toNat ≤ m.heap.data.size) :
    m.loadWithCfg cfg w (VADDR_HEAP_V3 + UInt64.ofNat off) =
      some (readRegionBytes m.heap w off) := by
  have hmax := hm.heapMax
  have hw := memWidth_bytes_pos w
  have haddrNat := heap_addr_toNat (off := off) (by omega)
  have hfrm : SOLANA_MAX_FRAME_BYTES = 4096 := rfl
  unfold GuestMem.loadWithCfg
  simp only [hgaps, Bool.not_false, ↓reduceIte]
  unfold GuestMem.load
  have hmissStack : m.stack.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = none := by
    unfold MemRegion.offsetOf
    have hge : VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.stack.vaddr := by
      change m.stack.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off
      rw [UInt64.le_iff_toNat_le, hm.stackVaddr, haddrNat]
      change 0x200000000 ≤ 0x300000000 + off; omega
    simp only [hge, ↓reduceIte]
    have hsub : ((VADDR_HEAP_V3 + UInt64.ofNat off) - m.stack.vaddr).toNat = 0x100000000 + off := by
      rw [uint64_sub_toNat_of_le hge, haddrNat, hm.stackVaddr]
      change 0x300000000 + off - 0x200000000 = 0x100000000 + off; omega
    have hsm := hm.stackMax
    rw [hfrm] at hsm
    rw [hsub]
    have hnot : ¬ (0x100000000 + off + w.bytes.toNat ≤ m.stack.data.size) := by omega
    simp [hnot]
  have hmissInput : m.input.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = none := by
    unfold MemRegion.offsetOf
    have hnotGe : ¬ (VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.input.vaddr) := by
      change ¬ (m.input.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off)
      rw [UInt64.le_iff_toNat_le, haddrNat]
      have hv : 0x400000000 ≤ m.input.vaddr.toNat := hm.inputAbove
      omega
    simp [hnotGe]
  have hhitHeap : m.heap.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = some off := by
    unfold MemRegion.offsetOf
    have hge : VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.heap.vaddr := by
      change m.heap.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off
      rw [UInt64.le_iff_toNat_le, hm.heapVaddr, haddrNat]
      change 0x300000000 ≤ 0x300000000 + off; omega
    simp only [hge, ↓reduceIte]
    have hsub : ((VADDR_HEAP_V3 + UInt64.ofNat off) - m.heap.vaddr).toNat = off := by
      rw [uint64_sub_toNat_of_le hge, haddrNat, hm.heapVaddr]
      change 0x300000000 + off - 0x300000000 = off; omega
    rw [hsub]; simp [hbnd]
  simp only [hmissStack, hmissInput, hhitHeap, readRegionBytes]
  cases w <;> rfl

theorem heap_load_b4 {cfg : AgaveConfig} (hgaps : cfg.enableStackFrameGaps = false)
    {m : GuestMem} (hm : HeapMemWf m) {off : Nat} (hbnd : off + 4 ≤ m.heap.data.size) :
    m.loadWithCfg cfg .b4 (VADDR_HEAP_V3 + UInt64.ofNat off) =
      some (Trjitt.Sbpf.readU32LE m.heap.data off).toUInt64 :=
  heap_load_word hgaps hm .b4 hbnd

theorem heap_store_word {cfg : AgaveConfig} (hgaps : cfg.enableStackFrameGaps = false)
    {m : GuestMem} (hm : HeapMemWf m) (w : MemWidth) {off : Nat}
    (hbnd : off + w.bytes.toNat ≤ m.heap.data.size) (val : UInt64) :
    let m' : GuestMem := { m with heap := { m.heap with data := writeBytesLE m.heap.data off w val } }
    m.storeWithCfg cfg w (VADDR_HEAP_V3 + UInt64.ofNat off) val = some m' ∧
    HeapMemWf m' := by
  have hmax := hm.heapMax
  have hw := memWidth_bytes_pos w
  have haddrNat := heap_addr_toNat (off := off) (by omega)
  have hfrm : SOLANA_MAX_FRAME_BYTES = 4096 := rfl
  have hmissStack : m.stack.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = none := by
    unfold MemRegion.offsetOf
    have hge : VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.stack.vaddr := by
      change m.stack.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off
      rw [UInt64.le_iff_toNat_le, hm.stackVaddr, haddrNat]
      change 0x200000000 ≤ 0x300000000 + off; omega
    simp only [hge, ↓reduceIte]
    have hsub : ((VADDR_HEAP_V3 + UInt64.ofNat off) - m.stack.vaddr).toNat = 0x100000000 + off := by
      rw [uint64_sub_toNat_of_le hge, haddrNat, hm.stackVaddr]
      change 0x300000000 + off - 0x200000000 = 0x100000000 + off; omega
    have hsm := hm.stackMax
    rw [hfrm] at hsm
    rw [hsub]
    have hnot : ¬ (0x100000000 + off + w.bytes.toNat ≤ m.stack.data.size) := by omega
    simp [hnot]
  have hmissInput : m.input.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = none := by
    unfold MemRegion.offsetOf
    have hnotGe : ¬ (VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.input.vaddr) := by
      change ¬ (m.input.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off)
      rw [UInt64.le_iff_toNat_le, haddrNat]
      have hv : 0x400000000 ≤ m.input.vaddr.toNat := hm.inputAbove
      omega
    simp [hnotGe]
  have hhitHeap : m.heap.offsetOf (VADDR_HEAP_V3 + UInt64.ofNat off) w.bytes = some off := by
    unfold MemRegion.offsetOf
    have hge : VADDR_HEAP_V3 + UInt64.ofNat off ≥ m.heap.vaddr := by
      change m.heap.vaddr ≤ VADDR_HEAP_V3 + UInt64.ofNat off
      rw [UInt64.le_iff_toNat_le, hm.heapVaddr, haddrNat]
      change 0x300000000 ≤ 0x300000000 + off; omega
    simp only [hge, ↓reduceIte]
    have hsub : ((VADDR_HEAP_V3 + UInt64.ofNat off) - m.heap.vaddr).toNat = off := by
      rw [uint64_sub_toNat_of_le hge, haddrNat, hm.heapVaddr]
      change 0x300000000 + off - 0x300000000 = off; omega
    rw [hsub]; simp [hbnd]
  refine ⟨?_, ?_⟩
  · unfold GuestMem.storeWithCfg
    simp only [hgaps, Bool.not_false, ↓reduceIte]
    unfold GuestMem.store
    simp [hmissStack, hmissInput, hhitHeap, hm.heapWrite]
  · exact {
      stackVaddr  := hm.stackVaddr
      stackWrite  := hm.stackWrite
      stackMin    := hm.stackMin
      stackMax    := hm.stackMax
      heapVaddr   := hm.heapVaddr
      heapWrite   := hm.heapWrite
      heapMax     := by rw [writeBytesLE_size]; exact hm.heapMax
      inputAbove  := hm.inputAbove
      rodataBelow := hm.rodataBelow }

theorem heap_store_b4 {cfg : AgaveConfig} (hgaps : cfg.enableStackFrameGaps = false)
    {m : GuestMem} (hm : HeapMemWf m) {off : Nat} (hbnd : off + 4 ≤ m.heap.data.size)
    (val : UInt64) :
    let m' : GuestMem := { m with heap := { m.heap with data := writeBytesLE m.heap.data off .b4 val } }
    m.storeWithCfg cfg .b4 (VADDR_HEAP_V3 + UInt64.ofNat off) val = some m' ∧
    HeapMemWf m' :=
  heap_store_word hgaps hm .b4 hbnd val

theorem byteArray_get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.set! i v)[j]! = b.data[j]!
  exact getElem_bang_set_bang_ne b.data i j v hne

theorem byteArray_get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.set! i v)[i]! = v
  exact getElem_bang_set_bang_self b.data i v hi

theorem writeBytesLE_get!_outside (b : ByteArray) (off : Nat) (w : MemWidth) (val : UInt64)
    {idx : Nat} (hout : idx < off ∨ off + w.bytes.toNat ≤ idx) :
    (writeBytesLE b off w val).get! idx = b.get! idx := by
  cases w with
  | b1 =>
    change (b.set! off (val &&& 0xFF).toUInt8).get! idx = b.get! idx
    exact byteArray_get!_set!_ne b off idx _ (by change idx < off ∨ off + 1 ≤ idx at hout; omega)
  | b2 =>
    change ((b.set! off _).set! (off + 1) _).get! idx = b.get! idx
    change idx < off ∨ off + 2 ≤ idx at hout
    rw [byteArray_get!_set!_ne _ (off + 1) idx _ (by omega),
        byteArray_get!_set!_ne _ off idx _ (by omega)]
  | b4 =>
    unfold writeBytesLE
    change idx < off ∨ off + 4 ≤ idx at hout
    rw [byteArray_get!_set!_ne _ (off + 3) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 2) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 1) idx _ (by omega),
        byteArray_get!_set!_ne _ off idx _ (by omega)]
  | b8 =>
    unfold writeBytesLE
    change idx < off ∨ off + 8 ≤ idx at hout
    rw [byteArray_get!_set!_ne _ (off + 7) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 6) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 5) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 4) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 3) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 2) idx _ (by omega),
        byteArray_get!_set!_ne _ (off + 1) idx _ (by omega),
        byteArray_get!_set!_ne _ off idx _ (by omega)]

/-! ## 3. Parametric `SbpfSplice` Contract, Forward Instruction Auditor & `checkSpliceWeave` -/

/-- Parametric `sBPFv3` splice pairing a target-agnostic pure Lean `pureSpec` with a
    register-allocator-parameterized `emitBody` region generator. -/
structure SbpfSplice where
  name          : String
  valInputs     : List RegPin := []
  sliceParams   : List SliceParam := []
  valOutputs    : List RegPin := []
  numScratch    : Nat := 0
  fixedClobbers : List Reg := []
  preconds      : List PrecondSpec := []
  postconds     : List PostcondSpec := []
  bodyCuBound   : Nat
  stackBytes    : Nat := 0
  allowsSyscall : Bool := false
  /-- Target-independent pure specification `(valArgs, arenaBytes, sliceOffsets) → Option (outVals, arenaBytes')`. -/
  pureSpec      : List UInt64 → ByteArray → List Nat → Option (List UInt64 × ByteArray)
  /-- Parametric `sBPFv3` region generator instantiated with allocator-selected physical registers. -/
  emitBody      : SpliceRegBinding → List Insn

def listNodupU8 : List UInt8 → Bool
  | []      => true
  | r :: rs => !rs.contains r && listNodupU8 rs

def pinsMatch : List RegPin → List UInt8 → Bool
  | [], []           => true
  | p :: ps, r :: rs => p.matchesReg r && pinsMatch ps rs
  | _, _             => false

/-- Validate `binding` against `sp`'s register counts, pins, `< 9` GPR bounds (`r0..r8`, never `r9`
    arena base or `r10` frame pointer), scratch non-aliasing, and `.consumablePtr` rules. -/
def checkBindingWf (sp : SbpfSplice) (sliceArgs : List SliceRef) (binding : SpliceRegBinding) : Bool :=
  let nSlices := sp.sliceParams.length
  decide (sliceArgs.length = nSlices) &&
  decide (binding.inRegs.length = sp.valInputs.length) &&
  decide (binding.sliceRegs.length = nSlices) &&
  decide (binding.outRegs.length = sp.valOutputs.length) &&
  decide (binding.scratchRegs.length = sp.numScratch) &&
  pinsMatch sp.valInputs binding.inRegs &&
  pinsMatch (sp.sliceParams.map (·.ptrPin)) binding.sliceRegs &&
  pinsMatch sp.valOutputs binding.outRegs &&
  listNodupU8 binding.inRegs &&
  listNodupU8 binding.outRegs &&
  listNodupU8 binding.scratchRegs &&
  binding.inRegs.all (· < 9) &&
  binding.sliceRegs.all (· < 9) &&
  binding.outRegs.all (· < 9) &&
  binding.scratchRegs.all (· < 9) &&
  sp.fixedClobbers.all (· < 9) &&
  -- Two slice parameters may share a physical base register ONLY when passed the exact same `SliceRef`!
  ((List.range nSlices).all fun i =>
    (List.range nSlices).all fun j =>
      !(binding.sliceRegs[i]! == binding.sliceRegs[j]!) || (sliceArgs[i]! == sliceArgs[j]!)) &&
  -- Scratch registers are disjoint from `inRegs`, and disjoint from `sliceRegs[k]` except when
  -- `sliceParams[k]` explicitly opts into `consumablePtr = true` on a non-aliased `.refSlice`!
  (binding.scratchRegs.all fun s =>
    !binding.inRegs.contains s &&
    (List.range nSlices).all fun k =>
      if binding.sliceRegs[k]! == s then
        let pk := sp.sliceParams[k]!
        pk.consumablePtr && (pk.mode == .refSlice) &&
        (List.range nSlices).all fun m => decide (m = k) || !(binding.sliceRegs[m]! == s)
      else true)

@[inline] def dropIntactReg (r : Reg) (xs : List (Nat × Reg)) : List (Nat × Reg) :=
  xs.filter fun (_, reg) => reg != r

def validAuditedStore (sp : SbpfSplice) (intact : List (Nat × Reg))
    (w : MemWidth) (baseReg : Reg) (off : Int16) : Bool :=
  intact.any fun (k, r) =>
    r == baseReg &&
    decide (k < sp.sliceParams.length) &&
    let pk := sp.sliceParams[k]!
    pk.mode.isMutable &&
    decide (0 ≤ off.toInt) &&
    decide (off.toInt + (w.bytes.toNat : Int) ≤ (pk.byteLen : Int))

def validAuditedLoad (sp : SbpfSplice) (intact : List (Nat × Reg))
    (w : MemWidth) (baseReg : Reg) (off : Int16) : Bool :=
  intact.any fun (k, r) =>
    r == baseReg &&
    decide (k < sp.sliceParams.length) &&
    let pk := sp.sliceParams[k]!
    decide (0 ≤ off.toInt) &&
    decide (off.toInt + (w.bytes.toNat : Int) ≤ (pk.byteLen : Int))

/-- Forward instruction-level auditor verifying register-write confinement and slice-footprint
    bounds across every emitted `Insn` while tracking `intactSliceRegs : List (Nat × Reg)`! -/
def auditSpliceInsnsLoop (sp : SbpfSplice) (bodyWritable : List Reg) :
    List (Nat × Reg) → List Insn → Bool
  | _, [] => true
  | intact, insn :: rest =>
    match insn with
    | .alu64Imm op dst imm =>
      dst < 9 && bodyWritable.contains dst &&
      (match op with
       | .div | .mod => imm != 0
       | .lsh | .rsh | .arsh => decide (0 ≤ imm.toInt ∧ imm.toInt < 64)
       | .neg => imm == 0
       | .uhmul | .shmul | .sdiv | .smod | .hor64 => false
       | _ => true) &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .alu64Reg op dst src =>
      dst < 9 && src < 10 && bodyWritable.contains dst &&
      (match op with
       | .neg | .hor64 | .uhmul | .shmul | .sdiv | .smod => false
       | _ => true) &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .alu32Imm op dst imm =>
      dst < 9 && bodyWritable.contains dst &&
      (match op with
       | .div | .mod => imm != 0
       | .lsh | .rsh | .arsh => decide (0 ≤ imm.toInt ∧ imm.toInt < 32)
       | .neg => imm == 0
       | .uhmul | .shmul | .sdiv | .smod | .hor64 => false
       | _ => true) &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .alu32Reg op dst src =>
      dst < 9 && src < 10 && bodyWritable.contains dst &&
      (match op with
       | .neg | .hor64 | .uhmul | .shmul | .sdiv | .smod => false
       | _ => true) &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .endian _ dst =>
      dst < 9 && bodyWritable.contains dst &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .ldx w dst baseReg off =>
      dst < 9 && baseReg < 10 && bodyWritable.contains dst &&
      validAuditedLoad sp intact w baseReg off &&
      auditSpliceInsnsLoop sp bodyWritable (dropIntactReg dst intact) rest
    | .stx w baseReg srcReg off =>
      baseReg < 10 && srcReg < 10 &&
      validAuditedStore sp intact w baseReg off &&
      auditSpliceInsnsLoop sp bodyWritable intact rest
    | .stImm w baseReg off _ =>
      baseReg < 10 &&
      validAuditedStore sp intact w baseReg off &&
      auditSpliceInsnsLoop sp bodyWritable intact rest
    | .callSyscall _ =>
      sp.allowsSyscall &&
      ([0, 1, 2, 3, 4, 5] : List Reg).all bodyWritable.contains &&
      let intactAfterSys := intact.filter fun (_, reg) => 6 ≤ reg
      auditSpliceInsnsLoop sp bodyWritable intactAfterSys rest
    | .lddw .. | .ja _ | .jcc64Imm .. | .jcc64Reg .. | .jcc32Imm .. | .jcc32Reg ..
    | .callImm _ | .callReg _ | .exit =>
      false

/-- Total splice-weave validator checking `checkBindingWf`, live-caller-register disjointness,
    and instruction-by-instruction register & slice-footprint confinement (`auditSpliceInsnsLoop`). -/
def checkSpliceWeave (sp : SbpfSplice) (sliceArgs : List SliceRef)
    (binding : SpliceRegBinding) (liveCallerRegs : List Reg) : Bool :=
  let bodyWritable : List Reg := binding.outRegs ++ binding.scratchRegs ++ sp.fixedClobbers
  let allWeaveClobbers : List Reg := binding.inRegs ++ binding.sliceRegs ++ bodyWritable
  let initIntact : List (Nat × Reg) :=
    (List.range sp.sliceParams.length).map fun k => (k, binding.sliceRegs[k]!)
  let body := sp.emitBody binding
  checkBindingWf sp sliceArgs binding &&
  decide (sp.stackBytes = 0) &&
  decide ((!sp.allowsSyscall → body.length ≤ sp.bodyCuBound)) &&
  !allWeaveClobbers.contains 9 &&
  !allWeaveClobbers.contains 10 &&
  (liveCallerRegs.all fun r => !allWeaveClobbers.contains r) &&
  auditSpliceInsnsLoop sp bodyWritable initIntact body

theorem auditSpliceInsnsLoop_slots_eq_one {sp : SbpfSplice} {bodyWritable : List Reg} :
    ∀ {intact : List (Nat × Reg)} {body : List Insn},
      auditSpliceInsnsLoop sp bodyWritable intact body = true →
      ∀ i ∈ body, i.slots = 1 := by
  intro intact body
  induction body generalizing intact with
  | nil => intro _ _ hmem; nomatch hmem
  | cons insn rest ih =>
    intro haudit i hmem
    cases insn <;> simp only [auditSpliceInsnsLoop, Bool.and_eq_true, Bool.false_eq_true] at haudit
    all_goals
      rcases List.mem_cons.mp hmem with rfl | htl
      · rfl
      · exact ih haudit.2 i htl

theorem auditSpliceInsnsLoop_prefix {sp : SbpfSplice} {bodyWritable : List Reg} :
    ∀ (xs ys : List Insn) (intact : List (Nat × Reg)),
      auditSpliceInsnsLoop sp bodyWritable intact (xs ++ ys) = true →
      auditSpliceInsnsLoop sp bodyWritable intact xs = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _; rfl
  | cons i rest ih =>
    intro ys intact h
    cases i <;> simp only [List.cons_append, auditSpliceInsnsLoop, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    all_goals exact ⟨h.1, ih ys _ h.2⟩

/-! ## 4. Universal Frame & Refinement Soundness for `checkSpliceWeave` -/

/-- Any continuing step of `solanaBuiltinSyscallHandler` modifies ONLY `r0`, `mem`, `returnData`,
    `returnProgramId`, and `cu`, leaving every register `r ≠ 0` (`r1..r10`) unchanged! -/
theorem solanaBuiltinSyscallHandler_preserves_nonzero_reg
    (scfg : SyscallCfg) (hash : UInt32) (st st' : VmState) (r : Reg) (hr0 : r ≠ 0)
    (hcont : solanaBuiltinSyscallHandler scfg hash st = .cont st') :
    st'.getReg r = st.getReg r := by
  have consume_regs : ∀ {s s1 : VmState} {cost : UInt64},
      consumeCu s cost = some s1 → s1.regs = s.regs := by
    intro s s1 cost h
    unfold consumeCu at h
    split at h
    · nomatch h
    · injection h with hEq; rw [← hEq]
  have set0_ne : ∀ {sBase : VmState} (s : VmState) (v : UInt64),
      s.regs = sBase.regs → (s.setReg 0 v).getReg r = sBase.getReg r := by
    intro sBase s v hregs
    rw [vmState_getReg_setReg_ne s 0 r v hr0]
    unfold VmState.getReg
    rw [hregs]
  have shaFeed_regs : ∀ (cfg : AgaveConfig) (descs : ByteArray) (dOff n idx : Nat)
      (sCur : VmState) (sha : Sha256State) (sEnd : VmState) (shaEnd : Sha256State),
      sha256FeedSlices cfg descs dOff n idx sCur sha = .ok (sEnd, shaEnd) →
      sEnd.regs = sCur.regs := by
    intro cfg descs dOff n
    induction n with
    | zero =>
      intro _ sCur _ sEnd _ h
      unfold sha256FeedSlices at h
      injection h with hp; injection hp with h1 _; rw [← h1]
    | succ k ih =>
      intro idx sCur sha sEnd shaEnd h
      unfold sha256FeedSlices at h
      dsimp only at h
      split at h
      · cases h
      · rename_i stNext hcu
        have hr1 := consume_regs hcu
        split at h
        · exact (ih (idx + 1) stNext sha sEnd shaEnd h).trans hr1
        · split at h
          · cases h
          · exact (ih (idx + 1) stNext _ sEnd shaEnd h).trans hr1
  have hSysWrite : ∀ (s s1 sOut : VmState) (dst : UInt64) (bs : ByteArray) (rv : UInt64),
      s1.regs = s.regs → sysvarWrite scfg s1 dst bs rv = .cont sOut → sOut.getReg r = s.getReg r := by
    intro s s1 sOut dst bs rv hregs hw
    obtain ⟨_, _, rfl⟩ := sysvarWrite_cont hw
    exact set0_ne _ rv hregs
  have hTyped : ∀ (id : ByteArray) (sz n : Nat) (cost : UInt64) (s sOut : VmState),
      typedSysvar scfg id sz n cost s = .cont sOut → sOut.getReg r = s.getReg r := by
    intro id sz n cost s sOut h
    unfold typedSysvar at h
    split at h; · cases h
    rename_i st1 hc
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
  have hSysvar : ∀ (s sOut : VmState),
      handleSysvarSyscall scfg hash s = .cont sOut → sOut.getReg r = s.getReg r := by
    intro s sOut h
    unfold handleSysvarSyscall at h
    split at h; · exact hTyped _ _ _ _ s sOut h
    split at h; · exact hTyped _ _ _ _ s sOut h
    split at h
    · unfold getSysvar at h
      dsimp only at h
      split at h; · cases h
      rename_i st1 hc
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h
      · exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
      · split at h
        · exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
        · exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
    · unfold handlePdaSyscall at h
      dsimp only at h
      split at h
      · split at h; · cases h
        split at h; · cases h
        rename_i st1 hc
        split at h
        · exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
        · exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
      · split at h
        · split at h; · cases h
          rename_i seeds pid _
          cases hfind : pdaFind scfg.crypto seeds pid 0 255 with
          | none =>
            rw [hfind] at h; dsimp only at h
            split at h; · cases h
            rename_i st1 hc
            exact hSysWrite s st1 sOut _ _ _ (consume_regs hc) h
          | some kh =>
            rcases kh with ⟨k, dig⟩
            rw [hfind] at h; dsimp only at h
            split at h; · cases h
            rename_i st1 hc
            split at h; · cases h
            cases hwr : writeGuestSlice scfg.vm st1.mem (s.getReg 4) dig with
            | none => rw [hwr] at h; cases h
            | some m1 =>
              rw [hwr] at h; dsimp only at h
              exact hSysWrite s { st1 with mem := m1 } sOut _ _ _ (by dsimp only; exact consume_regs hc) h
        · cases h
  have hMain : ∀ (s sOut : VmState),
      handleMainnetSyscall scfg hash s = .cont sOut → sOut.getReg r = s.getReg r := by
    intro s sOut h
    unfold handleMainnetSyscall at h
    dsimp only at h
    split at h
    · split at h; · cases h
      rename_i st1 hc
      split at h; · cases h
      injection h with hEq; rw [← hEq]; exact set0_ne st1 0 (consume_regs hc)
    · split at h
      · split at h; · cases h
        rename_i st1 hc1
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        rename_i st2 hc2
        split at h; · cases h
        injection h with hEq; rw [← hEq]
        exact set0_ne st2 0 ((consume_regs hc2).trans (consume_regs hc1))
      · split at h
        · split at h; · cases h
          rename_i st1 hc
          injection h with hEq; rw [← hEq]; exact set0_ne st1 _ (consume_regs hc)
        · split at h
          · split at h; · cases h
            rename_i st1 hc
            split at h; · cases h
            split at h; · cases h
            injection h with hEq; rw [← hEq]
            exact set0_ne _ 0 (by dsimp only; exact consume_regs hc)
          · split at h
            · split at h; · cases h
              rename_i st1 hc1
              have hbody : ∀ (cl : UInt64),
                  (if cl == 0 then StepOutcome.cont (st1.setReg 0 st1.returnData.size.toUInt64)
                   else match consumeCu st1 ((cl + 32) / 250) with
                     | none => .halt .syscallAbort { st1 with cu := 0 }
                     | some st2 =>
                       match blitGuestSliceFrom scfg.vm st2.mem (s.getReg 1) st2.returnData 0 cl with
                       | none => .halt .syscallAbort st2
                       | some mem1 =>
                         let pid := if st2.returnProgramId.size == 32 then st2.returnProgramId else zeroPubkey32
                         match writeGuestSlice scfg.vm mem1 (s.getReg 3) pid with
                         | none => .halt .syscallAbort st2
                         | some mem2 => .cont ({ st2 with mem := mem2 }.setReg 0 st1.returnData.size.toUInt64))
                    = .cont sOut → sOut.getReg r = s.getReg r := by
                intro cl hcl
                dsimp only at hcl
                split at hcl
                · injection hcl with hEq; rw [← hEq]; exact set0_ne st1 _ (consume_regs hc1)
                · split at hcl; · cases hcl
                  rename_i st2 hc2
                  split at hcl; · cases hcl
                  cases hwr : writeGuestSlice scfg.vm _ (s.getReg 3) _ with
                  | none => rw [hwr] at hcl; cases hcl
                  | some mem2 =>
                    rw [hwr] at hcl; dsimp only at hcl
                    injection hcl with hEq; rw [← hEq]
                    exact set0_ne _ _ (by dsimp only; exact (consume_regs hc2).trans (consume_regs hc1))
              exact hbody _ h
            · split at h
              · split at h; · cases h
                split at h; · cases h
                rename_i st1 hc
                split at h; · cases h
                split at h; · cases h
                split at h; · cases h
                split at h; · cases h
                rename_i stEnd shaEnd hfd
                generalize sha256Final shaEnd = dig32 at h
                cases hwr : writeGuestSlice scfg.vm stEnd.mem (s.getReg 3) dig32 with
                | none => rw [hwr] at h; cases h
                | some mem' =>
                  rw [hwr] at h; dsimp only at h
                  injection h with hEq; rw [← hEq]
                  exact set0_ne _ 0 (by dsimp only; exact (shaFeed_regs _ _ _ _ 0 st1 sha256Init stEnd shaEnd hfd).trans (consume_regs hc))
              · exact hSysvar s sOut h
  unfold solanaBuiltinSyscallHandler at hcont
  dsimp only at hcont
  split at hcont; · cases hcont
  split at hcont
  · split at hcont; · cases hcont
    split at hcont <;> cases hcont
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    split at hcont; · cases hcont
    split at hcont; · cases hcont
    injection hcont with hEq; rw [← hEq]; exact set0_ne st1 0 (consume_regs hc)
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    injection hcont with hEq; rw [← hEq]; exact set0_ne st1 0 (consume_regs hc)
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    split at hcont; · cases hcont
    split at hcont; · cases hcont
    split at hcont; · cases hcont
    injection hcont with hEq; rw [← hEq]; exact set0_ne _ 0 (by dsimp only; exact consume_regs hc)
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    split at hcont; · cases hcont
    split at hcont; · cases hcont
    injection hcont with hEq; rw [← hEq]; exact set0_ne _ 0 (by dsimp only; exact consume_regs hc)
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    split at hcont; · cases hcont
    injection hcont with hEq; rw [← hEq]; exact set0_ne _ 0 (by dsimp only; exact consume_regs hc)
  split at hcont
  · split at hcont; · cases hcont
    rename_i st1 hc
    split at hcont; · cases hcont
    split at hcont; · cases hcont
    cases hwr : writeGuestSlice scfg.vm st1.mem (st.getReg 4) _ with
    | none => rw [hwr] at hcont; cases hcont
    | some mem' =>
      rw [hwr] at hcont; dsimp only at hcont
      split at hcont; · cases hcont
      injection hcont with hEq; rw [← hEq]; exact set0_ne _ 0 (by dsimp only; exact consume_regs hc)
  exact hMain st st' hcont

/-- Invariant asserting that every `(k, reg) ∈ intact` currently holds the heap base address
    `VADDR_HEAP_V3 + UInt64.ofNat sliceOffsets[k]` of a valid slice in `st.mem.heap`. -/
def IntactSlicePtrsHold (sp : SbpfSplice) (sliceOffsets : List Nat) (st : VmState)
    (intact : List (Nat × Reg)) : Prop :=
  sliceOffsets.length = sp.sliceParams.length ∧
  (∀ k (hk : k < sp.sliceParams.length),
    sliceOffsets[k]! + sp.sliceParams[k].byteLen ≤ st.mem.heap.data.size) ∧
  ∀ k reg, (k, reg) ∈ intact →
    k < sp.sliceParams.length ∧
    st.getReg reg = VADDR_HEAP_V3 + UInt64.ofNat sliceOffsets[k]!

/-- Predicate asserting that heap byte `idx` lies outside every declared mutable slice interval. -/
def OutsideMutSlices (sp : SbpfSplice) (sliceOffsets : List Nat) (idx : Nat) : Prop :=
  ∀ k (hk : k < sp.sliceParams.length) (ho : k < sliceOffsets.length),
    sp.sliceParams[k].mode.isMutable = true →
    idx < sliceOffsets[k] ∨ sliceOffsets[k] + sp.sliceParams[k].byteLen ≤ idx

private theorem intact_setReg_drop {sp : SbpfSplice} {sliceOffsets : List Nat}
    {st : VmState} {intact : List (Nat × Reg)} (dst : Reg) (val : UInt64)
    (hInt : IntactSlicePtrsHold sp sliceOffsets st intact) :
    IntactSlicePtrsHold sp sliceOffsets (st.setReg dst val) (dropIntactReg dst intact) := by
  obtain ⟨hlen, hbnds, hptrs⟩ := hInt
  refine ⟨hlen, hbnds, ?_⟩
  intro k reg hmem
  unfold dropIntactReg at hmem
  obtain ⟨hmemOrig, hneBeq⟩ := List.mem_filter.mp hmem
  have hne : reg ≠ dst := by
    intro heq; subst heq; simp at hneBeq
  obtain ⟨hkLt, hregVal⟩ := hptrs k reg hmemOrig
  exact ⟨hkLt, (vmState_getReg_setReg_ne st dst reg val hne).trans hregVal⟩

private theorem audited_store_heap_frame
    {sp : SbpfSplice} {sliceOffsets : List Nat} {intact : List (Nat × Reg)}
    {prog : VerifiedProgram} {st : VmState} {w : MemWidth} {baseReg : Reg} {off : Int16}
    {val : UInt64} {mem' : GuestMem}
    (hgaps : prog.cfg.enableStackFrameGaps = false)
    (hm : HeapMemWf st.mem)
    (hInt : IntactSlicePtrsHold sp sliceOffsets st intact)
    (hvs : validAuditedStore sp intact w baseReg off = true)
    (hst : st.mem.storeWithCfg prog.cfg w (st.getReg baseReg + Int64.toUInt64 (Int64.ofInt off.toInt)) val = some mem') :
    HeapMemWf mem' ∧
    mem'.stack = st.mem.stack ∧
    mem'.input = st.mem.input ∧
    mem'.rodata = st.mem.rodata ∧
    mem'.heap.data.size = st.mem.heap.data.size ∧
    (∀ idx, OutsideMutSlices sp sliceOffsets idx → mem'.heap.data.get! idx = st.mem.heap.data.get! idx) := by
  unfold validAuditedStore at hvs
  obtain ⟨⟨k, rFound⟩, hmemInt, hchk⟩ := List.any_eq_true.mp hvs
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨hrEq, hkLt⟩, ⟨⟨hmut, hnn⟩, hoffHi⟩⟩ := hchk
  rw [getElem!_pos sp.sliceParams k hkLt] at hmut hoffHi
  obtain ⟨hlen, hbnds, hptrs⟩ := hInt
  obtain ⟨_, hbaseVal⟩ := hptrs k rFound hmemInt
  rw [hrEq] at hbaseVal
  have hkO : k < sliceOffsets.length := by omega
  have hslBnd := hbnds k hkLt
  rw [getElem!_pos sliceOffsets k hkO] at hbaseVal hslBnd
  have haddr : st.getReg baseReg + Int64.toUInt64 (Int64.ofInt off.toInt) =
      VADDR_HEAP_V3 + UInt64.ofNat (sliceOffsets[k] + off.toInt.toNat) := by
    rw [hbaseVal, sextInt64_nonneg_int16 hnn, UInt64.add_assoc]
    have hmax := hm.heapMax
    have hw := memWidth_bytes_pos w
    have h1 : (UInt64.ofNat sliceOffsets[k] + UInt64.ofNat off.toInt.toNat) =
        UInt64.ofNat (sliceOffsets[k] + off.toInt.toNat) := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
  have hwBnd : (sliceOffsets[k] + off.toInt.toNat) + w.bytes.toNat ≤ st.mem.heap.data.size := by omega
  rw [haddr] at hst
  obtain ⟨hstoreEq, hm'Wf⟩ := heap_store_word (cfg := prog.cfg) hgaps hm w hwBnd val
  rw [hstoreEq] at hst
  injection hst with hMemEq
  subst hMemEq
  refine ⟨hm'Wf, rfl, rfl, rfl, writeBytesLE_size _ _ _ _, ?_⟩
  intro idx hout
  have houtK := hout k hkLt hkO hmut
  apply writeBytesLE_get!_outside
  rcases houtK with hlt | hge
  · left; omega
  · right; omega

/-- **Multi-Instruction Audited Splice Frame Theorem:**
    Across ANY straight-line audited splice body `body : List Insn` embedded at `pcBase`,
    stepping `ExecSteps` through `body`:
    1. Preserves `RegsWf`, `HeapMemWf`, and `frames`,
    2. Preserves **every** register `r ∉ bodyWritable` (including `r9`, `r10`, and all `liveCallerRegs`!),
    3. For pure region splices (`sp.allowsSyscall = false`), preserves `mem.stack` (all caller
       stack-frame spill slots!), `mem.input`, `mem.rodata`, and **every** heap byte outside `sp`'s
       declared mutable slice intervals! -/
theorem auditSpliceInsnsLoop_frame_sound
    {sp : SbpfSplice} {bodyWritable : List Reg} {sliceOffsets : List Nat}
    {prog : VerifiedProgram} {scfg : SyscallCfg} :
    ∀ (body : List Insn) (intact : List (Nat × Reg)) (pcBase steps : Nat) (st0 stEnd : VmState),
      auditSpliceInsnsLoop sp bodyWritable intact body = true →
      SlotsEmbeddedAt prog pcBase (insnsToSlots body) →
      RegsWf st0 →
      st0.pc = pcBase →
      HeapMemWf st0.mem →
      IntactSlicePtrsHold sp sliceOffsets st0 intact →
      steps = body.length →
      ExecSteps prog (solanaBuiltinSyscallHandler scfg) steps st0 stEnd →
      RegsWf stEnd ∧
      HeapMemWf stEnd.mem ∧
      (∀ r : Reg, !bodyWritable.contains r = true → stEnd.getReg r = st0.getReg r) ∧
      stEnd.frames = st0.frames ∧
      (sp.allowsSyscall = false →
        stEnd.mem.stack = st0.mem.stack ∧
        stEnd.mem.input = st0.mem.input ∧
        stEnd.mem.rodata = st0.mem.rodata ∧
        stEnd.mem.heap.data.size = st0.mem.heap.data.size ∧
        (∀ idx, OutsideMutSlices sp sliceOffsets idx →
          stEnd.mem.heap.data.get! idx = st0.mem.heap.data.get! idx)) := by
  intro body
  induction body with
  | nil =>
    intro _ _ steps st0 stEnd _ _ hrwf _ hm _ hsteps hexec
    subst hsteps
    cases hexec with
    | zero _ =>
      exact ⟨hrwf, hm, fun _ _ => rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  | cons insn rest ih =>
    intro intact pcBase steps st0 stEnd haudit hemb hrwf0 hpc0 hm0 hInt0 hsteps hexec
    have hslots1 := auditSpliceInsnsLoop_slots_eq_one haudit
    simp only [List.length_cons] at hsteps
    subst hsteps
    cases hexec with
    | step hstep1 hrestExec =>
      rename_i st1
      have hi1 : insn.slots = 1 := hslots1 insn (.head _)
      have hSlotCons : insnsToSlots (insn :: rest) = some insn :: insnsToSlots rest := by
        cases insn with
        | lddw _ _ => simp [Insn.slots] at hi1
        | _ => rfl
      rw [hSlotCons] at hemb
      obtain ⟨_, hgaps, hpcLt, hinsnAt, hembRest⟩ := slotsEmbeddedAt_cons_single hemb
      rw [← hpc0] at hinsnAt
      have hstepCopy := hstep1
      unfold stepInsn at hstepCopy
      by_cases hcu0 : st0.cu ≤ 0
      · simp [hcu0] at hstepCopy
      · simp only [hcu0, ↓reduceIte] at hstepCopy
        have hnotGe : ¬ (st0.pc ≥ prog.numSlots) := by omega
        simp only [hnotGe, ↓reduceIte, hinsnAt] at hstepCopy
        cases insn with
        | lddw _ _ => simp [auditSpliceInsnsLoop] at haudit
        | ja _ => simp [auditSpliceInsnsLoop] at haudit
        | jcc64Imm _ _ _ _ => simp [auditSpliceInsnsLoop] at haudit
        | jcc64Reg _ _ _ _ => simp [auditSpliceInsnsLoop] at haudit
        | jcc32Imm _ _ _ _ => simp [auditSpliceInsnsLoop] at haudit
        | jcc32Reg _ _ _ _ => simp [auditSpliceInsnsLoop] at haudit
        | callImm _ => simp [auditSpliceInsnsLoop] at haudit
        | callReg _ => simp [auditSpliceInsnsLoop] at haudit
        | exit => simp [auditSpliceInsnsLoop] at haudit
        | alu64Imm op dst imm =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨⟨_, hdstIn⟩, _⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy; · cases hstepCopy
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | alu64Reg op dst src =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨⟨_, hdstIn⟩, _⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy; · cases hstepCopy
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | alu32Imm op dst imm =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨⟨_, hdstIn⟩, _⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy; · cases hstepCopy
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | alu32Reg op dst src =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨⟨_, hdstIn⟩, _⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy; · cases hstepCopy
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | endian _ dst =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨_, hdstIn⟩, hauditRest⟩ := haudit
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | ldx w dst baseReg off =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨⟨_, hdstIn⟩, _⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy; · cases hstepCopy
          injection hstepCopy with hst1
          have hrwf1 : RegsWf st1 := by rw [← hst1]; exact setReg_preserves_regsWf _ dst _ hrwf0
          have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
          have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm0
          have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 (dropIntactReg dst intact) := by
            rw [← hst1]; exact intact_setReg_drop dst _ hInt0
          obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih (dropIntactReg dst intact) (pcBase + 1) rest.length st1 stEnd
            hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
          refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans (by rw [← hst1]; rfl), fun hnoSys => ?_⟩
          · rw [hregR r hrOut, ← hst1]
            have hne : r ≠ dst := fun h => by subst h; rw [hdstIn] at hrOut; nomatch hrOut
            exact vmState_getReg_setReg_ne _ dst r _ hne
          · have hp := hpureR hnoSys; have hmemEq : st1.mem = st0.mem := by rw [← hst1]; rfl
            rw [hmemEq] at hp; exact hp
        | stx w baseReg srcReg off =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨_, hvs⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy
          · cases hstepCopy
          · rename_i mem1 hst
            injection hstepCopy with hst1
            obtain ⟨hm1Wf, hstk1, hinp1, hro1, hsz1, hout1⟩ :=
              audited_store_heap_frame hgaps hm0 hInt0 hvs hst
            have hrwf1 : RegsWf st1 := by rw [← hst1]; exact hrwf0
            have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
            have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm1Wf
            have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 intact := by
              rw [← hst1]
              exact ⟨hInt0.1, fun k hk => by dsimp only; rw [hsz1]; exact hInt0.2.1 k hk, hInt0.2.2⟩
            obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih intact (pcBase + 1) rest.length st1 stEnd
              hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
            refine ⟨hrwfE, hmE, fun r hrOut => (hregR r hrOut).trans (by rw [← hst1]; rfl),
                    hfrR.trans (by rw [← hst1]), fun hnoSys => ?_⟩
            obtain ⟨hstkR, hinpR, hroR, hszR, houtR⟩ := hpureR hnoSys
            have hmem1Eq : st1.mem = mem1 := by rw [← hst1]
            rw [hmem1Eq] at hstkR hinpR hroR hszR houtR
            exact ⟨hstkR.trans hstk1, hinpR.trans hinp1, hroR.trans hro1,
                   hszR.trans hsz1, fun idx hO => (houtR idx hO).trans (hout1 idx hO)⟩
        | stImm w baseReg off imm =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨_, hvs⟩, hauditRest⟩ := haudit
          dsimp only [VmState.getReg] at hstepCopy
          split at hstepCopy
          · cases hstepCopy
          · rename_i mem1 hst
            injection hstepCopy with hst1
            obtain ⟨hm1Wf, hstk1, hinp1, hro1, hsz1, hout1⟩ :=
              audited_store_heap_frame hgaps hm0 hInt0 hvs hst
            have hrwf1 : RegsWf st1 := by rw [← hst1]; exact hrwf0
            have hpc1 : st1.pc = pcBase + 1 := by rw [← hst1, hpc0]; rfl
            have hm1 : HeapMemWf st1.mem := by rw [← hst1]; exact hm1Wf
            have hInt1 : IntactSlicePtrsHold sp sliceOffsets st1 intact := by
              rw [← hst1]
              exact ⟨hInt0.1, fun k hk => by dsimp only; rw [hsz1]; exact hInt0.2.1 k hk, hInt0.2.2⟩
            obtain ⟨hrwfE, hmE, hregR, hfrR, hpureR⟩ := ih intact (pcBase + 1) rest.length st1 stEnd
              hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
            refine ⟨hrwfE, hmE, fun r hrOut => (hregR r hrOut).trans (by rw [← hst1]; rfl),
                    hfrR.trans (by rw [← hst1]), fun hnoSys => ?_⟩
            obtain ⟨hstkR, hinpR, hroR, hszR, houtR⟩ := hpureR hnoSys
            have hmem1Eq : st1.mem = mem1 := by rw [← hst1]
            rw [hmem1Eq] at hstkR hinpR hroR hszR houtR
            exact ⟨hstkR.trans hstk1, hinpR.trans hinp1, hroR.trans hro1,
                   hszR.trans hsz1, fun idx hO => (houtR idx hO).trans (hout1 idx hO)⟩
        | callSyscall hash =>
          unfold auditSpliceInsnsLoop at haudit
          simp only [Bool.and_eq_true] at haudit
          obtain ⟨⟨hAllowSys, h05In⟩, hauditRest⟩ := haudit
          dsimp only at hstepCopy
          split at hstepCopy
          · rename_i stSys hsys
            injection hstepCopy with hst1
            subst hst1
            let stPreSys : VmState := { st0 with cu := st0.cu - 1, pc := st0.pc + (Insn.callSyscall hash).slots }
            have hrwfPre : RegsWf stPreSys := hrwf0
            obtain ⟨hrwf1, hpc1Raw, hfr1Raw⟩ :=
              solanaBuiltinSyscallHandler_pcWf scfg hash stPreSys stSys hrwfPre hsys
            obtain ⟨hLay1, _, _, _⟩ :=
              solanaBuiltin_invariants scfg hash stPreSys stSys hsys
            have hpc1 : stSys.pc = pcBase + 1 := by simpa [stPreSys, hpc0, Insn.slots] using hpc1Raw
            have hm1 : HeapMemWf stSys.mem := heapMemWf_of_memLayoutEq hm0 hLay1
            have hHeapSzEq : stSys.mem.heap.data.size = st0.mem.heap.data.size := hLay1.2.2.2.2.2.2.2.1.symm
            have hInt1 : IntactSlicePtrsHold sp sliceOffsets stSys (intact.filter fun (_, reg) => 6 ≤ reg) := by
              refine ⟨hInt0.1, fun k hk => by rw [hHeapSzEq]; exact hInt0.2.1 k hk, ?_⟩
              intro k reg hmem
              obtain ⟨hmemOrig, hge6Beq⟩ := List.mem_filter.mp hmem
              have hge6 : 6 ≤ reg := of_decide_eq_true hge6Beq
              have hne0 : reg ≠ 0 := by intro h0; subst h0; revert hge6; decide
              obtain ⟨hkLt, hreg0⟩ := hInt0.2.2 k reg hmemOrig
              have hpres := solanaBuiltinSyscallHandler_preserves_nonzero_reg scfg hash
                stPreSys stSys reg hne0 hsys
              exact ⟨hkLt, hpres.trans hreg0⟩
            obtain ⟨hrwfE, hmE, hregR, hfrR, _⟩ :=
              ih (intact.filter fun (_, reg) => 6 ≤ reg) (pcBase + 1) rest.length stSys stEnd
                hauditRest hembRest hrwf1 hpc1 hm1 hInt1 rfl hrestExec
            refine ⟨hrwfE, hmE, fun r hrOut => ?_, hfrR.trans hfr1Raw, fun hnoSys => by simp [hnoSys] at hAllowSys⟩
            have h0In : bodyWritable.contains 0 = true := by
              exact List.all_eq_true.mp h05In 0 (by simp)
            have hne0 : r ≠ 0 := fun h => by subst h; rw [h0In] at hrOut; nomatch hrOut
            rw [hregR r hrOut]
            exact solanaBuiltinSyscallHandler_preserves_nonzero_reg scfg hash
              stPreSys stSys r hne0 hsys
          · cases hstepCopy

/-- Proof-carrying refinement certificate for an `SbpfSplice`. -/
structure SbpfSpliceCert (sp : SbpfSplice) : Prop where
  refines :
    ∀ (layout : ArenaLayout) (sliceArgs : List SliceRef) (sliceOffsets : List Nat)
      (binding : SpliceRegBinding) (valArgs outVals : List UInt64) (heapAfter : ByteArray)
      (prog : VerifiedProgram) (scfg : SyscallCfg) (pcBase : Nat) (st0 : VmState),
      checkSliceCallSite layout sp.sliceParams sliceArgs = true →
      resolveSliceOffsets layout sliceArgs = some sliceOffsets →
      checkBindingWf sp sliceArgs binding = true →
      auditSpliceInsnsLoop sp (binding.outRegs ++ binding.scratchRegs ++ sp.fixedClobbers)
        ((List.range sp.sliceParams.length).map fun k => (k, binding.sliceRegs[k]!))
        (sp.emitBody binding) = true →
      SlotsEmbeddedAt prog pcBase (insnsToSlots (sp.emitBody binding)) →
      scfg.vm = prog.cfg →
      scfg.checkAligned = true →
      RegsWf st0 →
      HeapMemWf st0.mem →
      layout.baseOff + layout.capacity ≤ st0.mem.heap.data.size →
      st0.pc = pcBase →
      (sp.bodyCuBound : Int) ≤ st0.cu.toInt →
      (∀ i (hi : i < binding.inRegs.length) (hv : i < valArgs.length),
        st0.getReg binding.inRegs[i] = valArgs[i]) →
      (∀ k (hk : k < binding.sliceRegs.length) (ho : k < sliceOffsets.length),
        st0.getReg binding.sliceRegs[k] = VADDR_HEAP_V3 + UInt64.ofNat sliceOffsets[k]) →
      (∀ req ∈ sp.preconds, ∀ (hlt : req.sliceParamIdx < sliceOffsets.length),
        req.inv.denote st0.mem.heap.data sliceOffsets[req.sliceParamIdx]) →
      sp.pureSpec valArgs st0.mem.heap.data sliceOffsets = some (outVals, heapAfter) →
      ∃ stEnd : VmState,
        ExecSteps prog (solanaBuiltinSyscallHandler scfg) (sp.emitBody binding).length st0 stEnd ∧
        stEnd.pc = pcBase + (sp.emitBody binding).length ∧
        0 ≤ stEnd.cu.toInt ∧
        st0.cu.toInt - stEnd.cu.toInt ≤ (sp.bodyCuBound : Int) ∧
        stEnd.mem.heap.data = heapAfter ∧
        stEnd.mem.stack = st0.mem.stack ∧
        stEnd.mem.input = st0.mem.input ∧
        stEnd.mem.rodata = st0.mem.rodata ∧
        (∀ i (hi : i < binding.outRegs.length) (hv : i < outVals.length),
          stEnd.getReg binding.outRegs[i] = outVals[i]) ∧
        (∀ post ∈ sp.postconds, ∀ (hlt : post.sliceParamIdx < sliceOffsets.length),
          post.inv.denote heapAfter sliceOffsets[post.sliceParamIdx])

/-- **Mechanized `checkSpliceWeave_sound` Theorem:**
    Combining a splice's local `SbpfSpliceCert` with `checkSliceCallSite`, `FactCtx.checkPreconds`,
    and `checkSpliceWeave` guarantees:
    1. All preconditions flow soundly from `FactCtx.holds` into the machine proof,
    2. Executing `sp.emitBody binding` refines `sp.pureSpec` within `sp.bodyCuBound` CUs,
    3. **Every** `r ∈ liveCallerRegs`, pinned `r9` (`VADDR_HEAP_V3`), and `r10` (`fp`) is preserved,
    4. **Every** caller stack spill byte (`mem.stack`) and disjoint arena slice is preserved, and
    5. Postconditions hold on `heapAfter`! -/
theorem checkSpliceWeave_sound
    {sp : SbpfSplice} (hcert : SbpfSpliceCert sp)
    {layout : ArenaLayout} {ctx : FactCtx} {sliceArgs : List SliceRef}
    {binding : SpliceRegBinding} {liveCallerRegs : List Reg}
    {valArgs outVals : List UInt64} {heapAfter : ByteArray}
    {prog : VerifiedProgram} {scfg : SyscallCfg} {pcBase : Nat} {st0 : VmState}
    (hcall : checkSliceCallSite layout sp.sliceParams sliceArgs = true)
    (hpre : FactCtx.checkPreconds ctx sliceArgs sp.preconds = true)
    (hweave : checkSpliceWeave sp sliceArgs binding liveCallerRegs = true)
    (hctx : FactCtx.holds layout ctx st0.mem.heap.data)
    (hemb : SlotsEmbeddedAt prog pcBase (insnsToSlots (sp.emitBody binding)))
    (hscfgVm : scfg.vm = prog.cfg)
    (hscfgAl : scfg.checkAligned = true)
    (hrwf : RegsWf st0)
    (hmwf : HeapMemWf st0.mem)
    (hcap : layout.baseOff + layout.capacity ≤ st0.mem.heap.data.size)
    (hpc : st0.pc = pcBase)
    (hcu : (sp.bodyCuBound : Int) ≤ st0.cu.toInt)
    (hinRegs : ∀ i (hi : i < binding.inRegs.length) (hv : i < valArgs.length),
      st0.getReg binding.inRegs[i] = valArgs[i])
    (hsliceRegs : ∀ k (hk : k < binding.sliceRegs.length) (href : k < sliceArgs.length) (off : Nat),
      sliceArgs[k].absOffset? layout = some off →
      st0.getReg binding.sliceRegs[k] = VADDR_HEAP_V3 + UInt64.ofNat off)
    (hspec : ∀ offs, resolveSliceOffsets layout sliceArgs = some offs →
      sp.pureSpec valArgs st0.mem.heap.data offs = some (outVals, heapAfter)) :
    ∃ (sliceOffsets : List Nat) (stEnd : VmState),
      resolveSliceOffsets layout sliceArgs = some sliceOffsets ∧
      ExecSteps prog (solanaBuiltinSyscallHandler scfg) (sp.emitBody binding).length st0 stEnd ∧
      RegsWf stEnd ∧
      HeapMemWf stEnd.mem ∧
      stEnd.pc = pcBase + (sp.emitBody binding).length ∧
      0 ≤ stEnd.cu.toInt ∧
      st0.cu.toInt - stEnd.cu.toInt ≤ (sp.bodyCuBound : Int) ∧
      stEnd.mem.heap.data = heapAfter ∧
      stEnd.mem.stack = st0.mem.stack ∧
      stEnd.frames = st0.frames ∧
      stEnd.getReg 9 = st0.getReg 9 ∧
      stEnd.getReg 10 = st0.getReg 10 ∧
      (∀ r ∈ liveCallerRegs, stEnd.getReg r = st0.getReg r) ∧
      (∀ i (hi : i < binding.outRegs.length) (hv : i < outVals.length),
        stEnd.getReg binding.outRegs[i] = outVals[i]) ∧
      (∀ post ∈ sp.postconds, ∀ (hlt : post.sliceParamIdx < sliceOffsets.length),
        post.inv.denote heapAfter sliceOffsets[post.sliceParamIdx]) := by
  obtain ⟨sliceOffsets, hlenOP, _, hlenAP, hresOffs, hbndK⟩ := checkSliceCallSite_sound hcall
  unfold checkSpliceWeave at hweave
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hweave
  obtain ⟨⟨⟨⟨⟨⟨hbind, _⟩, _⟩, hno9⟩, hno10⟩, hliveDisj⟩, haudit⟩ := hweave
  have hpreHolds := FactCtx.checkPreconds_sound hctx hpre
  have hSliceRegOffs : ∀ k (hk : k < binding.sliceRegs.length) (ho : k < sliceOffsets.length),
      st0.getReg binding.sliceRegs[k] = VADDR_HEAP_V3 + UInt64.ofNat sliceOffsets[k] := by
    intro k hk ho
    have hkA : k < sliceArgs.length := by omega
    have habs := resolveSliceOffsets_getElem hresOffs hkA ho
    exact hsliceRegs k hk hkA sliceOffsets[k] habs
  have hPreDen : ∀ req ∈ sp.preconds, ∀ (hlt : req.sliceParamIdx < sliceOffsets.length),
      req.inv.denote st0.mem.heap.data sliceOffsets[req.sliceParamIdx] := by
    intro req hmem hlt
    obtain ⟨hltA, absOff, habs, _, hden⟩ := hpreHolds req hmem
    have habs2 := resolveSliceOffsets_getElem hresOffs hltA hlt
    rw [habs] at habs2
    injection habs2 with hEq
    rw [← hEq]
    exact hden
  obtain ⟨stEnd, hexec, hpcE, hcuGe0, hcuUsed, hheapE, hstkE, _, _, houtE, hpostE⟩ :=
    hcert.refines layout sliceArgs sliceOffsets binding valArgs outVals heapAfter
      prog scfg pcBase st0 hcall hresOffs hbind haudit hemb hscfgVm hscfgAl
      hrwf hmwf hcap hpc hcu hinRegs hSliceRegOffs hPreDen (hspec sliceOffsets hresOffs)
  have hlenSR : binding.sliceRegs.length = sp.sliceParams.length := by
    unfold checkBindingWf at hbind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbind
    exact hbind.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hInt0 : IntactSlicePtrsHold sp sliceOffsets st0
      ((List.range sp.sliceParams.length).map fun k => (k, binding.sliceRegs[k]!)) := by
    refine ⟨hlenOP, fun k hk => ?_, ?_⟩
    · have hkP := hbndK k hk
      have hkO : k < sliceOffsets.length := by omega
      rw [getElem!_pos sliceOffsets k hkO]
      omega
    · intro k reg hmem
      obtain ⟨idx, hidxR, hpair⟩ := List.mem_map.mp hmem
      have hidxLt : idx < sp.sliceParams.length := List.mem_range.mp hidxR
      injection hpair with hidxEq hregEq
      subst hidxEq
      rw [← hregEq]
      have hkSR : idx < binding.sliceRegs.length := by omega
      have hkO : idx < sliceOffsets.length := by omega
      rw [getElem!_pos binding.sliceRegs idx hkSR, getElem!_pos sliceOffsets idx hkO]
      exact ⟨hidxLt, hSliceRegOffs idx hkSR hkO⟩
  obtain ⟨hrwfE, hmwfE, hregFrame, hfrE, _⟩ :=
    auditSpliceInsnsLoop_frame_sound (sp.emitBody binding)
      ((List.range sp.sliceParams.length).map fun k => (k, binding.sliceRegs[k]!))
      pcBase (sp.emitBody binding).length st0 stEnd haudit hemb hrwf hpc hmwf hInt0 rfl hexec
  let bodyWritable := binding.outRegs ++ binding.scratchRegs ++ sp.fixedClobbers
  let allClobbers := binding.inRegs ++ binding.sliceRegs ++ bodyWritable
  have sub_not_in : ∀ (r : Reg), !allClobbers.contains r = true → !bodyWritable.contains r = true := by
    intro r hnotAll
    cases hbw : bodyWritable.contains r with
    | false => rfl
    | true =>
      have hmemBw : r ∈ bodyWritable := List.contains_iff_mem.mp hbw
      have hmemAll : r ∈ allClobbers :=
        List.mem_append_right _ hmemBw
      have hAllTrue : allClobbers.contains r = true := List.contains_iff_mem.mpr hmemAll
      rw [hAllTrue] at hnotAll; nomatch hnotAll
  refine ⟨sliceOffsets, stEnd, hresOffs, hexec, hrwfE, hmwfE, hpcE, hcuGe0, hcuUsed,
          hheapE, hstkE, hfrE,
          hregFrame 9 (sub_not_in 9 hno9),
          hregFrame 10 (sub_not_in 10 hno10),
          fun r hrLive => hregFrame r (sub_not_in r (List.all_eq_true.mp hliveDisj r hrLive)),
          houtE, hpostE⟩

/-! ## 5. Zero-GC High-Level Contract Language (`ContractStm`), Pure Evaluator & Inlined `sBPFv3` Compiler -/

abbrev VarId := Nat

inductive VarOrImm where
  | var (v : VarId)
  | imm (i : Int32)
  deriving DecidableEq, Repr, Inhabited

/-- High-level binary ALU operations in zero-GC contract code. -/
inductive ContractAlu where
  | add64 | sub64 | mul64 | and64 | or64 | xor64
  deriving DecidableEq, Repr, Inhabited

namespace ContractAlu

def toSbpfOp : ContractAlu → AluOp
  | .add64 => .add | .sub64 => .sub | .mul64 => .mul
  | .and64 => .and | .or64  => .or  | .xor64 => .xor

def eval (op : ContractAlu) (a b : UInt64) : UInt64 :=
  match op with
  | .add64 => a + b   | .sub64 => a - b   | .mul64 => a * b
  | .and64 => a &&& b | .or64  => a ||| b | .xor64 => a ^^^ b

end ContractAlu

/-- High-level immediate ALU operations in zero-GC contract code. -/
inductive ContractAluImm where
  | addImm | subImm | mulImm | modPosImm | andImm | orImm | xorImm | lshImm | rshImm
  deriving DecidableEq, Repr, Inhabited

namespace ContractAluImm

def toSbpfOp : ContractAluImm → AluOp
  | .addImm => .add | .subImm => .sub | .mulImm => .mul | .modPosImm => .mod
  | .andImm => .and | .orImm  => .or  | .xorImm => .xor | .lshImm    => .lsh | .rshImm => .rsh

def eval? (op : ContractAluImm) (a : UInt64) (imm : Int32) : Option UInt64 :=
  let b := sext32To64 imm
  match op with
  | .addImm    => some (a + b)
  | .subImm    => some (a - b)
  | .mulImm    => some (a * b)
  | .modPosImm => if imm.toInt ≤ 0 then none else some (a % b)
  | .andImm    => some (a &&& b)
  | .orImm     => some (a ||| b)
  | .xorImm    => some (a ^^^ b)
  | .lshImm    => if imm.toInt < 0 || imm.toInt ≥ 64 then none else some (a <<< (b &&& 63))
  | .rshImm    => if imm.toInt < 0 || imm.toInt ≥ 64 then none else some (a >>> (b &&& 63))

end ContractAluImm

/-- Structured zero-GC contract statement AST with first-class `spliceCall` nodes. -/
inductive ContractStm where
  | nop
  | seq           (a b : ContractStm)
  | letConst      (dst : VarId) (val : UInt64)
  | letMov        (dst src : VarId)
  | letAlu        (op : ContractAlu) (dst lhs rhs : VarId)
  | letAluImm     (op : ContractAluImm) (dst src : VarId) (imm : Int32)
  | loadSlice     (w : MemWidth) (dst : VarId) (ref : SliceRef) (subOff : Nat)
  | storeSlice    (w : MemWidth) (ref : SliceRef) (subOff : Nat) (src : VarId)
  | must          (errCode : UInt32) (cond : JmpCond) (lhs : VarId) (rhs : VarOrImm)
  | guardCanonExt5 (errCode : UInt32) (ref : SliceRef)
  | ext5AddAssign (dstRef aRef bRef : SliceRef)
  | ite           (cond : JmpCond) (lhs : VarId) (rhs : VarOrImm) (thenBr elseBr : ContractStm)
  | spliceCall    (spId : Nat) (valArgs : List VarId) (sliceArgs : List SliceRef)
                  (valOuts : List VarId) (binding : SpliceRegBinding)
  deriving Repr, Inhabited

def ContractStm.all : List ContractStm → ContractStm
  | []      => .nop
  | [s]     => s
  | s :: ss => .seq s (.all ss)

/-- Complete contract specification over an `ArenaLayout` and registered `SbpfSplice` table. -/
structure ContractProg where
  name      : String
  layout    : ArenaLayout
  numVars   : Nat
  splices   : Array SbpfSplice
  body      : ContractStm
  cuBudget  : Nat

/-- Pure target-agnostic execution outcome of a `ContractProg`. -/
inductive PureContractRes where
  | ok       (vars : Array UInt64) (arenaBytes : ByteArray)
  | rejected (errCode : UInt32) (arenaBytes : ByteArray)
  | fault    (reason : String)
  deriving DecidableEq

/-- Read 1/2/4/8 little-endian bytes from `arenaBytes` at `off`. -/
def readArenaWord (b : ByteArray) (w : MemWidth) (off : Nat) : UInt64 :=
  match w with
  | .b1 => (b.get! off).toUInt64
  | .b2 => (Trjitt.Sbpf.readU16LE b off).toUInt64
  | .b4 => (Trjitt.Sbpf.readU32LE b off).toUInt64
  | .b8 => Trjitt.Sbpf.readU64LE b off

/-- Pure target-independent contract interpreter (`0` sBPF assumptions: calls `sp.pureSpec` directly!). -/
def evalStmPure (prog : ContractProg) (stm : ContractStm)
    (vars : Array UInt64) (arena : ByteArray) : PureContractRes :=
  let rdV (v : VarId) : UInt64 := vars.getD v 0
  let wrV (vs : Array UInt64) (v : VarId) (val : UInt64) : Array UInt64 :=
    if v < vs.size then vs.set! v val else vs
  let rdRhs (r : VarOrImm) : UInt64 :=
    match r with | .var v => rdV v | .imm i => sext32To64 i
  match stm with
  | .nop => .ok vars arena
  | .seq a b =>
    match evalStmPure prog a vars arena with
    | .ok vars1 arena1 => evalStmPure prog b vars1 arena1
    | other => other
  | .letConst dst val => .ok (wrV vars dst val) arena
  | .letMov dst src => .ok (wrV vars dst (rdV src)) arena
  | .letAlu op dst lhs rhs => .ok (wrV vars dst (op.eval (rdV lhs) (rdV rhs))) arena
  | .letAluImm op dst src imm =>
    match op.eval? (rdV src) imm with
    | some v => .ok (wrV vars dst v) arena
    | none   => .fault "illegal immediate ALU op"
  | .loadSlice w dst ref subOff =>
    match ref.absOffset? prog.layout with
    | some base =>
      if subOff + w.bytes.toNat ≤ ref.byteLen && base + subOff + w.bytes.toNat ≤ arena.size then
        .ok (wrV vars dst (readArenaWord arena w (base + subOff))) arena
      else .fault "loadSlice out of bounds"
    | none => .fault "invalid loadSlice ref"
  | .storeSlice w ref subOff src =>
    match ref.absOffset? prog.layout with
    | some base =>
      if subOff + w.bytes.toNat ≤ ref.byteLen && base + subOff + w.bytes.toNat ≤ arena.size then
        .ok vars (writeBytesLE arena (base + subOff) w (rdV src))
      else .fault "storeSlice out of bounds"
    | none => .fault "invalid storeSlice ref"
  | .must errCode cond lhs rhs =>
    if evalJcc64 cond (rdV lhs) (rdRhs rhs) then
      .ok vars arena
    else
      .rejected errCode arena
  | .guardCanonExt5 errCode ref =>
    match ref.absOffset? prog.layout with
    | some base =>
      if 20 ≤ ref.byteLen && base + 20 ≤ arena.size then
        let allOk := (List.range 5).all fun i =>
          (readU32LEBytes arena (base + 4 * i)).toNat < BB_PRIME
        if allOk then .ok vars arena else .rejected errCode arena
      else .fault "guardCanonExt5 out of bounds"
    | none => .fault "invalid guardCanonExt5 ref"
  | .ext5AddAssign dstRef aRef bRef =>
    match dstRef.absOffset? prog.layout, aRef.absOffset? prog.layout, bRef.absOffset? prog.layout with
    | some dOff, some aOff, some bOff =>
      if 20 ≤ dstRef.byteLen && 20 ≤ aRef.byteLen && 20 ≤ bRef.byteLen &&
         dOff + 20 ≤ arena.size && aOff + 20 ≤ arena.size && bOff + 20 ≤ arena.size then
        let arena' := (List.range 5).foldl (init := arena) fun acc i =>
          let ai := (readU32LEBytes acc (aOff + 4 * i)).toUInt64
          let bi := (readU32LEBytes acc (bOff + 4 * i)).toUInt64
          let sumMod := (ai + bi) % (BB_PRIME.toUInt64)
          writeBytesLE acc (dOff + 4 * i) .b4 sumMod
        .ok vars arena'
      else .fault "ext5AddAssign out of bounds"
    | _, _, _ => .fault "invalid ext5AddAssign ref"
  | .ite cond lhs rhs thenBr elseBr =>
    if evalJcc64 cond (rdV lhs) (rdRhs rhs) then
      evalStmPure prog thenBr vars arena
    else
      evalStmPure prog elseBr vars arena
  | .spliceCall spId valArgs sliceArgs valOuts _ =>
    if h : spId < prog.splices.size then
      let sp := prog.splices[spId]
      match resolveSliceOffsets prog.layout sliceArgs with
      | none => .fault "invalid splice sliceArgs"
      | some offs =>
        let inVals := valArgs.map rdV
        match sp.pureSpec inVals arena offs with
        | none => .fault s!"splice {sp.name} pureSpec fault"
        | some (outVals, arena') =>
          let vars' := (valOuts.zip outVals).foldl (fun vs (v, val) => wrV vs v val) vars
          .ok vars' arena'
    else .fault "unknown splice id"

def evalContractPure (prog : ContractProg) (initArena : ByteArray) : PureContractRes :=
  evalStmPure prog prog.body (Array.replicate prog.numVars 0) initArena

/-! ## 6. Call/Syscall-Aware Register Allocator & Inlined `sBPFv3` Weaver (`compileContractSbpf`) -/

/-- Physical location assigned to a contract `VarId`:
    - `calleeReg r`: `r ∈ {6, 7, 8}`, preserved across all Solana syscalls and non-clobbering splices!
    - `frameSlot s`: `[r10 - 8 * (s + 1)]`, preserved across all syscalls and all pure/syscall splices! -/
inductive ContractVarLoc where
  | calleeReg (r : Reg)
  | frameSlot (slot : Nat)
  deriving DecidableEq, Repr, Inhabited

structure ContractVarAlloc where
  locs          : Array ContractVarLoc
  numFrameSlots : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Assign the first 3 variables (`v = 0, 1, 2`) to callee-saved `r6, r7, r8` (unless reserved for
    wide 9-register splices when `keepCalleeRegsFree > 0`), and remaining variables to
    `[fp - 8*(s+1)]`! -/
def allocContractVars (numVars : Nat) (usableCalleeRegs : List Reg := [7, 8]) : ContractVarAlloc :=
  let pool := usableCalleeRegs.filter fun r => 6 ≤ r && r ≤ 8
  let (locsList, spills) := (List.range numVars).foldl
    (init := (([] : List ContractVarLoc), 0))
    fun (acc, nextSlot) v =>
      if h : v < pool.length then
        (.calleeReg pool[v] :: acc, nextSlot)
      else
        (.frameSlot nextSlot :: acc, nextSlot + 1)
  { locs := locsList.reverse.toArray, numFrameSlots := spills }

/-- Backward live-variable analysis over `ContractStm` so `checkSpliceWeave` protects every
    caller variable live after each `spliceCall`! -/
def stmLiveBefore (stm : ContractStm) (liveAfter : List VarId) : List VarId :=
  let addU (v : VarId) (xs : List VarId) : List VarId :=
    if xs.contains v then xs else v :: xs
  let remD (v : VarId) (xs : List VarId) : List VarId :=
    xs.filter (· != v)
  let addRhs (r : VarOrImm) (xs : List VarId) : List VarId :=
    match r with | .var v => addU v xs | .imm _ => xs
  match stm with
  | .nop | .guardCanonExt5 .. | .ext5AddAssign .. => liveAfter
  | .seq a b => stmLiveBefore a (stmLiveBefore b liveAfter)
  | .letConst dst _ => remD dst liveAfter
  | .letMov dst src => addU src (remD dst liveAfter)
  | .letAlu _ dst l r => addU l (addU r (remD dst liveAfter))
  | .letAluImm _ dst s _ => addU s (remD dst liveAfter)
  | .loadSlice _ dst _ _ => remD dst liveAfter
  | .storeSlice _ _ _ src => addU src liveAfter
  | .must _ _ lhs rhs => addU lhs (addRhs rhs liveAfter)
  | .ite _ lhs rhs tb eb =>
    let lT := stmLiveBefore tb liveAfter
    let lE := stmLiveBefore eb liveAfter
    let joined := lE.foldl (fun acc v => addU v acc) lT
    addU lhs (addRhs rhs joined)
  | .spliceCall _ valArgs _ valOuts _ =>
    let afterDefs := valOuts.foldl (fun acc d => remD d acc) liveAfter
    valArgs.foldl (fun acc u => addU u acc) afterDefs

/-- Structured compile/weave refusal diagnostics (`#tooth`-verifiable!). -/
inductive SpliceCompileError where
  | invalidArenaLayout
  | varOutOfBounds       (v : VarId)
  | invalidErrCodeZero
  | sliceBoundsViolation (msg : String)
  | sliceAliasingRefused (spliceName : String)
  | missingPrecond       (spliceName : String)
  | weaveRejected        (spliceName : String)
  | unknownSpliceId      (spId : Nat)
  | illegalAluImm
  | jumpOffsetOverflow
  | budgetExceeded       (cuBound cuCap stackBytes : Nat)
  deriving DecidableEq, Repr

private def emitLoadVar (alloc : ContractVarAlloc) (dstReg : Reg) (v : VarId) : List Insn :=
  match alloc.locs[v]! with
  | .calleeReg r => if r == dstReg then [] else [.alu64Reg .mov dstReg r]
  | .frameSlot s => [.ldx .b8 dstReg 10 (Int16.ofInt (-8 * ((s + 1 : Nat) : Int)))]

private def emitStoreVar (alloc : ContractVarAlloc) (v : VarId) (srcReg : Reg) : List Insn :=
  match alloc.locs[v]! with
  | .calleeReg r => if r == srcReg then [] else [.alu64Reg .mov r srcReg]
  | .frameSlot s => [.stx .b8 10 srcReg (Int16.ofInt (-8 * ((s + 1 : Nat) : Int)))]

private def emitLoadConst (dstReg : Reg) (val : UInt64) : List Insn :=
  let imm32 := Int32.ofUInt32 val.toUInt32
  if sext32To64 imm32 == val then
    [.alu64Imm .mov dstReg imm32]
  else
    [.lddw dstReg val]

private def emitSliceBasePtr (dstReg : Reg) (absOff : Nat) : List Insn :=
  if absOff == 0 then
    [.alu64Reg .mov dstReg 9]
  else
    [.alu64Reg .mov dstReg 9, .alu64Imm .add dstReg (Int32.ofNat absOff)]

/-- Deduplicated slice-pointer materializer: when `dst == a` shares the **same physical register**
    (`binding.sliceRegs[0] == binding.sliceRegs[1]`), emits pointer setup ONCE (saving 2 insns/CUs
    and never clobbering an already-materialized register)! -/
private def emitAllSlicePtrs : List (Reg × Nat) → List Reg → List Insn
  | [], _ => []
  | (reg, off) :: rest, emitted =>
    if emitted.contains reg then
      emitAllSlicePtrs rest emitted
    else
      emitSliceBasePtr reg off ++ emitAllSlicePtrs rest (reg :: emitted)

private def slotLenOf (is : List Insn) : Nat :=
  (insnsToSlots is).length

/-- Transfer facts across the concrete store used by the pure interpreter. -/
theorem FactCtx.store_sound {layout : ArenaLayout} {ctx : FactCtx} {b : ByteArray}
    (valid : FactCtx.holds layout ctx b) (off : Nat) (w : MemWidth) (value : UInt64) :
    FactCtx.holds layout (FactCtx.killRange layout ctx off w.bytes.toNat)
      (writeBytesLE b off w value) :=
  FactCtx.killRange_sound (writeBytesLE_size ..)
    (fun _ => writeBytesLE_get!_outside b off w value) valid

/-- Only the declared writable prefix of each mutable argument is exposed
    to the region, even if its caller supplies a larger reference. -/
def FactCtx.killMutable (layout : ArenaLayout) (ctx : FactCtx)
    (sp : SbpfSplice) (offs : List Nat) : FactCtx :=
  (List.range sp.sliceParams.length).foldl (init := ctx) fun acc k =>
    let p := sp.sliceParams[k]!
    if p.mode.isMutable then FactCtx.killRange layout acc offs[k]! p.byteLen else acc

/-- Apply the same frame as the instruction auditor to all mutable
    parameters simultaneously, including in-place aliases. -/
theorem FactCtx.killMutable_sound {layout : ArenaLayout} {ctx : FactCtx}
    {sp : SbpfSplice} {offs : List Nat} {b b' : ByteArray} (valid : FactCtx.holds layout ctx b)
    (size : b'.size = b.size)
    (frame : ∀ i, OutsideMutSlices sp offs i → b'.get! i = b.get! i) :
    FactCtx.holds layout (FactCtx.killMutable layout ctx sp offs) b' := by
  intro ref inv mem
  let step := fun (acc : FactCtx) (k : Nat) =>
    let p := sp.sliceParams[k]!
    if p.mode.isMutable then FactCtx.killRange layout acc offs[k]! p.byteLen else acc
  have kept (ks : List Nat) (base : FactCtx) (h : (ref,inv) ∈ ks.foldl step base) :
      (ref,inv) ∈ base ∧ ∀ k ∈ ks, (ref,inv) ∈ step base k := by
    induction ks generalizing base with
    | nil => exact ⟨h,by simp⟩
    | cons k ks ih =>
      obtain ⟨here,tail⟩ := ih (step base k) h
      have sub : step base k ⊆ base := by
        unfold step
        dsimp only
        split
        · exact fun _ h => (List.mem_filter.mp h).1
        · exact List.Subset.refl _
      refine ⟨sub here,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact here
      have later := tail j hj
      simp only [step,FactCtx.killRange] at later ⊢
      by_cases changeIt : sp.sliceParams[j]!.mode.isMutable = true
      · simp only [changeIt,↓reduceIte,List.mem_filter] at later ⊢
        exact ⟨sub later.1,later.2⟩
      · simp only [changeIt] at later ⊢
        exact sub later
  obtain ⟨orig,all⟩ := kept (List.range sp.sliceParams.length) ctx mem
  obtain ⟨start,get,fit,den⟩ := valid ref inv orig
  refine ⟨start,get,fit,SliceInvariant.denote_frame_outside size ?_ den⟩
  intro i lo hi
  apply frame
  intro k hk ho mutable
  have present := all k (List.mem_range.mpr hk)
  simp only [step,getElem!_pos sp.sliceParams k hk,getElem!_pos offs k ho,mutable,↓reduceIte] at present
  exact ((FactCtx.mem_killRange get).mp present).2 i lo hi

/-- Compile & weave one `ContractStm` into position-independent `sBPFv3` instructions,
    threading `FactCtx` and rolling up exact `ResourceBound`. -/
def compileStmSbpf (prog : ContractProg) (alloc : ContractVarAlloc)
    (stm : ContractStm) (ctx : FactCtx) (liveAfter : List VarId) :
    Except SpliceCompileError (List Insn × FactCtx × ResourceBound) := do
  let baseStack := alloc.numFrameSlots * 8
  let checkV (v : VarId) : Except SpliceCompileError Unit :=
    if v < prog.numVars then .ok () else .error (.varOutOfBounds v)
  match stm with
  | .nop =>
    return ([], ctx, { cuBound := 0, stackBytes := baseStack })
  | .seq a b =>
    let liveMid := stmLiveBefore b liveAfter
    let (insA, ctx1, rbA) ← compileStmSbpf prog alloc a ctx liveMid
    let (insB, ctx2, rbB) ← compileStmSbpf prog alloc b ctx1 liveAfter
    return (insA ++ insB, ctx2, rbA.seq rbB)
  | .letConst dst val =>
    checkV dst
    let ins := emitLoadConst 1 val ++ emitStoreVar alloc dst 1
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .letMov dst src =>
    checkV dst; checkV src
    let ins := emitLoadVar alloc 1 src ++ emitStoreVar alloc dst 1
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .letAlu op dst lhs rhs =>
    checkV dst; checkV lhs; checkV rhs
    let ins := emitLoadVar alloc 1 lhs ++ emitLoadVar alloc 2 rhs ++
               [.alu64Reg op.toSbpfOp 1 2] ++ emitStoreVar alloc dst 1
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .letAluImm op dst src imm =>
    checkV dst; checkV src
    if (op.eval? 0 imm).isNone then throw .illegalAluImm
    let ins :=
      if op == .subImm then
        -- Avoid sBPF v2/v3 `swapSubImm` ambiguity by materializing `imm` in `r2`!
        emitLoadVar alloc 1 src ++ [.alu64Imm .mov 2 imm, .alu64Reg .sub 1 2] ++ emitStoreVar alloc dst 1
      else
        emitLoadVar alloc 1 src ++ [.alu64Imm op.toSbpfOp 1 imm] ++ emitStoreVar alloc dst 1
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .loadSlice w dst ref subOff =>
    checkV dst
    let some base := ref.absOffset? prog.layout | throw (.sliceBoundsViolation "loadSlice invalid ref")
    unless subOff + w.bytes.toNat ≤ ref.byteLen && base + subOff < 32768 do
      throw (.sliceBoundsViolation "loadSlice offset out of bounds")
    let ins := [.ldx w 1 9 (Int16.ofNat (base + subOff))] ++ emitStoreVar alloc dst 1
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .storeSlice w ref subOff src =>
    checkV src
    let some base := ref.absOffset? prog.layout | throw (.sliceBoundsViolation "storeSlice invalid ref")
    unless subOff + w.bytes.toNat ≤ ref.byteLen && base + subOff < 32768 do
      throw (.sliceBoundsViolation "storeSlice offset out of bounds")
    let ins := emitLoadVar alloc 1 src ++ [.stx w 9 1 (Int16.ofNat (base + subOff))]
    let ctx' := FactCtx.killRange prog.layout ctx (base + subOff) w.bytes.toNat
    return (ins, ctx', { cuBound := ins.length, stackBytes := baseStack })
  | .must errCode cond lhs rhs =>
    checkV lhs
    if errCode == 0 then throw .invalidErrCodeZero
    let (rhsLoad, jInsn) ← match rhs with
      | .imm imm => pure ([], Insn.jcc64Imm cond 1 2 imm)
      | .var rv  => checkV rv; pure (emitLoadVar alloc 2 rv, Insn.jcc64Reg cond 1 2 2)
    let ins := emitLoadVar alloc 1 lhs ++ rhsLoad ++
               [jInsn, .alu64Imm .mov 0 (Int32.ofUInt32 errCode), .exit]
    return (ins, ctx, { cuBound := ins.length, stackBytes := baseStack })
  | .guardCanonExt5 errCode ref =>
    if errCode == 0 then throw .invalidErrCodeZero
    let some base := ref.absOffset? prog.layout | throw (.sliceBoundsViolation "guardCanonExt5 invalid ref")
    unless 20 ≤ ref.byteLen && base + 20 ≤ 32768 do
      throw (.sliceBoundsViolation "guardCanonExt5 slice < 20 bytes")
    let checks := (List.range 5).flatMap fun i =>
      [.ldx .b4 1 9 (Int16.ofNat (base + 4 * i)),
       .jcc64Imm .lt 1 2 (Int32.ofNat BB_PRIME),
       .alu64Imm .mov 0 (Int32.ofUInt32 errCode),
       .exit]
    let ctx' := if FactCtx.hasFact ctx ref (.canonicalBbLimbs 5) then ctx
                else (ref, .canonicalBbLimbs 5) :: ctx
    return (checks, ctx', { cuBound := checks.length, stackBytes := baseStack })
  | .ext5AddAssign dstRef aRef bRef =>
    unless FactCtx.hasFact ctx aRef (.canonicalBbLimbs 5) &&
           FactCtx.hasFact ctx bRef (.canonicalBbLimbs 5) do
      throw (.missingPrecond "ext5AddAssign")
    let some dOff := dstRef.absOffset? prog.layout | throw (.sliceBoundsViolation "ext5AddAssign dst")
    let some aOff := aRef.absOffset? prog.layout   | throw (.sliceBoundsViolation "ext5AddAssign a")
    let some bOff := bRef.absOffset? prog.layout   | throw (.sliceBoundsViolation "ext5AddAssign b")
    unless 20 ≤ dstRef.byteLen && 20 ≤ aRef.byteLen && 20 ≤ bRef.byteLen &&
           dOff + 20 ≤ 32768 && aOff + 20 ≤ 32768 && bOff + 20 ≤ 32768 do
      throw (.sliceBoundsViolation "ext5AddAssign bounds")
    let ins := (List.range 5).flatMap fun i =>
      [.ldx .b4 1 9 (Int16.ofNat (aOff + 4 * i)),
       .ldx .b4 2 9 (Int16.ofNat (bOff + 4 * i)),
       .alu64Reg .add 1 2,
       .alu64Imm .mod 1 (Int32.ofNat BB_PRIME),
       .stx .b4 9 1 (Int16.ofNat (dOff + 4 * i))]
    let ctxKilled := FactCtx.killRange prog.layout ctx dOff 20
    let ctx' := (dstRef, .canonicalBbLimbs 5) :: ctxKilled
    return (ins, ctx', { cuBound := ins.length, stackBytes := baseStack })
  | .ite cond lhs rhs thenBr elseBr =>
    checkV lhs
    let (insT, ctxT, rbT) ← compileStmSbpf prog alloc thenBr ctx liveAfter
    let (insE, ctxE, rbE) ← compileStmSbpf prog alloc elseBr ctx liveAfter
    let slotsT := slotLenOf insT
    let slotsE := slotLenOf insE
    unless slotsT < 32760 && slotsE + 1 < 32760 do
      throw .jumpOffsetOverflow
    let skipElseOff : Int16 := Int16.ofNat (slotsE + 1)
    let skipThenOff : Int16 := Int16.ofNat slotsT
    let (rhsLoad, jInsn) ← match rhs with
      | .imm imm => pure ([], Insn.jcc64Imm cond 1 skipElseOff imm)
      | .var rv  => checkV rv; pure (emitLoadVar alloc 2 rv, Insn.jcc64Reg cond 1 2 skipElseOff)
    let setup := emitLoadVar alloc 1 lhs ++ rhsLoad ++ [jInsn]
    let full := setup ++ insE ++ [.ja skipThenOff] ++ insT
    let ctxJoin := FactCtx.intersect ctxT ctxE
    let rb := ResourceBound.branch (setup.length + 1) rbT rbE
    return (full, ctxJoin, rb)
  | .spliceCall spId valArgs sliceArgs valOuts binding =>
    let some sp := prog.splices[spId]? | throw (.unknownSpliceId spId)
    valArgs.forM checkV
    valOuts.forM checkV
    unless valArgs.length == sp.valInputs.length && valOuts.length == sp.valOutputs.length do
      throw (.weaveRejected sp.name)
    unless checkSliceCallSite prog.layout sp.sliceParams sliceArgs do
      throw (.sliceAliasingRefused sp.name)
    unless FactCtx.checkPreconds ctx sliceArgs sp.preconds do
      throw (.missingPrecond sp.name)
    -- Compute physical registers holding caller variables live AFTER this splice (excluding `valOuts`)!
    let liveAfterNonDef := liveAfter.filter fun v => !valOuts.contains v
    let liveCallerRegs : List Reg := liveAfterNonDef.filterMap fun v =>
      match alloc.locs[v]! with
      | .calleeReg r => some r
      | .frameSlot _ => none
    unless checkSpliceWeave sp sliceArgs binding liveCallerRegs do
      throw (.weaveRejected sp.name)
    let some offs := resolveSliceOffsets prog.layout sliceArgs | throw (.sliceAliasingRefused sp.name)
    let marshalIn := (valArgs.zip binding.inRegs).flatMap fun (v, r) => emitLoadVar alloc r v
    let setupPtrs := emitAllSlicePtrs (binding.sliceRegs.zip offs) []
    let bodyInsns := sp.emitBody binding
    let marshalOut := (valOuts.zip binding.outRegs).flatMap fun (v, r) => emitStoreVar alloc v r
    let woven := marshalIn ++ setupPtrs ++ bodyInsns ++ marshalOut
    let ctxKilled := FactCtx.killMutable prog.layout ctx sp offs
    let ctxPost := sp.postconds.foldl (init := ctxKilled) fun acc post =>
      let r := sliceArgs[post.sliceParamIdx]!
      if FactCtx.hasFact acc r post.inv then acc else (r, post.inv) :: acc
    let totalSpliceCu := marshalIn.length + setupPtrs.length + sp.bodyCuBound + marshalOut.length
    return (woven, ctxPost, { cuBound := totalSpliceCu, stackBytes := baseStack + sp.stackBytes })

/-- Compiled and statically resource-certified `sBPFv3` contract artifact. -/
structure CompiledSbpfContract where
  insns     : List Insn
  text      : ByteArray
  finalCtx  : FactCtx
  resources : ResourceBound
  alloc     : ContractVarAlloc

private def rawWordBytesList (w : RawWord) : List UInt8 :=
  let regs : UInt8 := (w.dst &&& (0x0F : UInt8)) ||| ((w.src &&& (0x0F : UInt8)) <<< 4)
  let o16  : UInt16 := w.off.toUInt16
  [w.opc, regs, o16.toUInt8, (o16 >>> 8).toUInt8,
   w.imm.toUInt8, (w.imm >>> 8).toUInt8, (w.imm >>> 16).toUInt8, (w.imm >>> 24).toUInt8]

/-- $O(N)$ linear `List.flatMap` `sBPFv3` encoder matching `Trjitt.Sbpf.Encode.pushInsn .v3` byte-for-byte
    with zero quadratic `ByteArray.push` WHNF overhead. -/
def encodeSbpfV3Insns (insns : List Insn) : ByteArray :=
  let bytes := insns.flatMap fun i =>
    match encodeInsnRaw .v3 0 i with
    | (w, none)    => rawWordBytesList w
    | (w, some w') => rawWordBytesList w ++ rawWordBytesList w'
  ByteArray.mk { toList := bytes }

/-- Full contract compilation pipeline (`ContractProg → CompiledSbpfContract`):
    1. Validates `checkArenaLayout prog.layout`,
    2. Allocates contract variables across callee-saved `r7..r8` and `≤ 4,096 B` stack frame slots,
    3. Compiles high-level logic & weaves all `spliceCall` regions inline (`checkSliceCallSite`,
       `FactCtx.checkPreconds`, `checkSpliceWeave`),
    4. Checks `checkResourceBudget totalResources prog.cuBudget` (`totalCu ≤ cuBudget ∧ stackBytes ≤ 4096`),
    5. Emits raw `sBPFv3` `.text` bytecode via `Trjitt.Sbpf.Encode.pushInsn .v3`. -/
def compileContractSbpf (prog : ContractProg)
    (usableCalleeRegs : List Reg := [7, 8]) :
    Except SpliceCompileError CompiledSbpfContract := do
  unless checkArenaLayout prog.layout do
    throw .invalidArenaLayout
  let alloc := allocContractVars prog.numVars usableCalleeRegs
  let (bodyInsns, finalCtx, bodyRb) ← compileStmSbpf prog alloc prog.body [] []
  -- Prologue initializes `r9 := VADDR_HEAP_V3`; epilogue sets `r0 := 0; exit` (`3` insns = `3` CUs).
  let fullInsns := [.lddw 9 VADDR_HEAP_V3] ++ bodyInsns ++ [.alu64Imm .mov 0 0, .exit]
  let totalRb : ResourceBound := {
    cuBound    := 1 + bodyRb.cuBound + 2
    stackBytes := bodyRb.stackBytes }
  unless checkResourceBudget totalRb prog.cuBudget do
    throw (.budgetExceeded totalRb.cuBound prog.cuBudget totalRb.stackBytes)
  let text := encodeSbpfV3Insns fullInsns
  return { insns := fullInsns, text, finalCtx, resources := totalRb, alloc }

/-- Structurally-recursive (`Nat`-fuel, `0` `WellFounded.fix`!) instruction decoder & Agave 4.x
    static register/jump/opcode verifier so in-kernel `rfl` / `decide +kernel` binary certificates
    reduce in milliseconds without `Acc.rec` WHNF blowup! -/
def verifyDecodeStructuralLoop (ver : Version) (text : ByteArray) (numSlots : Nat)
    (permissive : Bool) :
    Nat → Nat → Array (Option Insn) → Except VerifyError (Array (Option Insn))
  | 0, pc, insns =>
    if pc < numSlots then .error (.invalidOpcode pc 0) else .ok insns
  | fuel + 1, pc, insns =>
    if pc < numSlots then
      match decodeAtWithMode ver text pc permissive with
      | .error e => .error e
      | .ok insn =>
        match readRawWord text pc with
        | none => .error (.invalidOpcode pc 0)
        | some w =>
          match checkRegistersRaw ver pc w insn with
          | .error e => .error e
          | .ok () =>
            match checkInsnStaticWithMode ver pc numSlots insn permissive with
            | .error e => .error e
            | .ok () =>
              verifyDecodeStructuralLoop ver text numSlots permissive fuel
                (pc + insn.slots) (insns.set! pc (some insn))
    else
      .ok insns

/-- **Exact Equivalence with `Trjitt.Sbpf.verifyDecodeLoopWithMode`:**
    Whenever `numSlots - pc ≤ fuel`, `verifyDecodeStructuralLoop` returns the exact same result as
    `Trjitt.Sbpf.verifyDecodeLoopWithMode`! -/
theorem verifyDecodeStructuralLoop_eq_wf (ver : Version) (text : ByteArray) (numSlots : Nat)
    (permissive : Bool) :
    ∀ (fuel pc : Nat) (insns : Array (Option Insn)),
      numSlots - pc ≤ fuel →
      verifyDecodeStructuralLoop ver text numSlots permissive fuel pc insns =
        verifyDecodeLoopWithMode ver text numSlots pc insns permissive := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc insns hle
    have hnot : ¬ (pc < numSlots) := by omega
    unfold verifyDecodeStructuralLoop
    conv => rhs; unfold verifyDecodeLoopWithMode
    simp [hnot]
  | succ f ih =>
    intro pc insns hle
    unfold verifyDecodeStructuralLoop
    conv => rhs; unfold verifyDecodeLoopWithMode
    by_cases hlt : pc < numSlots
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      cases decodeAtWithMode ver text pc permissive with
      | error _ => rfl
      | ok insn =>
        dsimp only
        cases readRawWord text pc with
        | none => rfl
        | some w =>
          dsimp only
          cases checkRegistersRaw ver pc w insn with
          | error _ => rfl
          | ok _ =>
            dsimp only
            cases checkInsnStaticWithMode ver pc numSlots insn permissive with
            | error _ => rfl
            | ok _ =>
              dsimp only
              have hpos := insn.slots_pos
              exact ih (pc + insn.slots) (insns.set! pc (some insn)) (by omega)
    · simp [hlt]

/-- $O(N)$ structurally-recursive streaming `sBPFv3` byte-list decoder & static validator:
    walks `text.data.toList` in one linear pass (avoiding $O(N^2)$ `ByteArray.get! (pc * 8)` list
    traversals and `Array.set!` list copies during in-kernel WHNF certificate evaluation) while
    executing `Trjitt.Sbpf.decodeAtWithMode .v3`, `checkRegistersRaw .v3`, and
    `checkInsnStaticWithMode .v3` on every slot. -/
def verifyDecodeStreamV3Loop (fullText : ByteArray) (numSlots pc : Nat) :
    List UInt8 → Except VerifyError (List (Option Insn))
  | [] => .ok []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    if b0 == 0x18 then
      match rest with
      | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest2 =>
        let mini := ByteArray.mk { toList := [b0, b1, b2, b3, b4, b5, b6, b7,
                                              c0, c1, c2, c3, c4, c5, c6, c7] }
        match decodeAtWithMode .v3 mini 0 true, readRawWord mini 0 with
        | .ok insn, some w =>
          match checkRegistersRaw .v3 pc w insn with
          | .error e => .error e
          | .ok () =>
            match checkInsnStaticWithMode .v3 pc numSlots insn true with
            | .error e => .error e
            | .ok () =>
              match verifyDecodeStreamV3Loop fullText numSlots (pc + 2) rest2 with
              | .error e => .error e
              | .ok tl   => .ok (some insn :: none :: tl)
        | .error e, _ => .error e
        | _, none     => .error (.invalidOpcode pc b0)
      | _ => .error (.truncatedLddw pc)
    else
      let mini := ByteArray.mk { toList := [b0, b1, b2, b3, b4, b5, b6, b7] }
      let decRes :=
        if b0 == 0x85 && ((b1 >>> 4) &&& 0x0F) == 1 then
          decodeAtWithMode .v3 fullText pc true
        else
          decodeAtWithMode .v3 mini 0 true
      match decRes, readRawWord mini 0 with
      | .ok insn, some w =>
        match checkRegistersRaw .v3 pc w insn with
        | .error e => .error e
        | .ok () =>
          match checkInsnStaticWithMode .v3 pc numSlots insn true with
          | .error e => .error e
          | .ok () =>
            match verifyDecodeStreamV3Loop fullText numSlots (pc + 1) rest with
            | .error e => .error e
            | .ok tl   => .ok (some insn :: tl)
      | .error e, _ => .error e
      | _, none     => .error (.invalidOpcode pc b0)
  | _ => .error .unalignedText
termination_by structural bytes => bytes

/-- Verify a compiled contract's raw `.text` bytes through `Trjitt`'s Agave 4.x `sBPFv3`
    decoder, raw-register checker, static operand/jump checker, and leader validator using
    100% structural recursion (`0` `WellFounded.fix`)! -/
def verifyCompiledContractV3 (c : CompiledSbpfContract) : Except VerifyError VerifiedProgram := do
  let byteList := c.text.data.toList
  let byteLen := byteList.length
  if byteLen == 0 then throw .emptyProgram
  if byteLen % 8 != 0 then throw .unalignedText
  let numSlots := byteLen / 8
  let insnList ← verifyDecodeStreamV3Loop c.text numSlots 0 byteList
  let insns : Array (Option Insn) := { toList := insnList }
  let initLeaders : Array Bool := ({ toList := List.replicate numSlots false } : Array Bool).set! 0 true
  let isLeader ← verifyMarkLeadersLoopWithMode numSlots insns true numSlots 0 initLeaders
  return {
    version   := .v3
    entryPc   := 0
    numSlots
    insns
    isLeader
    blocks    := #[]
    pcToBlock := #[]
    cfg       := {} }

/-- Construct a canonical initial `sBPFv3` `VmState` with `initHeap` loaded at `0x3_0000_0000`,
    `frameBytes`-byte stack frame (`fp = 0x2_0000_0000 + frameBytes`), and `cuLimit` compute units. -/
def mkContractVmState (initHeap : ByteArray) (cuLimit : Nat)
    (frameBytes : Nat := SOLANA_MAX_FRAME_BYTES) : VmState :=
  let fpAddr : UInt64 := VADDR_STACK_V3 + UInt64.ofNat frameBytes
  let regs : Array UInt64 :=
    { toList := [0, VADDR_INPUT_V3, 0, 0, 0, 0, 0, 0, 0, 0, fpAddr] }
  let stackRegion : MemRegion := {
    vaddr := VADDR_STACK_V3
    data := ByteArray.mk { toList := List.replicate frameBytes 0 }
    writable := true }
  let heapRegion : MemRegion := {
    vaddr := VADDR_HEAP_V3
    data := initHeap
    writable := true }
  let inputRegion : MemRegion := {
    vaddr := VADDR_INPUT_V3
    data := ByteArray.empty
    writable := true }
  let rodataRegion : MemRegion := {
    vaddr := VADDR_RODATA_V3
    data := ByteArray.empty
    writable := false }
  { regs
    pc     := 0
    cu     := Int64.ofNat cuLimit
    frames := #[]
    mem    := { rodata := rodataRegion, stack := stackRegion, heap := heapRegion, input := inputRegion } }

/-- Execute a `CompiledSbpfContract` end-to-end on `Trjitt.Sbpf.runFuel` with
    `Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler` (real FIPS 180-4 SHA-256!), returning
    `(r0Status, outHeapBytes, consumedCu)`. -/
def runCompiledContractV3 (c : CompiledSbpfContract) (initHeap : ByteArray)
    (cuLimit : Nat) (fuel : Nat := 512) : Option (UInt64 × ByteArray × Nat) :=
  match verifyCompiledContractV3 c with
  | .error _ => none
  | .ok vprog =>
    let scfg := SyscallCfg.ofProgram vprog
    let frameSz := max 64 c.resources.stackBytes
    let st0 := mkContractVmState initHeap cuLimit frameSz
    match runFuel vprog (solanaBuiltinSyscallHandler scfg) fuel st0 with
    | .halt .ok stEnd =>
      let remCu := stEnd.cu.toInt.toNat
      some (stEnd.getReg 0, stEnd.mem.heap.data, cuLimit - remCu)
    | _ => none

end Sinter.Splice
