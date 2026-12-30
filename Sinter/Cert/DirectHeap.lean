/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative

/-! Address refinement and trust-boundary tests for closed Perceus images. -/
set_option autoImplicit false
namespace Sinter.Cert.DirectHeap
open Sinter.Ir Sinter.Runtime Sinter.Perceus Sinter.Backend Trjitt.FastByteSlab

/-- The real ANF helpers emit exactly the two scalar slot shapes selected
    by the native templates. Reads borrow the old token. Stores create the
    next token, including when the source aliases the index. -/
theorem anf_heap_slots (st : LowerSt) (ptr src : VReg) (disp : UInt32) :
    let (dst, rd) := (LowerM.emitHeapLoad ptr disp).run st
    let (_, wr) := (LowerM.emitHeapStore ptr src disp).run st
    rd.slots = st.slots.push (.sliceLoad .w64 true dst 0 ptr st.liveTok disp) ∧
    rd.liveTok = st.liveTok ∧
    wr.slots = st.slots.push (.sliceStore .w64 wr.liveTok 0 ptr src st.liveTok disp) ∧
    wr.liveTok = st.regTypes.size.toUInt16 ∧ wr.regTypes = st.regTypes.push .tok := by
  cases st
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms anf_heap_slots

/-- The full word must fit in the logical extent, excluding the guard.
    This covers control words as well as object words and computed offsets. -/
theorem direct_word (v : ArenaView) (idx : UInt64) (disp : UInt32) (x : UInt64)
    (wf : v.wf = true) {k : Nat} (mask : v.maskPow2Minus1.toNat = 2^k - 1)
    (fits : idx.toNat + disp.toNat + 8 ≤ v.byteLen.toNat) :
    let off := idx.toNat + disp.toNat
    v.maskedOff idx disp = off ∧ off + 8 ≤ v.bytes.size ∧
    v.readMasked .w64 true idx disp = baReadU64LE v.bytes off ∧
    v.writeMasked .w64 idx disp x = { v with bytes := baWriteU64LE v.bytes off x } := by
  have bound := v.maskedOff_in_bounds wf idx disp .w64
  simp only [ArenaView.wf, Bool.and_eq_true, decide_eq_true_eq] at wf
  have cap := wf.2
  have small := v.byteLen.toNat_lt
  have addr : v.maskedOff idx disp = idx.toNat + disp.toNat := by
    rw [ArenaView.maskedOff, UInt64.toNat_and, UInt64.toNat_add, UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega), mask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addr] at bound
  exact ⟨addr, bound, by simp [ArenaView.readMasked, addr], by simp [ArenaView.writeMasked, addr]⟩

#trjitt_verify_axioms direct_word

private theorem block_bound {b : SlabBlock} {bs : List SlabBlock} {n : Nat}
    (all : allBlocksInBounds n bs = true) (mem : b ∈ bs) : b.endAddr ≤ n := by
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at all
    rcases List.mem_cons.mp mem with rfl | rest
    · exact all.1.2
    · exact ih all.2 rest

/-- Obtain the word bound from the allocator invariant, including the
    header (word zero), the last payload and the minimum free-list cell. -/
theorem slab_word_fits (s : SlabModel) (v : ArenaView) (b : SlabBlock)
    (idx : UInt64) (disp : UInt32) (valid : checkSlabDisjoint s = true)
    (limit : s.heapLimit ≤ v.byteLen.toNat) (mem : b ∈ s.blocks)
    (base : idx.toNat = b.addr) (field : disp.toNat ≤ 8 * max 1 b.nfields) :
    idx.toNat + disp.toNat + 8 ≤ v.byteLen.toNat := by
  simp only [checkSlabDisjoint, Bool.and_eq_true, decide_eq_true_eq] at valid
  have h := block_bound valid.1.1.1.2 mem
  have hb := valid.1.1.1.1.2
  simp only [SlabBlock.endAddr, SlabBlock.byteSize, slabBlockBytes, beq_iff_eq] at h
  split at h <;> omega

#trjitt_verify_axioms slab_word_fits

/-- In the sandbox even an exact copy of a runtime symbol is ordinary SSA.
    Change only the word templates, keeping the public prologue, valid
    allocation, CFG, observations and return. Pad with NOPs to the precise
    original length, so rejection depends on comparing the bytes. -/
private def foreignWords : SinterModule :=
  { funcs := #[{ sampleValidFunc with name := "mach_alloc_obj" }], entryFunc := 0 }

set_option maxRecDepth 65536 in
theorem tooth_untrusted_heap_refused :
    (match X64.emitModuleX64 foreignWords, Arm64.emitModuleArm64 foreignWords with
    | some (x, wx), some (a, wa) =>
      let fn := foreignWords.funcs[0]!
      let px := wx.funcs[0]!.alloc
      let pa := wa.funcs[0]!.alloc
      let body := (fn.decodeAllSlots.getD []).take 3
      let bx := body.flatMap fun sl => ((X64.heapBodySlot? fn px #[0] 0 sl).map Encoding.view).getD []
      let ba := body.flatMap fun sl => ((Arm64.heapBodySlot? fn pa #[0] 0 sl).map Encoding.view).getD []
      let rx := (X64.emitTermSlot fn px #[0] #[] 0 false false (.ret .i64 4 3)).view
      let ra := (Arm64.emitTermSlot fn pa #[0] #[] 0 (.ret .i64 4 3)).view
      let hx := (X64.emitPrologue fn px).view ++ bx
      let ha := (Arm64.emitPrologue fn pa).view ++ ba
      let nx := List.replicate (x.size - hx.length - rx.length) (0x90 : UInt8)
      let na := (List.replicate ((a.size - ha.length - ra.length) / 4)
        ((Encoding.word 0xd503201f).view)).flatten
      let fx := ByteArray.mk (hx ++ nx ++ rx).toArray
      let fa := ByteArray.mk (ha ++ na ++ ra).toArray
      fx.size == x.size && fa.size == a.size && bx.length == 14 && ba.length == 20 &&
      checkNativeModuleX64 foreignWords x wx && checkNativeModuleArm64 foreignWords a wa &&
      !checkNativeModuleX64 foreignWords fx wx && !checkNativeModuleArm64 foreignWords fa wa
    | _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_untrusted_heap_refused

/-- Positive code shape with a high index register (R12 needs REX.X),
    a header load, a field store and an offset beyond disp8. -/
theorem direct_word_encodings :
    let plan : AllocPlan := ⟨3, 0, 0, 0, #[.physGpr 1, .erased, .physGpr 2], []⟩
    let x := fun sl => (X64.heapBodySlot? sampleValidFunc plan #[] 0 sl).map Encoding.view
    let a := fun sl => (Arm64.heapBodySlot? sampleValidFunc plan #[] 0 sl).map Encoding.view
    let load := SinterSlot.sliceLoad .w64 true 2 0 0 1 0
    let store := SinterSlot.sliceStore .w64 3 0 0 2 1 40
    x load = some [0x4f, 0x8b, 0x2c, 0x23] ∧
    x store = some [0x4f, 0x89, 0x6c, 0x23, 40] ∧
    x (.sliceLoad .w64 true 2 0 0 1 128) = some [0x4f, 0x8b, 0xac, 0x23, 128, 0, 0, 0] ∧
    a load = some ((Encoding.word 0xf8626a03).view) ∧
    a store = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0xf90015a3).view) := by decide +kernel

#trjitt_verify_axioms direct_word_encodings

/-- Worklist words keep precisely the normal address calculation. -/
theorem other_views_masked (fn : SinterFunc) (p : AllocPlan) (f : Array Nat) (pc : Nat)
    (vid : UInt16) (d i t t' : VReg) (off : UInt32) (other : vid ≠ 0) :
    let l := SinterSlot.sliceLoad .w64 true d vid i t off
    let s := SinterSlot.sliceStore .w64 t' vid i d t off
    X64.heapBodySlot? fn p f pc l = X64.emitBodySlot? fn p f pc l ∧
    X64.heapBodySlot? fn p f pc s = X64.emitBodySlot? fn p f pc s ∧
    Arm64.heapBodySlot? fn p f pc l = Arm64.emitBodySlot? fn p f pc l ∧
    Arm64.heapBodySlot? fn p f pc s = Arm64.emitBodySlot? fn p f pc s := by
  have no : heapWord vid off = false := by
    cases h : heapWord vid off with
    | false => rfl
    | true => exact (other (heapWord_view h).1).elim
  simp only [X64.heapBodySlot?, Arm64.heapBodySlot?, X64.heapBodySlotWith?,
    Arm64.heapBodySlotWith?, X64.emitBodySlot?, Arm64.emitBodySlot?, no,
    Bool.not_false, ↓reduceIte, and_self]
  exact ⟨rfl, rfl, trivial⟩

#trjitt_verify_axioms other_views_masked

/-- The heap bases do not occur in either allocation bank. A plan using
    index nine is valid for normal x86 but rejected by the heap checker. -/
theorem tooth_pinned_register_refused :
    let p : AllocPlan := ⟨10, 0, 0, 0, #[.physGpr 9, .erased, .physGpr 1, .erased, .physGpr 2], []⟩
    (∀ i : Fin 9, X64.physGprOf i.val.toUInt8 ≠ X64.r11) ∧
    (∀ i : Fin 16, Arm64.physGprOf i.val.toUInt8 ≠ Arm64.heapBase) ∧
    checkAllocNonAliasing sampleValidFunc p 10 = true ∧
    checkAllocNonAliasing sampleValidFunc p 9 = false := by decide +kernel

#trjitt_verify_axioms tooth_pinned_register_refused

set_option maxRecDepth 65536 in
/-- Last word of a queued block, using a real well-formed allocator view.
    The object ends exactly at the bump frontier. -/
theorem slab_word_witness :
    let v := (mkFreshHeapArenas)[0]!
    v.maskedOff 176 16 = 192 ∧
    v.writeMasked .w64 176 16 42 = { v with bytes := baWriteU64LE v.bytes 192 42 } := by
  let b : SlabBlock := ⟨176, 2, .queuedDrop 3 [152]⟩
  have fits := slab_word_fits sampleChainSlab (mkFreshHeapArenas)[0]! b 176 16
    rfl (by decide +kernel) (List.mem_cons_self ..) rfl (by exact of_decide_eq_true rfl)
  have h := direct_word (mkFreshHeapArenas)[0]! 176 16 42 mkFreshHeapArenas_wf.1
    (k := 12) rfl fits
  exact ⟨h.1, h.2.2.2⟩

#trjitt_verify_axioms slab_word_witness

end Sinter.Cert.DirectHeap
