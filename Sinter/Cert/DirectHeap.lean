/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.AllocatorProofs
import Sinter.Cert.CheckNative

/-! Address refinement and trust-boundary tests for closed Perceus images. -/
set_option autoImplicit false
namespace Sinter.Cert.DirectHeap
open Sinter.Ir Sinter.Runtime Sinter.Perceus Sinter.Backend Sinter.Ir.Slab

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
  exact ⟨LowerBuf.finish_push _ _, rfl, LowerBuf.finish_push _ _,
    rfl, rfl⟩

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
      fx.size == x.size && fa.size == a.size && bx.length == 14 && ba.length == 24 &&
      checkNativeModuleX64 foreignWords x wx && checkNativeModuleArm64 foreignWords a wa &&
      !checkNativeModuleX64 foreignWords fx wx && !checkNativeModuleArm64 foreignWords fa wa
    | _, _ => false) = true := by decide +kernel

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
    a load = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0xf94001a3).view) ∧
    a store = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0xf90015a3).view) := by decide +kernel

/-- Byte refinement includes signed extension and truncation on store. -/
theorem direct_byte (v : ArenaView) (idx : UInt64) (disp : UInt32) (x : UInt64)
    (z : Bool) (wf : v.wf = true) {k : Nat} (mask : v.maskPow2Minus1.toNat = 2^k - 1)
    (fits : idx.toNat + disp.toNat + 1 ≤ v.byteLen.toNat) :
    let off := idx.toNat + disp.toNat
    let b := v.bytes.get! off
    v.maskedOff idx disp = off ∧ off < v.bytes.size ∧
    v.readMasked .w8 z idx disp =
      (if z then b.toUInt64 else (Int8.ofBitVec b.toBitVec).toInt64.toUInt64) ∧
    v.writeMasked .w8 idx disp x = {v with bytes := v.bytes.set! off x.toUInt8} := by
  have bound := v.maskedOff_in_bounds wf idx disp .w8
  simp only [ArenaView.wf, Bool.and_eq_true, decide_eq_true_eq] at wf
  have cap := wf.2
  have small := v.byteLen.toNat_lt
  have pos : 0 < 2^k := Nat.two_pow_pos k
  have addr : v.maskedOff idx disp = idx.toNat + disp.toNat := by
    rw [ArenaView.maskedOff, UInt64.toNat_and, UInt64.toNat_add, UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega), mask, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [addr] at bound
  have lt : idx.toNat + disp.toNat < v.bytes.size := bound
  exact ⟨addr, lt, by simp [ArenaView.readMasked, addr], by simp [ArenaView.writeMasked, addr, lt]⟩

/-- Raw floating values are transferred as untouched 64-bit patterns.
    Exercise high register codes, signed/unsigned loads, displacements
    beyond the AA64 scaled immediate and the first excluded byte. -/
theorem direct_byte_encodings :
    let plan : AllocPlan := ⟨3, 0, 0, 0, #[.physGpr 1, .erased, .physGpr 2], []⟩
    let x := fun sl => (X64.heapBodySlot? sampleValidFunc plan #[] 0 sl).map Encoding.view
    let a := fun sl => (Arm64.heapBodySlot? sampleValidFunc plan #[] 0 sl).map Encoding.view
    let l := fun z d => SinterSlot.sliceLoad .w8 z 2 0 0 1 d
    let s := SinterSlot.sliceStore .w8 3 0 0 2 1 24
    x (l true 0) = some [0x47,0x0f,0xb6,0x2c,0x23] ∧
    x (l false 32767) = some [0x4f,0x0f,0xbe,0xac,0x23,0xff,0x7f,0,0] ∧
    x s = some [0x47,0x88,0x6c,0x23,24] ∧
    a (l true 0) = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0x394001a3).view) ∧
    a (l false 0) = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0x394001a3).view ++
      (Encoding.word 0x93401c63).view) ∧
    a s = some ((Encoding.word 0x8b02020d).view ++ (Encoding.word 0x390061a3).view) ∧
    a (l true 32767) = some ((Encoding.word 0xd28fffee).view ++
      (Encoding.word 0x8b0e004d).view ++ (Encoding.word 0x8b0d020d).view ++ (Encoding.word 0x394001a3).view) ∧
    directAccess .w8 0 32768 = false ∧ directAccess .w64 0 32767 = true ∧
    directAccess .w128 0 0 = false := by decide +kernel

/-- Worklist words keep precisely the normal address calculation. -/
theorem other_views_masked (fn : SinterFunc) (p : AllocPlan) (f : Array Nat) (pc : Nat)
    (w : MemWidth) (zext : Bool) (vid : UInt16) (d i t t' : VReg) (off : UInt32) (other : vid ≠ 0) :
    let l := SinterSlot.sliceLoad w zext d vid i t off
    let s := SinterSlot.sliceStore w t' vid i d t off
    X64.heapBodySlot? fn p f pc l = X64.emitBodySlot? fn p f pc l ∧
    X64.heapBodySlot? fn p f pc s = X64.emitBodySlot? fn p f pc s ∧
    Arm64.heapBodySlot? fn p f pc l = Arm64.emitBodySlot? fn p f pc l ∧
    Arm64.heapBodySlot? fn p f pc s = Arm64.emitBodySlot? fn p f pc s := by
  have no : directAccess w vid off = false := by
    cases h : directAccess w vid off with
    | false => rfl
    | true => exact (other (directAccess_view h).2.1).elim
  simp only [X64.heapBodySlot?, Arm64.heapBodySlot?, X64.heapBodySlotWith?,
    Arm64.heapBodySlotWith?, X64.emitBodySlot?, Arm64.emitBodySlot?, no,
    Bool.not_false, ↓reduceIte, and_self]
  exact ⟨rfl, rfl, trivial⟩

/-- The heap bases do not occur in either allocation bank. A plan using
    index nine is valid for normal x86 but rejected by the heap checker. -/
theorem tooth_pinned_register_refused :
    let p : AllocPlan := ⟨10, 0, 0, 0, #[.physGpr 9, .erased, .physGpr 1, .erased, .physGpr 2], []⟩
    (∀ i : Fin 9, X64.physGprOf i.val.toUInt8 ≠ X64.r11) ∧
    (∀ i : Fin 16, Arm64.physGprOf i.val.toUInt8 ≠ Arm64.heapBase) ∧
    checkAllocNonAliasing sampleValidFunc p 10 = true ∧
    checkAllocNonAliasing sampleValidFunc p 9 = false := by decide +kernel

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

/-- With the overflow trap taken before the store, the increment cannot
    modify the constructor tag or the scan count in the upper half. -/
theorem retain_header (h : UInt64) (room : h.toUInt32 ≠ 0xffffffff) :
    (h + 1).toUInt32 = h.toUInt32 + 1 ∧ ((h + 1) >>> 32) = (h >>> 32) := by
  have small : h.toNat % 2^32 ≠ 4294967295 := by
    intro e
    apply room
    exact UInt32.toNat_inj.mp e
  have bound := h.toNat_lt
  have next : (h + 1).toNat = h.toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, next, UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
    omega
  · apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, next,
      show 2 ^ ((32 : UInt64).toNat % 64) = (4294967296 : Nat) from rfl]
    omega

/-- Both templates have one exit after the final store. The overflow
    test branches over exactly one trap on the ordinary counted path. -/
theorem retain_encodings :
    let p : AllocPlan := ⟨1,0,0,0,#[.physGpr 0,.erased],[]⟩
    (X64.retainWord p 0 1).view =
      [0x40,0xf6,0xc3,1,0x75,0x20,0x48,0x81,0xfb,0x80,0,0,0,0x72,0x17,
       0x49,0x8b,0x14,0x1b,0x85,0xd2,0x74,0x0f,0x83,0xfa,0xff,0x75,2,
       0x0f,0x0b,0x48,0x8d,0x52,1,0x49,0x89,0x14,0x1b] ∧
    (Arm64.retainWord p 0 1).view =
      ([0xf240003f,0x54000161,0xf102003f,0x54000123,0x8b01020f,0xf94001ee,0x340000ce,
        0x310005df,0x54000041,0xd4200020,0x910005ce,0xf90001ee] : List UInt32).flatMap
          (fun op => (Encoding.word op).view) := by decide +kernel

/-- No name, procedure number or witness can authorize a modified helper. -/
theorem retain_refused {m : SinterModule} {id : UInt16}
    (other : m.funcs[id.toNat]? ≠ some dupValFunc) : isRetain m id = false :=
  Bool.eq_false_iff.mpr (fun h => other (isRetain_exact h))

end Sinter.Cert.DirectHeap
