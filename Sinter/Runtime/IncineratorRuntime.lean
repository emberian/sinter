/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorGc
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-!
# Segmented Perceus and tracing runtime

The first ABI argument is one Mach arena view. Slot offsets name the
eight-byte constructor header, followed by pointer fields then scalar data.
Class sizes include this word. The tail outside each class's capacity is
reserved in both allocation and ownership maps, so it survives every sweep.
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

namespace Sinter.Runtime.IncineratorRuntime

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorGc
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host
open Trjitt.FastByteSlab

abbrev SizeClass := Fin 6
def stride (c : SizeClass) : Nat := 2 ^ (c.val + 4)
def payloadOff (c : SizeClass) : Nat := max 1024 (stride c)
def capacity (c : SizeClass) : Nat := (32768 - payloadOff c) / stride c
def sizeClassOfBytes (n : Nat) : Option SizeClass :=
  if n ≤ 16 then some 0 else if n ≤ 32 then some 1 else
  if n ≤ 64 then some 2 else if n ≤ 128 then some 3 else
  if n ≤ 256 then some 4 else if n ≤ 512 then some 5 else none

def offset (c : SizeClass) (i : Nat) := payloadOff c + i * stride c

theorem class_examples :
    [16,17,33,65,129,257,513].map sizeClassOfBytes =
      [some 0,some 1,some 2,some 3,some 4,some 5,none] ∧
    [0,1,2,3,4,5].map capacity = [1984,992,496,248,124,62] ∧
    offset 5 61 + stride 5 = 32768 := by decide +kernel

theorem routes_least (n : Nat) (c : SizeClass) (hit : sizeClassOfBytes n = some c) :
    n ≤ stride c ∧ ∀ d : SizeClass, n ≤ stride d → c ≤ d := by
  have prior : ∀ a b : SizeClass, b < a → stride b ≤ stride a / 2 := by decide +kernel
  have fits : n ≤ stride c ∧ (c = 0 ∨ stride c / 2 < n) := by
    unfold sizeClassOfBytes at hit
    repeat' split at hit
    all_goals cases hit
    · rw [show stride 0 = 16 from rfl]; exact ⟨by omega, .inl rfl⟩
    · rw [show stride 1 = 32 from rfl]; omega
    · rw [show stride 2 = 64 from rfl]; omega
    · rw [show stride 3 = 128 from rfl]; omega
    · rw [show stride 4 = 256 from rfl]; omega
    · rw [show stride 5 = 512 from rfl]; omega
  refine ⟨fits.1, fun d hd => ?_⟩
  by_cases h : d < c
  · have le := prior c d h
    rcases fits.2 with rfl | lo
    · exact Fin.zero_le _
    · omega
  · exact Nat.le_of_not_lt h

theorem slot_bounds (c : SizeClass) (i : Nat) (hi : i < capacity c) :
    1024 ≤ offset c i ∧ offset c i % stride c = 0 ∧
    offset c i + stride c ≤ 32768 ∧ i < 2048 := by
  have geometry : ∀ k : SizeClass, 1024 ≤ payloadOff k ∧
      payloadOff k % stride k = 0 ∧ offset k (capacity k) ≤ 32768 ∧ capacity k ≤ 1984 :=
    by decide +kernel
  obtain ⟨lo, aligned, stop, cap⟩ := geometry c
  have le := Nat.mul_le_mul_right (stride c) hi
  rw [Nat.succ_mul] at le
  unfold offset at *
  exact ⟨by omega, by rw [Nat.add_mul_mod_self_right, aligned], by omega, by omega⟩

theorem segments_disjoint (a b : Nat) (c d : SizeClass) (i j : Nat)
    (hab : a < b) (hi : i < capacity c) (hj : j < capacity d) :
    a * 32768 + offset c i + stride c ≤ b * 32768 + offset d j := by
  have first := (slot_bounds c i hi).2.2.1
  have := (slot_bounds d j hj).1
  omega

theorem slot_roundtrip (b : UInt64) (aligned : b.toNat % 32768 = 0)
    (c : SizeClass) (i : Nat) (hi : i < capacity c) :
    payloadIndex? (slotAddr b (payloadOff c) (c.val + 4) i) (payloadOff c) (c.val + 4) =
      some i := by
  obtain ⟨_, _, stop, small⟩ := slot_bounds c i hi
  apply payloadIndex_slotAddr _ _ _ _ aligned small
  rw [Nat.shiftLeft_eq, Nat.succ_mul, ← Nat.add_assoc]
  exact stop

#trjitt_verify_axioms class_examples
#trjitt_verify_axioms routes_least
#trjitt_verify_axioms slot_bounds
#trjitt_verify_axioms segments_disjoint
#trjitt_verify_axioms slot_roundtrip

theorem routes_none_iff (n : Nat) : sizeClassOfBytes n = none ↔ 512 < n := by
  unfold sizeClassOfBytes
  repeat' split
  all_goals simp <;> omega

theorem slots_disjoint (c : SizeClass) (i j : Nat) (earlier : i < j) :
    offset c i + stride c ≤ offset c j := by
  have le := Nat.mul_le_mul_right (stride c) earlier
  rw [Nat.succ_mul] at le
  unfold offset
  omega

/-- Segment-local indexing is independent of the alignment of the whole
    pool to any larger power of two. -/
theorem segment_view_index (v : ArenaView) (mask : v.maskPow2Minus1 = 32767)
    (b : UInt64) (aligned : b.toNat % 32768 = 0) (c : SizeClass) (i : Nat)
    (hi : i < capacity c) :
    v.maskedOff (slotAddr b (payloadOff c) (c.val + 4) i) 0 = offset c i := by
  have stop := (slot_bounds c i hi).2.2.1
  have pos : 0 < stride c := Nat.two_pow_pos _
  have bound := b.toNat_lt
  simp only [ArenaView.maskedOff, mask, show (0 : UInt32).toUInt64 = 0 from rfl,
    UInt64.add_zero, UInt64.toNat_and, show (32767 : UInt64).toNat = 2^15-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, slotAddr, Nat.shiftLeft_eq]
  change (UInt64.ofNat (b.toNat + payloadOff c + i * stride c)).toNat % 32768 = _
  unfold offset at *
  rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  omega

/-- Sentinel bits outside the class capacity can never become candidates
    for allocation after a sweep, even with an empty mark bitmap. -/
theorem reserved_survive (s : Segment) (c : SizeClass)
    (reserved : ∀ i, capacity c ≤ i → i < 2048 →
      s.isAllocated i = true ∧ s.isOwned i = true) (i : Nat)
    (lo : capacity c ≤ i) (hi : i < 2048) :
    (sweepSegmentBitwise s).isAllocated i = true ∧
    (sweepSegmentBitwise s).isOwned i = true := by
  obtain ⟨a, p⟩ := reserved i lo hi
  constructor
  · rw [sweepSegmentBitwise_preserves_perceus_and_marked s i hi, a, p]
    rfl
  · simp only [Segment.isOwned, sweepSegmentBitwise, Segment.ofWords]
    exact p

#trjitt_verify_axioms routes_none_iff
#trjitt_verify_axioms slots_disjoint
#trjitt_verify_axioms segment_view_index
#trjitt_verify_axioms reserved_survive

/-! ## Native procedures

Metadata offsets are byte displacements from the start of view 0. The host
sets the template (tag and pointer count, initial RC one) before allocation.
All branches to the refill return precede every store.
-/

private def types (n : Nat) (tokens : List VReg) : Array ValTy :=
  ((List.range n).map fun i => if tokens.contains i.toUInt16 then ValTy.tok else .i64).toArray

def allocFast : SinterFunc :=
  let guardOps : Array SinterSlot := #[
    .const64 .i64 63 0xffffffff, .const64 .i64 2 0, .const64 .i64 3 allOnes,
    .sliceLoad .w64 true 4 0 2 1 784, .aluImm .add64 5 0 4, .cmp .ne false 6 4 5,
    .sliceLoad .w64 true 7 0 2 1 768, .alu .xor64 8 7 63, .cmp .eq false 9 8 2,
    .alu .or64 10 6 9, .sliceLoad .w64 true 12 0 2 1 776,
    -- Only the low 32 summary bits describe allocation words.
    .aluImm .lshr64 61 7 32, .alu .or64 62 10 61,
    .aluImm .lshr64 58 12 11, .alu .or64 59 62 58, .brCond 59 4 0 0 1 0 0 1]
  -- Pass (word, available bits) to the common install block.
  let scan : Array SinterSlot := #[
    -- The cursor names a slot, so 64 advances to word one, bit zero.
    .aluImm .and64 60 12 63, .aluImm .lshr64 13 12 6,
    .aluImm .shl64 14 13 3, .sliceLoad .w64 true 15 0 14 11 0,
    .alu .xor64 16 15 3, .alu .shl64 17 3 60, .alu .and64 18 16 17,
    .brCond 18 3 1 2 2 0 0 11]
  let fallback : Array SinterSlot := #[
    .alu .ctz64 20 8 8, .aluImm .shl64 21 20 3,
    .sliceLoad .w64 true 22 0 21 19 0, .alu .xor64 23 22 3,
    -- A stale summary can select a full word. Never install from ctz(0).
    .brCond 23 3 3 2 4 0 0 19]
  let install : Array SinterSlot := #[
    .alu .ctz64 27 25 25, .const64 .i64 28 1, .alu .shl64 29 28 27,
    .aluImm .shl64 30 24 3, .sliceLoad .w64 true 31 0 30 26 0,
    .alu .or64 32 31 29, .sliceStore .w64 33 0 30 32 26 0,
    .cmp .eq false 34 32 3, .alu .shl64 35 34 24, .alu .or64 36 7 35,
    .sliceStore .w64 37 0 2 36 33 768,
    .sliceLoad .w64 true 38 0 30 37 256, .alu .or64 39 38 29,
    .sliceStore .w64 40 0 30 39 37 256,
    .sliceLoad .w64 true 41 0 2 40 792, .cmp .ugt false 42 41 28,
    .select .i64 43 42 29 2, .sliceLoad .w64 true 44 0 30 40 512,
    .alu .or64 45 44 43, .sliceStore .w64 46 0 30 45 40 512,
    .aluImm .shl64 47 24 6, .alu .or64 48 47 27, .aluImm .add64 49 48 1,
    .aluImm .and64 50 49 2047, .sliceStore .w64 51 0 2 50 46 776,
    .alu .shl64 52 48 4, .sliceLoad .w64 true 53 0 2 51 808, .alu .add64 54 52 53,
    .sliceLoad .w64 true 55 0 2 51 800, .sliceStore .w64 56 0 54 55 51 0,
    .ret .i64 54 56]
  SinterFunc.ofSlots "sinter_incin_alloc_fast" 1 .i64
    (types 64 [1,11,19,26,33,37,40,46,51,56,57])
    #[{ startOp := 0, endOp := 16, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 16, endOp := 24, paramsOff := 0, paramsCnt := 0, tokParam := 11 },
      { startOp := 24, endOp := 29, paramsOff := 0, paramsCnt := 0, tokParam := 19 },
      { startOp := 29, endOp := 60, paramsOff := 5, paramsCnt := 2, tokParam := 26 },
      { startOp := 60, endOp := 61, paramsOff := 0, paramsCnt := 0, tokParam := 57 }]
    (guardOps ++ scan ++ fallback ++ install ++ #[.ret .i64 3 57])
    #[0,13,18,20,23,24,25]

private def leaf (name : String) (arity : UInt8) (tys : Array ValTy)
    (ops : Array SinterSlot) : SinterFunc :=
  SinterFunc.ofSlots name arity .i64 tys
    #[{ startOp := 0, endOp := ops.size.toUInt32, paramsOff := 0,
        paramsCnt := arity, tokParam := arity.toUInt16 }]
    ops (if arity == 0 then #[] else #[0])

-- The host supplies a validated, exclusively owned cell. The segment base
-- also works as index zero under the view mask.
private def clearOwnership : Array SinterSlot := #[
  .const64 .i64 2 segBaseMask, .alu .and64 3 0 2, .alu .sub64 4 0 3,
  .sliceLoad .w64 true 5 0 3 1 808, .alu .sub64 6 4 5,
  .sliceLoad .w64 true 7 0 3 1 784, .alu .lshr64 8 6 7,
  .aluImm .lshr64 9 8 6, .aluImm .shl64 10 9 3, .const64 .i64 11 1,
  .alu .shl64 12 11 8, .const64 .i64 13 allOnes, .alu .xor64 14 12 13,
  .sliceLoad .w64 true 15 0 10 1 256, .alu .and64 16 15 14,
  .sliceStore .w64 17 0 10 16 1 256]

def freePerceus : SinterFunc :=
  leaf "sinter_incin_free_perceus" 1 (types 29 [1,17,20,25,27]) (clearOwnership ++ #[
    .sliceLoad .w64 true 18 0 10 17 0, .alu .and64 19 18 14, .sliceStore .w64 20 0 10 19 17 0,
    .alu .shl64 21 11 9, .alu .xor64 22 21 13, .sliceLoad .w64 true 23 0 3 20 768,
    .alu .and64 24 23 22, .sliceStore .w64 25 0 3 24 20 768,
    .sliceLoad .w64 true 26 0 10 25 512, .alu .and64 28 26 14,
    .sliceStore .w64 27 0 10 28 25 512, .ret .i64 8 27])

def promoteShared : SinterFunc :=
  leaf "sinter_incin_promote_shared" 1 (types 26 [1,17,19,25]) (clearOwnership ++ #[
    .const64 .i64 18 0, .sliceStore .w32 19 0 0 18 17 0,
    .sliceLoad .w64 true 20 0 3 19 792, .select .i64 21 20 12 18,
    .sliceLoad .w64 true 22 0 10 19 512, .alu .or64 23 22 21,
    .sliceStore .w64 25 0 10 23 19 512, .ret .i64 8 25])

-- Walk high to low so the accumulated summary uses one shift per word.
-- Keeping a single body also bounds certificate replay independently of
-- the number of words. Register 14 is the final mark-store token.
private def sweepKernel (retToken : VReg) : SinterFunc :=
  SinterFunc.ofSlots "sinter_incin_sweep_segment2048" 0 .i64
    (types 21 [0,6,13,14,19,20])
    #[{startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 0, tokParam := 0},
      {startOp := 4, endOp := 18, paramsOff := 2, paramsCnt := 2, tokParam := 6},
      {startOp := 18, endOp := 20, paramsOff := 6, paramsCnt := 0, tokParam := 19}]
    #[.const64 .i64 1 0, .const64 .i64 2 allOnes, .const64 .i64 3 31,
      .br 1 0 2 0,
      .observePt 160 6, .aluImm .shl64 7 4 3,
      .sliceLoad .w64 true 8 0 7 6 0, .sliceLoad .w64 true 9 0 7 6 256,
      .sliceLoad .w64 true 10 0 7 6 512, .alu .or64 11 9 10,
      .alu .and64 12 8 11, .sliceStore .w64 13 0 7 12 6 0,
      .sliceStore .w64 14 0 7 1 13 512, .cmp .eq false 15 12 2,
      .aluImm .shl64 16 5 1, .alu .or64 17 16 15, .aluImm .sub64 18 4 1,
      .brCond 4 1 4 2 2 6 0 14,
      .sliceStore .w64 20 0 1 17 19 768, .ret .i64 17 retToken]
    #[3,1,4,5,18,17]

def sweepSegment2048 : SinterFunc := sweepKernel 20
def runtime : SinterModule :=
  { funcs := #[allocFast, freePerceus, promoteShared, sweepSegment2048], entryFunc := 0 }

theorem module_wf : checkModuleWf runtime = true := by decide +kernel

/-- #tooth A return ignoring the summary write is refused. -/
theorem tooth_stale_summary :
    checkModuleWf { funcs := #[sweepKernel 19], entryFunc := 0 } = false := by decide +kernel

#trjitt_verify_axioms module_wf
#trjitt_verify_axioms tooth_stale_summary


-- A small guarded view suffices for this prefix of a segment. Using the
-- interpreter on the packed functions checks the token sequence, addresses
-- and actual field layout together.
private def fixture (phase : UInt64) : ArenaView :=
  let bytes := ByteArray.mk { toList := List.replicate 2064 0 }
  let bytes := baWriteU64LE bytes 784 5
  let bytes := baWriteU64LE bytes 792 phase
  let bytes := baWriteU64LE bytes 800 0x0002000a00000001
  let bytes := baWriteU64LE bytes 808 1024
  { basePtr := 0x18000, maskPow2Minus1 := 2047, byteLen := 2048, bytes }

private def invoke (v : ArenaView) (id : UInt16) (xs : List UInt64) : Option (UInt64 × ArenaView) :=
  -- Decode once for the 32-iteration sweep. The scalar predecoder
  -- uses word lists so kernel reduction need not replay hundreds of
  -- packed slab reads and byte-array rewrites per invocation.
  let m := { runtime with entryFunc := id }
  if id == 3 then
    match evalModulePredecoded 460 m xs #[v] with
    | some (r, [bytes]) => some (r, { v with bytes := ByteArray.mk ⟨bytes⟩ })
    | _ => none
  else
    -- Promotion uses a 32-bit RC store, outside the word evaluator.
    match evalModule 100 m xs #[v] with
    | some (.returned r vs _) => some (r, vs[0]!)
    | _ => none

-- The two native replays and the interpreter witnesses have disjoint
-- reduction graphs. Release each one before starting the next.
set_option Elab.async false

theorem packed_lifecycle :
    (do
      let (i, a) ← invoke (fixture 0) 0 [1]
      let (j, b) ← invoke a 0 [1]
      let (_, c) ← invoke b 2 [0x18000 + i]
      let (_, d) ← invoke c 3 []
      let (_, e) ← invoke d 1 [0x18000 + j]
      return [i, j, baReadU64LE b.bytes 256, baReadU64LE c.bytes 1024,
        baReadU64LE d.bytes 0, baReadU64LE d.bytes 1056, baReadU64LE e.bytes 0]) =
      some [1024,1056,3,0x0002000a00000000,2,0x0002000a00000001,0] := by decide +kernel

theorem black_promotion :
    (do
      let (i, a) ← invoke (fixture 2) 0 [1]
      let (_, b) ← invoke a 2 [0x18000 + i]
      let (_, c) ← invoke b 3 []
      return (baReadU64LE a.bytes 512, baReadU64LE b.bytes 256, baReadU64LE c.bytes 0,
        baReadU64LE c.bytes 512)) = some (1,0,1,0) := by decide +kernel

/-- #tooth Both the wrong size class and a full summary refuse allocation. -/
theorem tooth_wrong_class_or_full :
    let v := fixture 0
    (invoke v 0 [2]).map Prod.fst = some allOnes ∧
    (invoke { v with bytes := baWriteU64LE v.bytes 776 2048 } 0 [1]).map Prod.fst =
      some allOnes ∧
    (invoke { v with bytes := baWriteU64LE v.bytes 768 0xffffffff } 0 [1]).map Prod.fst =
      some allOnes := by decide +kernel

/-- #tooth Reject upper bits even if the cursor would find a free slot.
    Also refuse a stale low word that directs fallback to a full word. -/
theorem tooth_corrupt_high_summary_refused :
    let v := fixture 0
    let full := baWriteU64LE v.bytes 0 allOnes
    (invoke { v with bytes := baWriteU64LE full 768 0x1ffffffff } 0 [1]).map Prod.fst =
      some allOnes ∧
    (invoke { v with bytes := baWriteU64LE v.bytes 768 0x100000000 } 0 [1]).map Prod.fst =
      some allOnes ∧
    (invoke { v with bytes := full } 0 [1]).map Prod.fst = some allOnes := by decide +kernel

theorem cursor_fallback :
    let v := fixture 0
    let b := baWriteU64LE (baWriteU64LE v.bytes 776 63) 0 0x8000000000000001
    (invoke { v with bytes := b } 0 [1]).map Prod.fst = some 1056 := by decide +kernel

#trjitt_verify_axioms cursor_fallback
#trjitt_verify_axioms packed_lifecycle
#trjitt_verify_axioms black_promotion
#trjitt_verify_axioms tooth_wrong_class_or_full
#trjitt_verify_axioms tooth_corrupt_high_summary_refused

private def flip (code : ByteArray) : ByteArray :=
  ByteArray.mk { toList := code.data.toList.set 0 (code.get! 0 ^^^ 1) }

/-- #tooth Check the entire emission and reject a single flipped bit with the same witness. -/
theorem x64_certified :
    (match X64.emitModuleX64 runtime with
     | some (code, w) => checkNativeModuleX64 runtime code w &&
        !checkNativeModuleX64 runtime (flip code) w
     | none => false) = true := by decide +kernel

/-- #tooth A bit flip preserves AArch64 alignment but invalidates the certificate. -/
theorem arm64_certified :
    (match Arm64.emitModuleArm64 runtime with
     | some (code, w) => checkNativeModuleArm64 runtime code w &&
        !checkNativeModuleArm64 runtime (flip code) w
     | none => false) = true := by decide +kernel

#trjitt_verify_axioms x64_certified
#trjitt_verify_axioms arm64_certified

end Sinter.Runtime.IncineratorRuntime

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorRuntime
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

/-- Emit both images, refusing a stale witness, malformed module or dependent image. -/
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  unless checkModuleWf runtime do throw (IO.userError "invalid SSA")
  let some (x, xw) := X64.emitModuleX64 runtime | throw (IO.userError "x86 emission")
  let some (a, aw) := Arm64.emitModuleArm64 runtime | throw (IO.userError "ARM emission")
  unless checkNativeModuleX64 runtime x xw && checkNativeModuleArm64 runtime a aw do
    throw (IO.userError "native certificate")
  let ids := List.range runtime.funcs.size
  let elf := writeHostElf64So (ids.map fun i =>
    let off := xw.funcs[i]!.entryOff
    let stop := if i+1 < runtime.funcs.size then xw.funcs[i+1]!.entryOff else x.size
    { name := runtime.funcs[i]!.name, codeOff := off, size := stop-off }) x
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_incinerator.dylib" (ids.map fun i =>
    { name := runtime.funcs[i]!.name, codeOff := aw.funcs[i]!.entryOff }) a
  unless checkStandaloneHostElf64 elf && checkStandaloneMachO64 dylib do
    throw (IO.userError "dependent or invalid library")
  for i in ids do
    IO.println s!"{runtime.funcs[i]!.name} x86={xw.funcs[i]!.entryOff} arm={aw.funcs[i]!.entryOff}"
  IO.println s!"certified x86={x.size} arm={a.size} bytes"
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator.so" elf
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator.dylib" dylib
  return 0
