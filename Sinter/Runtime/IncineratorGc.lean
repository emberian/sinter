/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem

/-!
# Non-moving hybrid segment collector

Slot numbers name stable payloads. The allocation, ownership and tracing bitmaps
are separate. A positive count belongs to one vat. Zero in an allocated cell
transfers responsibility to the tracer. All concurrency statements use atomic
interleavings of the operations below, including publication of barrier entries.
-/

set_option autoImplicit false

namespace Sinter.Runtime.IncineratorGc
open Sinter.Ir

/-! ## Segment geometry -/

def segOffsetMask : UInt64 := 0x7FFF
def segBaseMask : UInt64 := ~~~segOffsetMask
def segmentBase (ptr : UInt64) : UInt64 := ptr &&& segBaseMask

def roundUpPow2 (n : Nat) : Nat :=
  if n ≤ 8 then 8 else 1 <<< (Nat.log2 (n - 1) + 1)

/-- Offsets count bytes from the aligned segment start. The header table
    precedes the payload array and has its own stride. -/
def slotAddr (segBase : UInt64) (payloadOff slotShift idx : Nat) : UInt64 :=
  UInt64.ofNat (segBase.toNat + payloadOff + (idx <<< slotShift))

def addrToSlotIdx (ptr : UInt64) (payloadOff slotShift : Nat) : Nat :=
  (ptr.toNat - (segmentBase ptr).toNat - payloadOff) >>> slotShift

theorem samplePayload :
    slotAddr 0x18000 8192 5 511 = 0x1dfe0 ∧
    addrToSlotIdx 0x1dfe0 8192 5 = 511 ∧ roundUpPow2 17 = 32 := by decide +kernel

/-- #tooth The low mask returns only the offset. -/
theorem tooth_inverted_segment_mask :
    ((0x1dfe0 : UInt64) &&& segOffsetMask) = 0x5fe0 ∧
    segmentBase 0x1dfe0 = 0x18000 := by decide +kernel

/-- #tooth Dropping the final increment halves an exact class. -/
theorem tooth_halved_power_of_two :
    (1 <<< Nat.log2 (8 - 1) : Nat) = 4 ∧ 4 < 8 ∧ roundUpPow2 8 = 8 := by decide +kernel

theorem roundUpPow2_least (n : Nat) :
    n ≤ roundUpPow2 n ∧ 8 ≤ roundUpPow2 n ∧
    (∃ k : Nat, roundUpPow2 n = 2^k) ∧
    ∀ k : Nat, 8 ≤ 2^k → n ≤ 2^k → roundUpPow2 n ≤ 2^k := by
  unfold roundUpPow2
  split
  · exact ⟨by omega, Nat.le_refl _, ⟨3, rfl⟩, fun _ h _ => h⟩
  · rw [Nat.shiftLeft_eq, Nat.one_mul]
    have := Nat.lt_log2_self (n := n - 1)
    refine ⟨by omega, by omega, ⟨_, rfl⟩, ?_⟩
    intro k _ hk
    exact Nat.pow_le_pow_right (by decide) ((Nat.log2_lt (by omega : n - 1 ≠ 0)).2 (by omega))

theorem roundUpPow2_exact (k : Nat) (h : 8 ≤ 2^k) : roundUpPow2 (2^k) = 2^k :=
  Nat.le_antisymm ((roundUpPow2_least _).2.2.2 k h (Nat.le_refl _)) (roundUpPow2_least _).1

theorem segmentBase_spec (p : UInt64) :
    (segmentBase p).toNat = p.toNat / 32768 * 32768 := by
  have hhi : (segmentBase p).toNat >>> 15 = p.toNat >>> 15 := by
    unfold segmentBase
    rw [UInt64.toNat_and, Nat.shiftRight_and_distrib,
        show segBaseMask.toNat >>> 15 = 2^49 - 1 from rfl,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by
          rw [Nat.shiftRight_eq_div_pow]
          have := p.toNat_lt
          omega)]
  have hlo : (segmentBase p).toNat % 2^15 = 0 := by
    unfold segmentBase
    rw [← Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_and, Nat.and_assoc,
        show segBaseMask.toNat &&& (2^15 - 1) = 0 from rfl, Nat.and_zero]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hhi
  omega

theorem segmentBase_slotAddr (b : UInt64) (off shift i : Nat)
    (aligned : b.toNat % 32768 = 0) (fits : off + (i <<< shift) < 32768) :
    segmentBase (slotAddr b off shift i) = b := by
  apply UInt64.toNat_inj.mp
  have := b.toNat_lt
  rw [segmentBase_spec, slotAddr, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  generalize i <<< shift = d at *
  omega

theorem addrToSlotIdx_slotAddr (b : UInt64) (off shift i : Nat)
    (aligned : b.toNat % 32768 = 0) (fits : off + (i <<< shift) < 32768) :
    addrToSlotIdx (slotAddr b off shift i) off shift = i := by
  have := b.toNat_lt
  rw [addrToSlotIdx, segmentBase_slotAddr b off shift i aligned fits,
      slotAddr, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

/-- A raw shift rounds interior pointers down. Use this checked inverse
    when importing a pointer that has not already been validated. -/
def payloadIndex? (ptr : UInt64) (off shift : Nat) : Option Nat :=
  let i := addrToSlotIdx ptr off shift
  if i < 2048 ∧ off + ((i + 1) <<< shift) ≤ 32768 ∧
      ptr = slotAddr (segmentBase ptr) off shift i then some i else none

theorem payloadIndex_slotAddr (b : UInt64) (off shift i : Nat)
    (aligned : b.toNat % 32768 = 0) (hi : i < 2048)
    (fits : off + ((i + 1) <<< shift) ≤ 32768) :
    payloadIndex? (slotAddr b off shift i) off shift = some i := by
  have start : off + (i <<< shift) < 32768 := by
    rw [Nat.shiftLeft_eq, Nat.succ_mul] at fits
    rw [Nat.shiftLeft_eq]
    have := Nat.two_pow_pos shift
    omega
  unfold payloadIndex?
  rw [addrToSlotIdx_slotAddr _ _ _ _ aligned start, segmentBase_slotAddr _ _ _ _ aligned start]
  simp [hi, fits]

/-- #tooth A header address and a misaligned interior pointer are both refused. -/
theorem tooth_header_is_not_payload :
    payloadIndex? 0x18100 8192 5 = none ∧ payloadIndex? 0x1a001 8192 5 = none ∧
    payloadIndex? 0x1a000 8192 5 = some 0 := by decide +kernel

#trjitt_verify_axioms payloadIndex_slotAddr
#trjitt_verify_axioms tooth_header_is_not_payload
#trjitt_verify_axioms samplePayload
#trjitt_verify_axioms tooth_inverted_segment_mask
#trjitt_verify_axioms tooth_halved_power_of_two
#trjitt_verify_axioms roundUpPow2_least
#trjitt_verify_axioms roundUpPow2_exact
#trjitt_verify_axioms segmentBase_spec
#trjitt_verify_axioms segmentBase_slotAddr
#trjitt_verify_axioms addrToSlotIdx_slotAddr

/-! ## 32 allocation words and one summary word -/

def allOnes : UInt64 := 0xffffffffffffffff
def bit (x : UInt64) (i : Nat) : Bool := x.toBitVec.getLsbD i
def word (a : Array UInt64) (w : Nat) : UInt64 := a[w]?.getD 0
def testSlot (a : Array UInt64) (i : Nat) : Bool := bit (word a (i / 64)) (i % 64)

def putBit (x : UInt64) (i : Nat) (v : Bool) : UInt64 :=
  let mask := UInt64.ofBitVec (BitVec.twoPow 64 i)
  if v then x ||| mask else x &&& ~~~mask

def putSlot (a : Array UInt64) (i : Nat) (v : Bool) : Array UInt64 :=
  let w := i / 64
  a.setIfInBounds w (putBit (word a w) (i % 64) v)

def emptyWords : Array UInt64 := Array.replicate 32 0

private theorem bit_putBit (x : UInt64) {i j : Nat} (hi : i < 64) (hj : j < 64) (v : Bool) :
    bit (putBit x i v) j = if j = i then v else bit x j := by
  by_cases h : i = j
  · subst j
    cases v <;> simp [bit, putBit, hi]
  · cases v <;> simp [bit, putBit, hj, Ne.symm h]

theorem test_putSlot {a : Array UInt64} (ha : a.size = 32) {i : Nat}
    (hi : i < 2048) (v : Bool) (j : Nat) :
    testSlot (putSlot a i v) j = if j = i then v else testSlot a j := by
  unfold testSlot putSlot word
  simp only [Array.getElem?_setIfInBounds, ite_eq_left (show i / 64 < a.size by omega)]
  by_cases hw : i / 64 = j / 64
  · rw [ite_eq_left hw, Option.getD_some, bit_putBit _ (by omega) (by omega), hw]
    simp only [show (j % 64 = i % 64) = (j = i) by apply propext; omega]
  · rw [ite_eq_right hw, ite_eq_right (show j ≠ i by omega)]

def SummaryOK (a : Array UInt64) (s : UInt64) : Prop :=
  ∀ w, w < 64 → bit s w = (decide (w < 32) && (word a w == allOnes))

private def summarize (a : Array UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => putBit (summarize a n) n (word a n == allOnes)

private theorem summarize_spec (a : Array UInt64) (n : Nat) (hn : n ≤ 64) (w : Nat) (hw : w < 64) :
    bit (summarize a n) w = (decide (w < n) && (word a w == allOnes)) := by
  induction n with
  | zero => simp [summarize, bit]
  | succ n ih =>
    rw [summarize, bit_putBit _ (by omega) hw, ih (by omega)]
    by_cases h : w = n
    · subst w; simp
    · simp only [ite_eq_right h, show (w < n + 1) = (w < n) by apply propext; omega]

/-- The array extents and summary invariant are erased proofs. Allocation
    updates just one summary bit. Only bulk construction needs a full rebuild. -/
structure Segment where
  allocWords : Array UInt64
  perceusOwnedWords : Array UInt64
  markWords : Array UInt64
  fullSummary : UInt64
  cursor : Nat
  allocSize : allocWords.size = 32
  ownedSize : perceusOwnedWords.size = 32
  markSize : markWords.size = 32
  summary : SummaryOK allocWords fullSummary

def Segment.wf (s : Segment) : Prop :=
  s.allocWords.size = 32 ∧ s.perceusOwnedWords.size = 32 ∧ s.markWords.size = 32 ∧
  ∀ w, w < 64 → (bit s.fullSummary w = true ↔ w < 32 ∧ word s.allocWords w = allOnes)

theorem Segment.wellFormed (s : Segment) : s.wf := by
  refine ⟨s.allocSize, s.ownedSize, s.markSize, fun w hw => ?_⟩
  rw [s.summary w hw]
  simp

def Segment.ofWords (a p m : Array UInt64) (ha : a.size = 32) (hp : p.size = 32)
    (hm : m.size = 32) (cursor : Nat := 0) : Segment :=
  ⟨a, p, m, summarize a 32, cursor, ha, hp, hm, summarize_spec a 32 (by decide)⟩

def Segment.empty : Segment := Segment.ofWords emptyWords emptyWords emptyWords rfl rfl rfl
def Segment.isAllocated (s : Segment) := testSlot s.allocWords
def Segment.isMarked (s : Segment) := testSlot s.markWords
def Segment.isOwned (s : Segment) := testSlot s.perceusOwnedWords

theorem Segment.allocated_lt {s : Segment} {i : Nat} (h : s.isAllocated i = true) : i < 2048 := by
  by_cases hi : i < 2048
  · exact hi
  · have hw : s.allocWords.size ≤ i / 64 := by rw [s.allocSize]; omega
    simp [Segment.isAllocated, testSlot, word, Array.getElem?_eq_none hw, bit] at h

#trjitt_verify_axioms Segment.allocated_lt

def Segment.setAllocated (s : Segment) (i : Nat) (hi : i < 2048) (v : Bool) : Segment :=
  let a := putSlot s.allocWords i v
  let w := i / 64
  { s with
    allocWords := a
    allocSize := by simp [a, putSlot, s.allocSize]
    fullSummary := putBit s.fullSummary w (word a w == allOnes)
    summary := by
      intro j hj
      have hw : w < 32 := by unfold w; omega
      rw [bit_putBit _ (by omega) hj]
      by_cases h : j = w
      · subst j; simp [hw]
      · rw [ite_eq_right h, s.summary j hj]
        have he : word a j = word s.allocWords j := by
          unfold a putSlot word
          rw [Array.getElem?_setIfInBounds_ne (Ne.symm h)]
        rw [he] }

theorem Segment.isAllocated_set (s : Segment) (i : Nat) (hi : i < 2048) (v : Bool) (j : Nat) :
    (s.setAllocated i hi v).isAllocated j = if j = i then v else s.isAllocated j :=
  test_putSlot s.allocSize hi v j

def Segment.setMark (s : Segment) (i : Nat) (v : Bool) : Segment :=
  { s with markWords := putSlot s.markWords i v
           markSize := by simp [putSlot, s.markSize] }

def Segment.setOwned (s : Segment) (i : Nat) (v : Bool) : Segment :=
  { s with perceusOwnedWords := putSlot s.perceusOwnedWords i v
           ownedSize := by simp [putSlot, s.ownedSize] }

def freeMask (allocWord : UInt64) (cursorBit : Nat) : UInt64 :=
  if cursorBit < 64 then (~~~allocWord) &&& (allOnes <<< cursorBit.toUInt64) else 0

def tzcnt (mask : UInt64) : Nat := mask.toBitVec.ctz.toNat

theorem tzcnt_first (x : UInt64) (h : tzcnt x < 64) :
    bit x (tzcnt x) = true ∧ ∀ i, i < tzcnt x → bit x i = false := by
  refine ⟨BitVec.getLsbD_true_ctz_of_ne_zero ?_, fun _ hi => BitVec.getLsbD_false_of_lt_ctz hi⟩
  intro hz
  unfold tzcnt at h
  rw [hz, BitVec.ctz_zero] at h
  exact (Nat.lt_irrefl 64) h

private theorem freeMask_spec (x : UInt64) {c i : Nat} (hc : c < 64) (hi : i < 64) :
    bit (freeMask x c) i = true ↔ c ≤ i ∧ bit x i = false := by
  have hs : (c.toUInt64.toBitVec % 64).toNat = c := by
    change c.toUInt64.toNat % 64 = c
    rw [show c.toUInt64.toNat = c from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        Nat.mod_eq_of_lt hc]
  unfold bit freeMask
  rw [ite_eq_left hc, UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.shiftLeft_eq', hs,
      BitVec.getLsbD_shiftLeft, show allOnes.toBitVec = ~~~(0#64) from rfl, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  simp [hi, show i - c < 64 by omega, and_comm]

#trjitt_verify_axioms bit_putBit
#trjitt_verify_axioms test_putSlot
#trjitt_verify_axioms summarize_spec
#trjitt_verify_axioms Segment.wellFormed
#trjitt_verify_axioms Segment.isAllocated_set
#trjitt_verify_axioms tzcnt_first
#trjitt_verify_axioms freeMask_spec

/-- TZCNT returns 64 on an empty mask. A successful scan skips only
    allocated bits between the cursor and the selected bit. -/
theorem tzcnt_freeMask (x : UInt64) (c : Nat) (hc : c < 64)
    (h : tzcnt (freeMask x c) < 64) :
    let k := tzcnt (freeMask x c)
    c ≤ k ∧ bit x k = false ∧ ∀ j, c ≤ j → j < k → bit x j = true := by
  obtain ⟨hit, earlier⟩ := tzcnt_first _ h
  obtain ⟨lo, free⟩ := (freeMask_spec x hc h).mp hit
  refine ⟨lo, free, fun j hj hj' => ?_⟩
  cases he : bit x j with
  | true => rfl
  | false =>
    have bad := (freeMask_spec x hc (Nat.lt_trans hj' h)).mpr ⟨hj, he⟩
    rw [earlier j hj'] at bad
    contradiction

private abbrev FreeSlot (s : Segment) := {i : Nat // i < 2048 ∧ s.isAllocated i = false}

private def scanWord (s : Segment) (w c : Nat) (hw : w < 32) (hc : c < 64) : Option (FreeSlot s) :=
  let k := tzcnt (freeMask (word s.allocWords w) c)
  if h : k < 64 then
    some ⟨w * 64 + k, by omega, by
      unfold Segment.isAllocated testSlot
      rw [show (w * 64 + k) / 64 = w by omega, show (w * 64 + k) % 64 = k by omega]
      exact (tzcnt_freeMask _ c hc h).2.1⟩
  else none

/-- Try the cursor suffix, then the lowest non-full word, including a
    possible hole before the cursor in the same word. No payload access. -/
private def nextSlot (s : Segment) : Option (FreeSlot s) :=
  match scanWord s (s.cursor / 64 % 32) (s.cursor % 64) (by omega) (by omega) with
  | some hit => some hit
  | none =>
    let w := tzcnt ((~~~s.fullSummary) &&& 0xffffffff)
    if h : w < 32 then scanWord s w 0 h (by decide) else none

def allocSlotBitmap (s : Segment) : Option (Nat × Segment) :=
  match nextSlot s with
  | none => none
  | some i =>
    some (i.val, { s.setAllocated i.val i.property.1 true with cursor := (i.val + 1) % 2048 })

/-- #tooth A last-bit allocation fills word zero, then the cursor
    hits a second full word and must skip it. -/
theorem sampleBitmapBoundary :
    let s := Segment.ofWords (#[0x7fffffffffffffff, allOnes, 3, 0, 0, 0, 0, 0] ++ Array.replicate 24 0)
      emptyWords emptyWords rfl rfl rfl 62
    (do
      let (i, a) ← allocSlotBitmap s
      let (j, b) ← allocSlotBitmap a
      return (i, a.fullSummary, j, b.isAllocated i, b.isAllocated j)) =
      some (63, 3, 130, true, true) := by decide +kernel

theorem tooth_full_segment_refuses_allocation :
    (allocSlotBitmap (Segment.ofWords (Array.replicate 32 allOnes) emptyWords emptyWords
      rfl rfl rfl)).isNone = true := by decide +kernel

theorem allocSlotBitmap_sound {s s' : Segment} {i : Nat}
    (h : allocSlotBitmap s = some (i, s')) :
    i < 2048 ∧ s.isAllocated i = false ∧ s'.isAllocated i = true ∧
    (∀ j, j ≠ i → s'.isAllocated j = s.isAllocated j) ∧ s'.wf := by
  unfold allocSlotBitmap at h
  split at h
  · contradiction
  · next k _ =>
    cases h
    refine ⟨k.property.1, k.property.2, ?_, ?_, Segment.wellFormed _⟩
    · exact (s.isAllocated_set k.val k.property.1 true k.val).trans (ite_eq_left rfl)
    · exact fun j hj => (s.isAllocated_set k.val k.property.1 true j).trans (ite_eq_right hj)

theorem allocSlotBitmap_preserves_metadata {s s' : Segment} {i : Nat}
    (h : allocSlotBitmap s = some (i, s')) :
    s'.markWords = s.markWords ∧ s'.perceusOwnedWords = s.perceusOwnedWords := by
  unfold allocSlotBitmap at h
  split at h
  · contradiction
  · cases h; exact ⟨rfl, rfl⟩

private theorem full_bits (x : UInt64) :
    x = allOnes ↔ ∀ i, i < 64 → bit x i = true := by
  rw [← UInt64.toBitVec_inj, BitVec.eq_of_getLsbD_eq_iff]
  have full (i : Nat) (hi : i < 64) : allOnes.toBitVec.getLsbD i = true := by
    rw [show allOnes.toBitVec = ~~~(0#64) from rfl, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    simp [hi]
  exact ⟨fun h i hi => (h i hi).trans (full i hi),
    fun h i hi => (h i hi).trans (full i hi).symm⟩

private theorem tzcnt_le_of_bit {x : UInt64} {i : Nat} (h : bit x i = true) : tzcnt x ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  have no : bit x i = false := BitVec.getLsbD_false_of_lt_ctz lt
  simp [h] at no

private theorem summary_free (s : Segment) {w : Nat} (hw : w < 32) :
    bit ((~~~s.fullSummary) &&& 0xffffffff) w = true ↔ word s.allocWords w ≠ allOnes := by
  have low : bit 0xffffffff w = true := by
    change Nat.testBit (2^32 - 1) w = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true hw]
  have hw' : w < 64 := by omega
  change ((~~~s.fullSummary) &&& 0xffffffff).toBitVec.getLsbD w = true ↔ _
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_not, BitVec.getLsbD_not]
  change (decide (w < 64) && !bit s.fullSummary w && bit 0xffffffff w) = true ↔ _
  rw [s.summary w hw', low]
  simp [hw, hw']

private theorem scan_empty_full (s : Segment) (w : Nat) (hw : w < 32)
    (fail : scanWord s w 0 hw (by decide) = none) : word s.allocWords w = allOnes := by
  apply (full_bits _).mpr
  intro i hi
  cases he : bit (word s.allocWords w) i with
  | true => rfl
  | false =>
    have hit := (freeMask_spec _ (Nat.zero_lt_succ 63) hi).mpr ⟨Nat.zero_le i, he⟩
    have small := Nat.lt_of_le_of_lt (tzcnt_le_of_bit hit) hi
    unfold scanWord at fail
    rw [dite_eq_left small] at fail
    contradiction

/-- The summary fallback also finds holes behind the cursor. There are
    no spurious allocation failures, regardless of cursor position. -/
theorem allocSlotBitmap_none_iff (s : Segment) :
    allocSlotBitmap s = none ↔ ∀ i, i < 2048 → s.isAllocated i = true := by
  constructor
  · intro fail i hi
    have miss : nextSlot s = none := by
      cases hs : nextSlot s with
      | none => rfl
      | some k => simp [allocSlotBitmap, hs] at fail
    cases he : s.isAllocated i with
    | true => rfl
    | false =>
      have free : word s.allocWords (i / 64) ≠ allOnes := by
        intro full
        have hit : s.isAllocated i = true := (full_bits _).mp full (i % 64) (by omega)
        simp [hit] at he
      have hw : i / 64 < 32 := by omega
      have small := Nat.lt_of_le_of_lt (tzcnt_le_of_bit ((summary_free s hw).mpr free)) hw
      have chosen := (summary_free s small).mp (tzcnt_first _ (Nat.lt_trans small (by decide))).1
      unfold nextSlot at miss
      split at miss
      · contradiction
      · rw [dite_eq_left small] at miss
        exact absurd (scan_empty_full s _ small miss) chosen
  · intro all
    cases ha : allocSlotBitmap s with
    | none => rfl
    | some pair =>
      obtain ⟨i, out⟩ := pair
      obtain ⟨hi, free, _⟩ := allocSlotBitmap_sound ha
      simp [all i hi] at free

#trjitt_verify_axioms full_bits
#trjitt_verify_axioms tzcnt_le_of_bit
#trjitt_verify_axioms summary_free
#trjitt_verify_axioms scan_empty_full
#trjitt_verify_axioms allocSlotBitmap_none_iff

def sweepWord64 (a p m : UInt64) : UInt64 := a &&& (p ||| m)

/-- Thirty-two independent 64-bit updates. Clear the trace bitmap for the next
    cycle and rebuild the summary from the survivors. -/
def sweepSegmentBitwise (s : Segment) : Segment :=
  let a := Array.ofFn fun w : Fin 32 =>
    sweepWord64 (word s.allocWords w) (word s.perceusOwnedWords w) (word s.markWords w)
  Segment.ofWords a s.perceusOwnedWords emptyWords (by simp [a]) s.ownedSize rfl

theorem sampleSweep :
    let s := Segment.ofWords (#[15,0,0,0,0,0,0,allOnes] ++ Array.replicate 24 0) (#[1,0,0,0,0,0,0,0] ++ Array.replicate 24 0)
      (#[10,0,0,0,0,0,0,allOnes] ++ Array.replicate 24 0) rfl rfl rfl
    (sweepSegmentBitwise s).allocWords = (#[11,0,0,0,0,0,0,allOnes] ++ Array.replicate 24 0) ∧
    (sweepSegmentBitwise s).fullSummary = 128 := by decide +kernel

theorem sweepSegmentBitwise_preserves_perceus_and_marked (s : Segment) (i : Nat) (hi : i < 2048) :
    (sweepSegmentBitwise s).isAllocated i =
      (s.isAllocated i && (s.isOwned i || s.isMarked i)) := by
  have hw : i / 64 < 32 := by omega
  simp only [sweepSegmentBitwise, Segment.ofWords, Segment.isAllocated, Segment.isOwned,
    Segment.isMarked, testSlot, word, Array.getElem?_ofFn, dite_eq_left hw, Option.getD_some,
    sweepWord64, bit, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]

#trjitt_verify_axioms tzcnt_freeMask
#trjitt_verify_axioms sampleBitmapBoundary
#trjitt_verify_axioms tooth_full_segment_refuses_allocation
#trjitt_verify_axioms allocSlotBitmap_sound
#trjitt_verify_axioms allocSlotBitmap_preserves_metadata
#trjitt_verify_axioms sampleSweep
#trjitt_verify_axioms sweepSegmentBitwise_preserves_perceus_and_marked

/-! ## Vat-local ownership and transfer to tracing

The heap projects pointer fields out of the payload. Counts use mathematical
naturals. A free slot is distinguished from a shared one by the allocation
bit. The mutator owns the count until publication. The phase and deletion
buffers live with the heap so local operations, including deferred drops,
cannot discard edges when used directly during a collection.
-/

def RC_INCINERATOR : Nat := 0

private def replaceAt {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else f j

inductive Phase where
  | async | sync1 | sync2 | mark | sweep
  deriving DecidableEq, BEq, Repr

def Phase.black : Phase → Bool
  | .sync2 | .mark => true
  | _ => false

def Phase.logging : Phase → Bool
  | .sync1 | .sync2 | .mark => true
  | _ => false

structure Heap where
  phase : Phase := .async
  satb : Nat → List Nat := fun _ => []
  seg : Segment := Segment.empty
  rc : Nat → Nat := fun _ => RC_INCINERATOR
  refs : Nat → List Nat := fun _ => []
  tag : Nat → UInt16 := fun _ => 0
  drops : List (List Nat) := []

namespace Heap

/-- Install all side bits before exposing a fresh cell. -/
def install (h : Heap) (s : Segment) (i count : Nat) (black : Bool) (tag : UInt16)
    (fields : List Nat) : Heap :=
  { h with
    seg := (s.setOwned i (count != RC_INCINERATOR)).setMark i black
    rc := replaceAt h.rc i count
    tag := replaceAt h.tag i tag
    refs := replaceAt h.refs i fields }

def alloc (h : Heap) (count : Nat) (black : Bool) (tag : UInt16) (fields : List Nat) :
    Option (Nat × Heap) :=
  match allocSlotBitmap h.seg with
  | none => none
  | some (i, s) => some (i, h.install s i count black tag fields)

def logFields (h : Heap) (t : Nat) (old : List Nat) : Nat → List Nat :=
  if h.phase.logging then replaceAt h.satb t (old ++ h.satb t) else h.satb

/-- Publish black and transfer every outgoing edge to the tracer. Sync1
    additionally queues the cell itself across the snapshot mark reset. -/
def promote (h : Heap) (i : Nat) (t : Nat := 0) : Option Heap :=
  if h.seg.isAllocated i && h.seg.isOwned i && h.rc i > 0 then
    let s := h.seg.setOwned i false
    some { h with
      seg := if h.phase.logging then s.setMark i true else s
      rc := replaceAt h.rc i RC_INCINERATOR
      satb := h.logFields t (if h.phase = .sync1 then i :: h.refs i else h.refs i) }
  else none

def dup (h : Heap) (i : Nat) : Option Heap :=
  if h.seg.isAllocated i then
    if h.rc i = RC_INCINERATOR then some h
    else some { h with rc := replaceAt h.rc i (h.rc i + 1) }
  else none

/-- Transfer the frame to the drop worklist and protect its outgoing
    edges before the slot becomes available for immediate reallocation. -/
def release (h : Heap) (i : Nat) (hi : i < 2048) (t : Nat := 0) : Heap :=
  { h with
    satb := h.logFields t (h.refs i)
    seg := ((h.seg.setAllocated i hi false).setOwned i false).setMark i false
    rc := replaceAt h.rc i 0
    refs := replaceAt h.refs i []
    drops := h.refs i :: h.drops }

def drop (h : Heap) (i : Nat) (t : Nat := 0) : Option Heap :=
  if h.seg.isAllocated i then
    if h.rc i = RC_INCINERATOR then some h
    else if h.rc i = 1 then
      if hi : i < 2048 ∧ h.seg.isOwned i = true then some (h.release i hi.1 t) else none
    else some { h with rc := replaceAt h.rc i (h.rc i - 1) }
  else none

def popDrop (h : Heap) (t : Nat := 0) : Option Heap :=
  match h.drops with
  | [] => none
  | [] :: rest => some { h with drops := rest }
  | (i :: tail) :: rest => drop { h with drops := tail :: rest } i t

def drainDrops : Nat → Heap → Nat × Heap
  | 0, h => (0, h)
  | budget + 1, h =>
    match h.popDrop with
    | none => (0, h)
    | some h' =>
      let (spent, out) := drainDrops budget h'
      (spent + 1, out)

/-- The successful reset result consists solely of register values.
    Combining it immediately with reuse keeps the shell from escaping. -/
structure Shell where
  slot : Nat
  fields : List Nat

def reset (h : Heap) (i : Nat) : Option Shell :=
  if h.seg.isAllocated i && h.seg.isOwned i && h.rc i == 1 then
    some ⟨i, h.refs i⟩
  else none

/-- Return ownership of the detached fields to the caller. A size mismatch
    or a non-unique reference refuses this fast path. -/
def resetReuse (h : Heap) (i : Nat) (newTag : UInt16) (fields : List Nat) (t : Nat := 0) :
    Option (List Nat × Heap) :=
  match h.reset i with
  | none => none
  | some tok =>
    if tok.fields.length = fields.length then
      some (tok.fields, { h with tag := replaceAt h.tag tok.slot newTag
                                 refs := replaceAt h.refs tok.slot fields
                                 satb := h.logFields t tok.fields })
    else none

theorem sampleLocalLifecycle :
    (do
      let (child, a) ← alloc {} 1 false 4 []
      let (parent, b) ← a.alloc 1 false 5 [child]
      let (_, c) ← b.resetReuse parent 6 [child]
      let d ← c.drop parent
      let (spent, e) := drainDrops 1 d
      return (c.tag parent, d.seg.isAllocated parent, d.seg.isAllocated child,
        spent, e.seg.isAllocated child)) = some (6, false, true, 1, false) := by decide +kernel

theorem samplePromotion :
    (do
      let (i, a) ← alloc {} 1 false 9 []
      let b ← a.promote i
      let c ← b.dup i
      let d ← c.drop i
      return (d.rc i, d.seg.isOwned i, d.seg.isAllocated i, (d.reset i).isNone)) =
      some (0, false, true, true) := by decide +kernel

theorem tooth_nonunique_reuse_refused :
    (do
      let (i, a) ← alloc {} 1 false 2 []
      let b ← a.dup i
      return (b.resetReuse i 3 []).isNone) = some true := by decide +kernel

theorem alloc_initializes_header {h out : Heap} {count i : Nat} {black : Bool}
    {tag : UInt16} {fields : List Nat} (ok : h.alloc count black tag fields = some (i, out)) :
    h.seg.isAllocated i = false ∧ out.seg.isAllocated i = true ∧
    out.seg.isOwned i = (count != RC_INCINERATOR) ∧ out.seg.isMarked i = black ∧
    out.rc i = count ∧ out.tag i = tag ∧ out.refs i = fields := by
  unfold alloc at ok
  split at ok
  · contradiction
  · next j s hit =>
    cases ok
    obtain ⟨hi, free, now, _⟩ := allocSlotBitmap_sound hit
    refine ⟨free, now, ?_, ?_, ?_⟩
    · exact (test_putSlot s.ownedSize hi _ _).trans (ite_eq_left rfl)
    · exact (test_putSlot s.markSize hi _ _).trans (ite_eq_left rfl)
    · simp [install, replaceAt]

theorem shared_zero_writes {h : Heap} {i : Nat} (a : h.seg.isAllocated i = true)
    (z : h.rc i = RC_INCINERATOR) : h.dup i = some h ∧ h.drop i = some h := by
  simp [dup, drop, a, z]

theorem promotion_transfers_ownership {h out : Heap} {i : Nat}
    (ok : h.promote i = some out) :
    out.seg.isAllocated i = true ∧ out.seg.isOwned i = false ∧ out.rc i = RC_INCINERATOR ∧
    out.dup i = some out ∧ out.drop i = some out := by
  unfold promote at ok
  split at ok
  · next guard =>
    cases ok
    simp only [Bool.and_eq_true] at guard
    have hi := Segment.allocated_lt guard.1.1
    have z : replaceAt h.rc i RC_INCINERATOR i = RC_INCINERATOR := by simp [replaceAt]
    by_cases active : h.phase.logging = true <;> simp only [active, ↓reduceIte] <;>
      exact ⟨guard.1.1,
        (test_putSlot h.seg.ownedSize hi false i).trans (ite_eq_left rfl), z,
        shared_zero_writes guard.1.1 z⟩
  · contradiction

theorem resetReuse_preserves_bitmap {h h' : Heap} {i : Nat} {t : UInt16} {fs old : List Nat}
    (ok : h.resetReuse i t fs = some (old, h')) :
    h'.seg = h.seg ∧ h'.rc = h.rc ∧ h'.refs i = fs ∧ h'.tag i = t ∧ old = h.refs i := by
  unfold resetReuse reset at ok
  split at ok
  · contradiction
  · next tok ht =>
    simp at ht
    obtain ⟨_, rfl⟩ := ht
    split at ok
    · cases ok; simp [replaceAt]
    · contradiction

theorem last_drop_clears {h : Heap} {i : Nat} (hi : i < 2048) (a : h.seg.isAllocated i = true)
    (owned : h.seg.isOwned i = true) (one : h.rc i = 1) :
    ∃ out, h.drop i = some out ∧ out.seg.isAllocated i = false ∧
      out.seg.isOwned i = false ∧ out.drops = h.refs i :: h.drops := by
  refine ⟨h.release i hi, by simp [drop, a, one, RC_INCINERATOR, hi, owned], ?_, ?_, rfl⟩
  · exact (h.seg.isAllocated_set i hi false i).trans (ite_eq_left rfl)
  · exact (test_putSlot h.seg.ownedSize hi false i).trans (ite_eq_left rfl)

theorem drainDrops_bounded (budget : Nat) (h : Heap) : (drainDrops budget h).1 ≤ budget := by
  induction budget generalizing h with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [drainDrops]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

#trjitt_verify_axioms sampleLocalLifecycle
#trjitt_verify_axioms samplePromotion
#trjitt_verify_axioms tooth_nonunique_reuse_refused
#trjitt_verify_axioms alloc_initializes_header
#trjitt_verify_axioms promotion_transfers_ownership
#trjitt_verify_axioms shared_zero_writes
#trjitt_verify_axioms resetReuse_preserves_bitmap
#trjitt_verify_axioms last_drop_clears
#trjitt_verify_axioms drainDrops_bounded

end Heap

/-! ## Handshakes and snapshot-at-the-beginning tracing

The participant set is fixed during a cycle. Each per-mutator counter
accepts exactly one acknowledgement per barrier. Sync1 installs deletion
logging, Sync2 publishes roots, and the final Mark handshake closes the
work queues. Entry into Sweep tests both queues in the same transition.
-/

structure GC where
  heap : Heap
  participants : Nat
  ack : Nat → Nat := fun _ => 0
  todo : List Nat := []

def GC.phase (g : GC) := g.heap.phase
def GC.satb (g : GC) := g.heap.satb

def GC.allAck (g : GC) : Bool :=
  (List.range g.participants).all fun t => g.ack t == 1

def GC.buffered (g : GC) : List Nat :=
  (List.range g.participants).flatMap g.satb

private def GC.atPhase (g : GC) (p : Phase) : GC :=
  { g with heap := { g.heap with phase := p }, ack := fun _ => 0 }

def acknowledge (g : GC) (t : Nat) : Option GC :=
  if g.phase.logging && t < g.participants && g.ack t == 0 then
    some { g with ack := replaceAt g.ack t 1 }
  else none

def beginCycle (g : GC) : Option GC :=
  if g.phase = .async then some (g.atPhase .sync1) else none

/-- The enumerated roots include references held in local registers and
    any external incoming references. Logs accumulated in Sync1 survive. -/
private def startSnapshot (g : GC) (roots : List Nat) : GC :=
  { g.atPhase .sync2 with
    todo := roots ++ g.todo
    heap := { g.heap with
      phase := .sync2
      seg := { g.heap.seg with markWords := emptyWords, markSize := rfl } } }

def enterSync2 (g : GC) (roots : List Nat) : Option GC :=
  if g.phase = .sync1 ∧ g.allAck = true then some (startSnapshot g roots) else none

def enterMark (g : GC) : Option GC :=
  if g.phase = .sync2 ∧ g.allAck = true then some (g.atPhase .mark) else none

def satbWriteBarrier (g : GC) (t old target : Nat) : GC :=
  { g with heap := { g.heap with satb := g.heap.logFields t [old,target] } }

private def writeField (g : GC) (src field target : Nat) : GC :=
  { g with heap := { g.heap with
      refs := replaceAt g.heap.refs src ((g.heap.refs src).set field target) } }

/-- Check the field and log its old target before making the store visible. -/
def swap (g : GC) (t src field target : Nat) : Option GC :=
  if t < g.participants ∧ g.heap.seg.isAllocated src = true ∧
      g.heap.seg.isAllocated target = true then
    match (g.heap.refs src)[field]? with
    | none => none
    | some old => some (writeField (satbWriteBarrier g t old target) src field target)
  else none

def fresh (g : GC) (t count : Nat) (tag : UInt16) (fields : List Nat) : Option GC :=
  if t < g.participants then
    match g.heap.alloc count g.phase.logging tag fields with
    | some (_, heap) => some { g with heap }
    | none => none
  else none

def promote (g : GC) (t i : Nat) : Option GC :=
  if t < g.participants then (g.heap.promote i t).map fun h => { g with heap := h }
  else none

def resetReuse (g : GC) (t i : Nat) (tag : UInt16) (fields : List Nat) : Option GC :=
  if t < g.participants then
    (g.heap.resetReuse i tag fields t).map fun hit => { g with heap := hit.2 }
  else none

/-- Both shared RC-zero operations and vat-local count changes. -/
def refOp (g : GC) (t i : Nat) (clone : Bool) : Option GC :=
  if t < g.participants then
    (if clone then g.heap.dup i else g.heap.drop i t).map fun h => { g with heap := h }
  else none

def publish (g : GC) : GC :=
  { g with todo := g.buffered ++ g.todo, heap := { g.heap with satb := fun _ => [] } }

/-- Scan only a newly discovered object. Marking and enqueuing the
    current outgoing edges constitute one collector step. -/
def scan (g : GC) : Option GC :=
  if g.phase = .mark then
    match g.todo with
    | [] => none
    | i :: tail =>
      if g.heap.seg.isMarked i ∨ g.heap.seg.isAllocated i = false then
        some { g with todo := tail }
      else
        some { g with
          todo := g.heap.refs i ++ tail
          heap := { g.heap with seg := g.heap.seg.setMark i true } }
  else none

def enterSweep (g : GC) : Option GC :=
  if g.phase = .mark ∧ g.allAck = true ∧ g.todo = [] ∧ g.buffered = [] then
    some { g.atPhase .sweep with heap := { g.heap with phase := .sweep, seg := sweepSegmentBitwise g.heap.seg } }
  else none

def finishCycle (g : GC) : Option GC :=
  if g.phase = .sweep then some (g.atPhase .async) else none

inductive Event where
  | ack (t : Nat)
  | mark
  | alloc (t count : Nat) (tag : UInt16) (fields : List Nat)
  | swap (t src field target : Nat)
  | dup (t i : Nat)
  | drop (t i : Nat)
  | promote (t i : Nat)
  | resetReuse (t i : Nat) (tag : UInt16) (fields : List Nat)
  | publish
  | scan

/-- Executable schedules between entry into Sync1 and the sweep cut. -/
def step (g : GC) (e : Event) : Option GC :=
  if g.phase.logging then
    match e with
    | .ack t => acknowledge g t
    | .mark => enterMark g
    | .alloc t count tag fields => fresh g t count tag fields
    | .swap t x k y => swap g t x k y
    | .dup t i => refOp g t i true
    | .drop t i => refOp g t i false
    | .promote t i => promote g t i
    | .resetReuse t i tag fields => resetReuse g t i tag fields
    | .publish => some (publish g)
    | .scan => scan g
  else none

def run : GC → List Event → Option GC
  | g, [] => some g
  | g, e :: es => (step g e).bind fun g' => run g' es

/-- An inductive path in the snapshot, independent of the later heap. -/
inductive Reachable (h : Heap) (roots : List Nat) : Nat → Prop where
  | root {i} : i ∈ roots → Reachable h roots i
  | edge {i j} : Reachable h roots i → j ∈ h.refs i → Reachable h roots j

/-! ## Executable schedules and mutation tests -/

/-- The diamond 0 → {1,2} → 3 shares its leaf. The back edge 3 → 0
    closes the live cycle. The disconnected 4 ↔ 5 cycle is garbage.
    Slot 6 belongs to Perceus. -/
def sampleHeap : Heap :=
  { seg := Segment.ofWords (#[127,0,0,0,0,0,0,0] ++ Array.replicate 24 0) (#[64,0,0,0,0,0,0,0] ++ Array.replicate 24 0) emptyWords rfl rfl rfl 7
    rc := fun i => if i = 6 then 1 else 0
    refs := fun i => match i with
      | 0 => [1,2]
      | 1 | 2 => [3]
      | 3 => [0]
      | 4 => [5]
      | 5 => [4]
      | _ => [] }

def sampleSnapshot : Option GC := do
  let a ← beginCycle { heap := sampleHeap, participants := 2 }
  let b ← acknowledge a 1
  let c ← acknowledge b 0
  enterSync2 c [0]

/-- Allocate slot 7 during Sync2 and 8 after scanning the root. Overwrite
    both references to 3 before scanning either parent. The two deletion records
    are the only way to discover 3. -/
def sampleTrace : List Event :=
  [.ack 0, .alloc 0 0 10 [], .ack 1, .mark, .dup 1 1, .scan, .swap 0 1 0 0,
   .alloc 1 0 11 [], .drop 1 1, .swap 1 2 0 0, .scan, .scan, .scan, .scan,
   .publish, .scan, .scan, .scan, .scan, .scan, .ack 1, .ack 0]

def sampleResult : Option GC := do
  let snap ← sampleSnapshot
  let last ← run snap sampleTrace
  let swept ← enterSweep last
  finishCycle swept

set_option maxRecDepth 8192 in
theorem sampleCyclicSharedGc_reclaims_dead_cycle_preserves_live :
    (match sampleResult with
     | some g => g.phase == .async && word g.heap.seg.allocWords 0 == 0x1cf &&
        g.heap.refs 1 == [0] && g.heap.refs 2 == [0] && g.heap.seg.isOwned 6 &&
        g.ack 0 == 0 && g.ack 1 == 0
     | none => false) = true := by
  decide +kernel

/-- #tooth A duplicate acknowledgement cannot stand in for mutator 1.
    Even an empty queue cannot justify skipping Sync2 or the final handshake. -/
theorem tooth_unhandshaked_mutator_sweep_refused :
    (do
      let g ← sampleSnapshot
      let a ← acknowledge g 0
      let b ← acknowledge a 1
      let m ← enterMark b
      let done ← run m [.scan, .scan, .scan, .scan, .scan, .scan, .ack 0]
      return ((acknowledge a 0).isNone, (enterMark a).isNone, (enterSweep a).isNone,
        (enterSweep done).isNone, (enterSweep (← acknowledge done 1)).isSome)) =
      some (true, true, true, true, true) := by decide +kernel

/-- Execute the same single edge overwrite with and without the barrier.
    Root 1 has just one child, slot 3. Swapping in 1 hides that child. -/
private def mutationTrial (barrier : Bool) : Option Bool := do
  let a ← beginCycle { heap := sampleHeap, participants := 1 }
  let s ← enterSync2 (← acknowledge a 0) [1]
  let m ← run s [.ack 0, .mark]
  let changed ← if barrier then swap m 0 1 0 1 else some (writeField m 1 0 1)
  let drained ← run changed [.scan, .scan, .publish]
  let drained ← if barrier then run drained [.scan, .scan, .scan, .scan, .scan, .scan] else some drained
  let swept ← enterSweep (← acknowledge drained 0)
  return swept.heap.seg.isAllocated 3

/-- #tooth Losing the old target is observable on the actual swept bitmap. -/
theorem tooth_missing_satb_barrier_reclaims_live :
    Reachable sampleHeap [1] 3 ∧ mutationTrial false = some false ∧ mutationTrial true = some true := by
  refine ⟨.edge (.root (i := 1) (by simp)) (by decide +kernel), ?_⟩
  decide +kernel

#trjitt_verify_axioms sampleCyclicSharedGc_reclaims_dead_cycle_preserves_live
#trjitt_verify_axioms tooth_unhandshaked_mutator_sweep_refused
#trjitt_verify_axioms tooth_missing_satb_barrier_reclaims_live

/-- #tooth With all participants acknowledged and the root work drained,
    an unpublished entry alone must still keep the sweep closed. -/
theorem tooth_buffered_target_refused :
    (do
      let a ← beginCycle { heap := sampleHeap, participants := 1 }
      let b ← swap a 0 1 0 1
      let s ← enterSync2 (← acknowledge b 0) []
      let m ← run s [.ack 0, .mark, .ack 0]
      return (m.buffered, (enterSweep m).isNone)) = some ([3,1], true) := by decide +kernel

/-- #tooth A fresh shared cell with no mark is lost in the very next word sweep. -/
theorem tooth_white_allocation_reclaimed :
    let survives := fun black => (Heap.alloc {} 0 black 7 []).map fun (i, h) =>
      (sweepSegmentBitwise h.seg).isAllocated i
    survives false = some false ∧ survives true = some true := by decide +kernel

/-- #tooth Promotion after the mark reset must protect even an unqueued slot. -/
theorem tooth_promoted_cell_survives :
    (do
      let s ← sampleSnapshot
      let p ← run s [.promote 1 6]
      let swept := sweepSegmentBitwise p.heap.seg
      return (s.heap.seg.isOwned 6, p.heap.rc 6, p.heap.seg.isOwned 6,
        p.heap.seg.isMarked 6, swept.isAllocated 6)) = some (true, 0, false, true, true) := by
  decide +kernel

private def hybridHeap : Heap :=
  { seg := Segment.ofWords (#[9,0,0,0,0,0,0,0] ++ Array.replicate 24 0) (#[1,0,0,0,0,0,0,0] ++ Array.replicate 24 0) emptyWords rfl rfl rfl 4
    rc := fun i => if i = 0 then 1 else 0
    refs := fun i => if i = 0 then [3] else [] }

private def hybridTrial (edits scans : List Event) : Option (List Nat × Bool × Bool) := do
  let a ← beginCycle { heap := hybridHeap, participants := 1 }
  let s ← enterSync2 (← acknowledge a 0) [0]
  let m ← run s ([.ack 0, .mark] ++ edits)
  let last ← run m (scans ++ [.publish, .scan, .ack 0])
  let swept ← enterSweep last
  return (m.satb 0, swept.heap.seg.isAllocated 0, swept.heap.seg.isAllocated 3)

/-- #tooth Reset hides the only edge to 3. A last drop even frees the queued
    root. In both cases only the published old edge can save the child. -/
theorem tooth_hybrid_child_survives :
    hybridTrial [.resetReuse 0 0 7 [0]] [.scan, .scan] = some ([3], true, true) ∧
    hybridTrial [.drop 0 0] [.scan] = some ([3], false, true) ∧
    hybridTrial [.promote 0 0] [.scan] = some ([3], true, true) := by decide +kernel

/-- #tooth The initial handshake cannot erase an earlier promotion. -/
theorem tooth_sync1_promotion_survives :
    (do
      let a ← beginCycle { heap := hybridHeap, participants := 1 }
      let b ← run a [.promote 0 0, .publish, .ack 0]
      let s ← enterSync2 b []
      let last ← run s [.ack 0, .mark, .publish, .scan, .scan, .scan, .ack 0]
      let swept ← enterSweep last
      return (b.heap.seg.isMarked 0, swept.heap.seg.isAllocated 0, swept.heap.seg.isAllocated 3)) =
        some (true, true, true) := by decide +kernel

#trjitt_verify_axioms tooth_promoted_cell_survives
#trjitt_verify_axioms tooth_hybrid_child_survives
#trjitt_verify_axioms tooth_sync1_promotion_survives

theorem acknowledge_once {g out : GC} {t : Nat} (ok : acknowledge g t = some out) :
    t < g.participants ∧ g.ack t = 0 ∧ out.ack t = 1 ∧
    (∀ u, u ≠ t → out.ack u = g.ack u) ∧ (acknowledge out t).isNone = true := by
  unfold acknowledge at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine ⟨h.1.2, h.2, by simp [replaceAt], ?_, ?_⟩
    · intro u ne; simp [replaceAt, ne]
    · simp [acknowledge, replaceAt]
  · contradiction

private theorem allAck_spec (g : GC) : g.allAck = true ↔ ∀ i, i < g.participants → g.ack i = 1 := by
  simp [GC.allAck]

/-- Every successful handshake checked the entire participant set, then
    reset every counter, including in the already-complete case. -/
theorem handshake_resets {g out : GC} {roots : List Nat}
    (ok : enterSync2 g roots = some out ∨ enterMark g = some out ∨ enterSweep g = some out) :
    (∀ i, i < g.participants → g.ack i = 1) ∧ (∀ i, out.ack i = 0) := by
  rcases ok with h | h | h
  · unfold enterSync2 at h
    split at h
    · next ready => cases h; exact ⟨(allAck_spec _).mp ready.2, fun _ => rfl⟩
    · contradiction
  · unfold enterMark at h
    split at h
    · next ready => cases h; exact ⟨(allAck_spec _).mp ready.2, fun _ => rfl⟩
    · contradiction
  · unfold enterSweep at h
    split at h
    · next ready => cases h; exact ⟨(allAck_spec _).mp ready.2.1, fun _ => rfl⟩
    · contradiction

#trjitt_verify_axioms tooth_buffered_target_refused
#trjitt_verify_axioms tooth_white_allocation_reclaimed
#trjitt_verify_axioms acknowledge_once
#trjitt_verify_axioms allAck_spec
#trjitt_verify_axioms handshake_resets

/-! ## Safety for arbitrary successful interleavings

A released local slot is finished just like a black one. Its children
have been logged and any later allocation in that slot is black. Shared
cells cannot be released locally. Every old edge is either protected or
still present on a white allocated source, including across slot reuse.
-/

private def Finished (s : Segment) (i : Nat) : Prop :=
  s.isMarked i = true ∨ s.isAllocated i = false

private def Shared (s : Segment) (i : Nat) : Prop :=
  s.isAllocated i = true ∧ s.isOwned i = false

private def Seen (g : GC) (i : Nat) : Prop :=
  Finished g.heap.seg i ∨ i ∈ g.todo ∨ i ∈ g.buffered

private structure Progress (a b : GC) : Prop where
  shared : ∀ i, Shared a.heap.seg i → Shared b.heap.seg i
  finished : ∀ i, Finished a.heap.seg i → Finished b.heap.seg i
  seen : ∀ i, Seen a i → Seen b i
  edge : ∀ x y, ¬Finished a.heap.seg x → y ∈ a.heap.refs x →
    Seen b y ∨ (¬Finished b.heap.seg x ∧ y ∈ b.heap.refs x)

private theorem Progress.trans {a b c : GC} (ab : Progress a b) (bc : Progress b c) :
    Progress a c := by
  refine ⟨fun i h => bc.shared i (ab.shared i h), fun i h => bc.finished i (ab.finished i h),
    fun i h => bc.seen i (ab.seen i h), ?_⟩
  intro x y white ref
  rcases ab.edge x y white ref with done | ⟨still, intact⟩
  · exact Or.inl (bc.seen y done)
  · exact bc.edge x y still intact

private theorem progress_unchanged {a b : GC} (seg : b.heap.seg = a.heap.seg)
    (refs : b.heap.refs = a.heap.refs) (queue : b.todo = a.todo)
    (buffers : b.buffered = a.buffered) : Progress a b := by
  constructor <;> simp [Seen, seg, refs, queue, buffers] <;> grind

private theorem progress_publish (g : GC) : Progress g (publish g) := by
  refine ⟨fun _ h => h, fun _ h => h, ?_, fun _ _ w r => .inr ⟨w, r⟩⟩
  intro i h
  rcases h with m | q | b
  · exact .inl m
  · exact .inr (.inl (List.mem_append_right _ q))
  · exact .inr (.inl (List.mem_append_left _ b))

private theorem buffered_iff (g : GC) (i : Nat) :
    i ∈ g.buffered ↔ ∃ t, t < g.participants ∧ i ∈ g.satb t := by
  simp [GC.buffered]

private theorem progress_logged {g : GC} {h : Heap} {t : Nat} {old : List Nat}
    (active : g.phase.logging = true) (ht : t < g.participants)
    (log : h.satb = g.heap.logFields t old)
    (shared : ∀ i, Shared g.heap.seg i → Shared h.seg i)
    (finished : ∀ i, Finished g.heap.seg i → Finished h.seg i)
    (edges : ∀ x y, ¬Finished g.heap.seg x → y ∈ g.heap.refs x →
      y ∈ old ∨ (¬Finished h.seg x ∧ y ∈ h.refs x)) :
    Progress g { g with heap := h } := by
  change g.heap.phase.logging = true at active
  rw [Heap.logFields, ite_eq_left active] at log
  refine ⟨shared, finished, ?_, ?_⟩
  · intro i seen
    rcases seen with m | q | b
    · exact .inl (finished i m)
    · exact .inr (.inl q)
    · obtain ⟨u, hu, mem⟩ := (buffered_iff g i).mp b
      refine .inr (.inr ((buffered_iff _ i).mpr ⟨u, hu, ?_⟩))
      change i ∈ h.satb u
      change i ∈ g.heap.satb u at mem
      by_cases eq : u = t
      · subst u; simp [log, replaceAt, mem]
      · simp [log, replaceAt, eq, mem]
  · intro x y white ref
    refine (edges x y white ref).imp (fun mem => ?_) id
    refine .inr (.inr ((buffered_iff _ _).mpr ⟨t, ht, ?_⟩))
    change y ∈ h.satb t
    simp [log, replaceAt, mem]

/-- Every successful logged overwrite protects both the snapshot edge
    and the new referent. In particular a black source cannot create a
    white edge with no gray witness. Deletion logging alone would only
    imply the first conjunct. -/
theorem swap_gray_witness {g out : GC} {t src field target old : Nat}
    (active : g.phase.logging = true) (prior : (g.heap.refs src)[field]? = some old)
    (ok : swap g t src field target = some out) :
    old ∈ out.buffered ∧ target ∈ out.buffered ∧
      (out.heap.refs src)[field]? = some target := by
  unfold swap at ok
  split at ok
  · next valid =>
    rw [prior] at ok
    cases ok
    change g.heap.phase.logging = true at active
    obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp prior
    refine ⟨(buffered_iff _ _).mpr ⟨t,valid.1,?_⟩,
      (buffered_iff _ _).mpr ⟨t,valid.1,?_⟩, ?_⟩
    all_goals simp [GC.satb, writeField, satbWriteBarrier, Heap.logFields, active, replaceAt,
      List.getElem?_set_self, bound]
  · contradiction

#trjitt_verify_axioms swap_gray_witness

private theorem progress_swap {g out : GC} {t src field target : Nat}
    (logging : g.phase.logging = true) (ok : swap g t src field target = some out) :
    Progress g out := by
  unfold swap at ok
  split at ok
  · next valid =>
    split at ok
    · contradiction
    · next old read =>
      cases ok
      refine progress_logged (old := [old,target]) logging valid.1 rfl (fun _ h => h) (fun _ h => h) ?_
      intro x y white ref
      by_cases h : x = src
      · subst x
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ref
        by_cases he : field = k
        · subst k; rw [read] at hk; cases hk; exact .inl (by simp)
        · refine .inr ⟨white, List.mem_iff_getElem?.mpr ⟨k, ?_⟩⟩
          simp [satbWriteBarrier, replaceAt, List.getElem?_set_ne he, hk]
      · exact .inr ⟨white, by simp [satbWriteBarrier, replaceAt, h, ref]⟩
  · contradiction

private theorem progress_promote {g out : GC} {t i : Nat}
    (active : g.phase.logging = true) (ok : promote g t i = some out) :
    Progress g out := by
  unfold promote Heap.promote at ok
  split at ok
  · next ht =>
    split at ok
    · next good =>
      simp only [Bool.and_eq_true] at good
      have hi := Segment.allocated_lt good.1.1
      change g.heap.phase.logging = true at active
      simp only [active, ↓reduceIte, Option.map_some, Option.some.injEq] at ok
      subst out
      refine progress_logged (old := if g.heap.phase = .sync1 then i :: g.heap.refs i
        else g.heap.refs i) active ht rfl ?_ ?_ ?_
      · intro j hj
        refine ⟨hj.1, ?_⟩
        exact (test_putSlot g.heap.seg.ownedSize hi false j).trans (by split; rfl; exact hj.2)
      · intro j hj
        refine hj.imp (fun m => ?_) id
        exact (test_putSlot g.heap.seg.markSize hi true j).trans (by split; rfl; exact m)
      · intro x y white ref
        by_cases eq : x = i
        · subst x; left; split <;> simp [ref]
        · refine .inr ⟨fun done => white (done.imp (fun m => ?_) id), ref⟩
          exact ((test_putSlot g.heap.seg.markSize hi true x).trans (ite_eq_right eq)).symm.trans m
    · contradiction
  · contradiction

private theorem progress_reset {g out : GC} {t i : Nat} {tag : UInt16} {fs : List Nat}
    (active : g.phase.logging = true) (ok : resetReuse g t i tag fs = some out) :
    Progress g out := by
  unfold resetReuse Heap.resetReuse Heap.reset at ok
  split at ok
  · next ht =>
    split at ok
    · contradiction
    · next tok hit =>
      simp at hit
      obtain ⟨_, rfl⟩ := hit
      split at ok
      · cases ok
        refine progress_logged (old := g.heap.refs i) active ht rfl (fun _ h => h) (fun _ h => h) ?_
        intro x y white ref
        by_cases eq : x = i
        · subst x; exact .inl ref
        · exact .inr ⟨white, by simp [replaceAt, eq, ref]⟩
      · contradiction
  · contradiction

private theorem progress_release {g : GC} {t i : Nat} (active : g.phase.logging = true)
    (ht : t < g.participants) (hi : i < 2048) (owned : g.heap.seg.isOwned i = true) :
    Progress g { g with heap := g.heap.release i hi t } := by
  have other (j : Nat) (ne : j ≠ i) :
      Finished (g.heap.release i hi t).seg j ↔ Finished g.heap.seg j := by
    unfold Finished
    rw [show (g.heap.release i hi t).seg.isMarked j = g.heap.seg.isMarked j from
          (test_putSlot g.heap.seg.markSize hi false j).trans (ite_eq_right ne),
        show (g.heap.release i hi t).seg.isAllocated j = g.heap.seg.isAllocated j from
          (g.heap.seg.isAllocated_set i hi false j).trans (ite_eq_right ne)]
  refine progress_logged (old := g.heap.refs i) active ht rfl ?_ ?_ ?_
  · intro j hj
    have ne : j ≠ i := by intro eq; subst j; exact Bool.noConfusion (owned.symm.trans hj.2)
    exact ⟨(g.heap.seg.isAllocated_set i hi false j).trans ((ite_eq_right ne).trans hj.1),
      (test_putSlot g.heap.seg.ownedSize hi false j).trans ((ite_eq_right ne).trans hj.2)⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; exact .inr ((g.heap.seg.isAllocated_set i hi false i).trans (ite_eq_left rfl))
    · exact (other j eq).mpr hj
  · intro x y white ref
    by_cases eq : x = i
    · subst x; exact .inl ref
    · exact .inr ⟨fun h => white ((other x eq).mp h), by simp [Heap.release, replaceAt, eq, ref]⟩

private theorem progress_ref {g out : GC} {t i : Nat} {clone : Bool}
    (active : g.phase.logging = true) (ok : refOp g t i clone = some out) : Progress g out := by
  unfold refOp at ok
  split at ok
  · next ht =>
    cases clone
    · simp only [Bool.false_eq_true, ↓reduceIte, Heap.drop] at ok
      split at ok
      · split at ok
        · cases ok; exact progress_unchanged rfl rfl rfl rfl
        · split at ok
          · split at ok
            · next valid => cases ok; exact progress_release active ht valid.1 valid.2
            · contradiction
          · cases ok; exact progress_unchanged rfl rfl rfl rfl
      · contradiction
    · simp only [↓reduceIte, Heap.dup] at ok
      split at ok
      · split at ok <;> cases ok <;> exact progress_unchanged rfl rfl rfl rfl
      · contradiction
  · contradiction

private theorem progress_fresh {g out : GC} {t count : Nat} {tag : UInt16} {fields : List Nat}
    (active : g.phase.logging = true) (ok : fresh g t count tag fields = some out) :
    Progress g out := by
  unfold fresh Heap.alloc at ok
  split at ok
  · cases ha : allocSlotBitmap g.heap.seg with
    | none => simp [ha] at ok
    | some hit =>
      obtain ⟨i, s⟩ := hit
      simp only [ha, active, Option.some.injEq] at ok
      subst out
      obtain ⟨hi, free, _, other, _⟩ := allocSlotBitmap_sound ha
      have metadata := (allocSlotBitmap_preserves_metadata ha).1
      have marks (j : Nat) :
          (g.heap.install s i count true tag fields).seg.isMarked j =
            if j = i then true else g.heap.seg.isMarked j := by
        change testSlot (putSlot s.markWords i true) j = _
        rw [test_putSlot s.markSize hi, metadata]
        rfl
      have otherDone (j : Nat) (ne : j ≠ i) :
          Finished (g.heap.install s i count true tag fields).seg j ↔ Finished g.heap.seg j := by
        unfold Finished
        rw [marks, ite_eq_right ne, show (g.heap.install s i count true tag fields).seg.isAllocated j =
          g.heap.seg.isAllocated j from other j ne]
      have mono (j : Nat) (h : Finished g.heap.seg j) :
          Finished (g.heap.install s i count true tag fields).seg j := by
        by_cases eq : j = i
        · exact .inl ((marks j).trans (ite_eq_left eq))
        · exact (otherDone j eq).mpr h
      refine ⟨?_, mono, fun j h => h.imp (mono j) id, ?_⟩
      · intro j hj
        have ne : j ≠ i := by intro h; subst j; exact Bool.noConfusion (free.symm.trans hj.1)
        refine ⟨(other j ne).trans hj.1, ?_⟩
        apply (test_putSlot s.ownedSize hi (count != RC_INCINERATOR) j).trans
        rw [ite_eq_right ne, (allocSlotBitmap_preserves_metadata ha).2]
        exact hj.2
      · intro x y white ref
        have ne : x ≠ i := by intro h; subst x; exact white (.inr free)
        refine .inr ⟨fun h => white ((otherDone x ne).mp h), ?_⟩
        simp [Heap.install, replaceAt, ne, ref]
  · contradiction

#trjitt_verify_axioms Progress.trans
#trjitt_verify_axioms progress_unchanged
#trjitt_verify_axioms progress_publish
#trjitt_verify_axioms buffered_iff
#trjitt_verify_axioms progress_logged
#trjitt_verify_axioms progress_promote
#trjitt_verify_axioms progress_reset
#trjitt_verify_axioms progress_release
#trjitt_verify_axioms progress_ref
#trjitt_verify_axioms progress_swap
#trjitt_verify_axioms progress_fresh

private theorem progress_scan {g out : GC} (ok : scan g = some out) : Progress g out := by
  unfold scan at ok
  split at ok
  · split at ok
    · contradiction
    · next i tail todo =>
      split at ok
      · next marked =>
        cases ok
        refine ⟨fun _ h => h, fun _ h => h, ?_, fun _ _ w r => .inr ⟨w, r⟩⟩
        · intro j h
          rcases h with m | q | b
          · exact .inl m
          · rw [todo, List.mem_cons] at q
            rcases q with rfl | mem
            · exact .inl marked
            · exact .inr (.inl mem)
          · exact .inr (.inr b)
      · next pending =>
        cases ok
        have alloc : g.heap.seg.isAllocated i = true := by
          cases he : g.heap.seg.isAllocated i
          · exact False.elim (pending (.inr he))
          · rfl
        have marks (j : Nat) :
            (g.heap.seg.setMark i true).isMarked j =
              if j = i then true else g.heap.seg.isMarked j :=
          test_putSlot g.heap.seg.markSize (Segment.allocated_lt alloc) true j
        have mono (j : Nat) (h : Finished g.heap.seg j) :
            Finished (g.heap.seg.setMark i true) j :=
          h.imp (fun m => by simp [marks, m]) id
        refine ⟨fun _ h => h, mono, ?_, ?_⟩
        · intro j h
          rcases h with m | q | b
          · exact .inl (mono _ m)
          · rw [todo, List.mem_cons] at q
            rcases q with rfl | mem
            · exact .inl (.inl ((marks _).trans (ite_eq_left rfl)))
            · exact .inr (.inl (List.mem_append_right _ mem))
          · exact .inr (.inr b)
        · intro x y white ref
          by_cases he : x = i
          · subst x; exact .inl (.inr (.inl (List.mem_append_left _ ref)))
          · refine .inr ⟨fun h => white (h.imp (fun m => ?_) id), ref⟩
            exact ((marks x).trans (ite_eq_right he)).symm.trans m
  · contradiction

private theorem progress_step {g out : GC} {e : Event} (ok : step g e = some out) :
    Progress g out := by
  unfold step at ok
  split at ok
  · next active =>
    cases e with
    | ack t =>
      change acknowledge g t = some out at ok
      unfold acknowledge at ok
      split at ok
      · cases ok; exact progress_unchanged rfl rfl rfl rfl
      · contradiction
    | mark =>
      change enterMark g = some out at ok
      unfold enterMark at ok
      split at ok
      · cases ok; exact progress_unchanged rfl rfl rfl rfl
      · contradiction
    | alloc t c tag fs => exact progress_fresh (t := t) (count := c) (tag := tag) (fields := fs) active ok
    | swap t x k y =>
      exact progress_swap (t := t) (src := x) (field := k) (target := y) active ok
    | dup t i => exact progress_ref (t := t) (i := i) (clone := true) active ok
    | drop t i => exact progress_ref (t := t) (i := i) (clone := false) active ok
    | promote t i => exact progress_promote (t := t) (i := i) active ok
    | resetReuse t i tag fs =>
      exact progress_reset (t := t) (i := i) (tag := tag) (fs := fs) active ok
    | publish =>
      change some (publish g) = some out at ok
      cases ok; exact progress_publish _
    | scan => exact progress_scan ok
  · contradiction

private theorem progress_run {g out : GC} {events : List Event} (ok : run g events = some out) :
    Progress g out := by
  induction events generalizing g with
  | nil =>
    cases ok
    exact progress_unchanged rfl rfl rfl rfl
  | cons e es ih =>
    rw [run, Option.bind_eq_some_iff] at ok
    obtain ⟨mid, first, rest⟩ := ok
    exact (progress_step first).trans (ih rest)

private theorem startSnapshot_white (g : GC) (roots : List Nat) (i : Nat) :
    (startSnapshot g roots).heap.seg.isMarked i = false := by
  change testSlot emptyWords i = false
  unfold testSlot word emptyWords
  rw [Array.getElem?_replicate]
  split <;> simp [bit]

private theorem finished_at_cut {g : GC} {i : Nat} (empty : g.todo = []) (quiet : g.buffered = [])
    (seen : Seen g i) : Finished g.heap.seg i := by
  simpa [Seen, empty, quiet] using seen

private theorem live_finished {g snap last : GC} {roots : List Nat} {i : Nat}
    (start : enterSync2 g roots = some snap)
    (valid : ∀ x, Reachable snap.heap roots x → snap.heap.seg.isAllocated x = true)
    (steps : Progress snap last) (empty : last.todo = []) (quiet : last.buffered = [])
    (live : Reachable snap.heap roots i) : Finished last.heap.seg i := by
  unfold enterSync2 at start
  split at start
  · cases start
    induction live with
    | root mem => exact finished_at_cut empty quiet (steps.seen _ (.inr (.inl (List.mem_append_left _ mem))))
    | @edge x y path ref ih =>
      have white : ¬Finished (startSnapshot g roots).heap.seg x := by
        simp [Finished, startSnapshot_white, valid _ path]
      rcases steps.edge x y white ref with found | intact
      · exact finished_at_cut empty quiet found
      · exact False.elim (intact.1 ih)
  · contradiction

private theorem sweep_finished {last swept : GC} {i : Nat}
    (cut : enterSweep last = some swept) (alloc : last.heap.seg.isAllocated i = true)
    (done : Finished last.heap.seg i) : swept.heap.seg.isAllocated i = true := by
  have mark : last.heap.seg.isMarked i = true := done.resolve_right (by simp [alloc])
  unfold enterSweep at cut
  split at cut
  · cases cut
    change (sweepSegmentBitwise last.heap.seg).isAllocated i = true
    rw [sweepSegmentBitwise_preserves_perceus_and_marked _ _ (Segment.allocated_lt alloc),
        alloc, mark]
    simp
  · contradiction

/-- Every reachable shared cell survives, even across last drops of local
    ancestors. Reachable local cells and fresh allocations also survive
    unless explicitly released by their owner before the sweep. -/
theorem incinerator_satb_never_reclaims_live {g snap last swept : GC} {roots : List Nat}
    {events : List Event} {i : Nat}
    (start : enterSync2 g roots = some snap)
    (valid : ∀ x, Reachable snap.heap roots x → snap.heap.seg.isAllocated x = true)
    (trace : run snap events = some last) (cut : enterSweep last = some swept)
    (live : (Reachable snap.heap roots i ∧
        (snap.heap.seg.isOwned i = false ∨ last.heap.seg.isAllocated i = true)) ∨
      (snap.heap.seg.isAllocated i = false ∧ last.heap.seg.isAllocated i = true)) :
    swept.heap.seg.isAllocated i = true := by
  have steps := progress_run trace
  rcases live with ⟨path, keep⟩ | ⟨free, alloc⟩
  · have alloc := keep.elim (fun shared => (steps.shared i ⟨valid _ path, shared⟩).1) id
    apply sweep_finished cut alloc
    unfold enterSweep at cut
    split at cut
    · next ready => exact live_finished start valid steps ready.2.2.1 ready.2.2.2 path
    · contradiction
  · exact sweep_finished cut alloc (steps.finished i (.inr free))

#trjitt_verify_axioms progress_scan
#trjitt_verify_axioms sweep_finished
#trjitt_verify_axioms progress_step
#trjitt_verify_axioms progress_run
#trjitt_verify_axioms startSnapshot_white
#trjitt_verify_axioms finished_at_cut
#trjitt_verify_axioms live_finished
#trjitt_verify_axioms incinerator_satb_never_reclaims_live

/-- Once black and shared, a slot survives every remaining interleaving. -/
theorem incinerator_black_shared_survives {mid last swept : GC} {after : List Event}
    {i : Nat} (post : run mid after = some last) (cut : enterSweep last = some swept)
    (alloc : mid.heap.seg.isAllocated i = true) (shared : mid.heap.seg.isOwned i = false)
    (mark : mid.heap.seg.isMarked i = true) : swept.heap.seg.isAllocated i = true := by
  have steps := progress_run post
  exact sweep_finished cut (steps.shared i ⟨alloc, shared⟩).1 (steps.finished i (.inl mark))

/-- No root membership or final allocation hypothesis is needed for a
    promotion followed by any successful schedule through the sweep cut. -/
theorem incinerator_promoted_survives_suffix {g mid last swept : GC} {after : List Event}
    {t i : Nat} (promoted : step g (.promote t i) = some mid)
    (post : run mid after = some last) (cut : enterSweep last = some swept) :
    swept.heap.seg.isAllocated i = true := by
  unfold step at promoted
  split at promoted
  · next active =>
    change promote g t i = some mid at promoted
    unfold promote Heap.promote at promoted
    split at promoted
    · split at promoted
      · next good =>
        simp only [Bool.and_eq_true] at good
        have hi := Segment.allocated_lt good.1.1
        change g.heap.phase.logging = true at active
        simp only [active, ↓reduceIte, Option.map_some, Option.some.injEq] at promoted
        subst mid
        exact incinerator_black_shared_survives post cut good.1.1
          ((test_putSlot g.heap.seg.ownedSize hi false i).trans (ite_eq_left rfl))
          ((test_putSlot g.heap.seg.markSize hi true i).trans (ite_eq_left rfl))
      · contradiction
    · contradiction
  · contradiction

#trjitt_verify_axioms incinerator_promoted_survives_suffix

theorem incinerator_fresh_survives_suffix {snap mid last swept : GC} {before after : List Event}
    {i : Nat} (pre : run snap before = some mid) (post : run mid after = some last)
    (old : snap.heap.seg.isAllocated i = false) (born : mid.heap.seg.isAllocated i = true)
    (shared : mid.heap.seg.isOwned i = false)
    (cut : enterSweep last = some swept) : swept.heap.seg.isAllocated i = true :=
  incinerator_black_shared_survives post cut born shared
    (((progress_run pre).finished i (.inr old)).resolve_right (by simp [born]))

#trjitt_verify_axioms incinerator_black_shared_survives

private theorem sampleHeap_valid (i : Nat) (path : Reachable { sampleHeap with phase := .sync2 } [0] i) :
    sampleHeap.seg.isAllocated i = true := by
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    induction path with
    | root mem => simp at mem; simp [mem]
    | edge _ mem ih =>
      rcases ih with rfl | rfl | rfl | rfl <;> simp [sampleHeap] at mem <;> grind
  rcases range with rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
/-- All hypotheses of the general theorem hold simultaneously for the
    diamond, including the universal validity condition on cyclic paths. -/
theorem sampleTrace_inhabited :
    ∃ g snap last swept, enterSync2 g [0] = some snap ∧
      (∀ i, Reachable snap.heap [0] i → snap.heap.seg.isAllocated i = true) ∧
      run snap sampleTrace = some last ∧ enterSweep last = some swept ∧
      Reachable snap.heap [0] 3 ∧
      (snap.heap.seg.isAllocated 8 = false ∧ last.heap.seg.isAllocated 8 = true) := by
  let g : GC := { heap := { sampleHeap with phase := .sync1 }, participants := 2,
                  ack := replaceAt (replaceAt (fun _ => 0) 1 1) 0 1 }
  let snap := startSnapshot g [0]
  have success : ((run snap sampleTrace).bind enterSweep).isSome = true := by
    unfold snap g; decide +kernel
  obtain ⟨swept, cut⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨last, trace, finish⟩ := Option.bind_eq_some_iff.mp cut
  refine ⟨g, snap, last, swept, rfl, sampleHeap_valid, trace, finish, ?_, by unfold snap g; decide +kernel, ?_⟩
  · exact .edge (.edge (.root (i := 0) (by simp)) (j := 1) (by simp [snap, startSnapshot, g, sampleHeap]))
      (by simp [snap, startSnapshot, g, sampleHeap])
  · have test : (run snap sampleTrace).map (fun s => s.heap.seg.isAllocated 8) = some true := by
      unfold snap g; decide +kernel
    rw [trace] at test
    exact Option.some.inj test

#trjitt_verify_axioms incinerator_fresh_survives_suffix
#trjitt_verify_axioms sampleHeap_valid
#trjitt_verify_axioms sampleTrace_inhabited

/-! ## Packed SinterSSA kernels

Arena 0 is segment aligned. Within each segment the 32 allocation words
begin at byte 0, the ownership words at 256, and the mark words at 512.
The low five bits of the word argument select a word in each bitmap.
-/

/-- Arguments are payload pointer, word index, cursor bit and view base.
    The return packs the absolute segment base with the word-local free
    bit. A low value of 64 means the cursor suffix is exhausted. -/
def mach_incinerator_seg_base_and_free : SinterFunc :=
  SinterFunc.ofSlots "mach_incinerator_seg_base_and_free" 4 .i64
    #[.i64, .i64, .i64, .i64, .tok, .i64, .i64, .i64,
      .i64, .i64, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 18, paramsOff := 0, paramsCnt := 4, tokParam := 4 }]
    #[.const64 .i64 5 segBaseMask,
      .alu .and64 6 0 5,
      .aluImm .and64 7 1 31,
      .aluImm .shl64 8 7 3,
      .alu .sub64 9 6 3,
      .alu .or64 10 9 8,
      .sliceLoad .w64 true 11 0 10 4 0,
      .const64 .i64 12 allOnes,
      .alu .xor64 13 11 12,
      .const64 .i64 14 64,
      .cmp .ult false 15 2 14,
      .const64 .i64 16 0,
      .select .i64 17 15 12 16,
      .alu .shl64 18 17 2,
      .alu .and64 19 13 18,
      .alu .ctz64 20 19 19,
      .alu .or64 21 6 20,
      .ret .i64 21 4]
    #[0, 1, 2, 3]

private def sweepKernel (retTok : VReg) : SinterFunc :=
  SinterFunc.ofSlots "mach_incinerator_sweep_word64" 3 .i64
    #[.i64, .i64, .i64, .tok, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64, .i64, .i64, .i64, .i64, .tok,
      .i64, .tok, .i64, .i64, .i64, .i64, .i64, .i64,
      .i64, .i64, .i64, .tok]
    #[{ startOp := 0, endOp := 25, paramsOff := 0, paramsCnt := 3, tokParam := 3 }]
    #[.const64 .i64 4 segBaseMask,
      .alu .and64 5 0 4,
      .alu .sub64 6 5 2,
      .aluImm .and64 7 1 31,
      .aluImm .shl64 8 7 3,
      .alu .or64 9 6 8,
      .sliceLoad .w64 true 10 0 9 3 0,
      .sliceLoad .w64 true 11 0 9 3 256,
      .sliceLoad .w64 true 12 0 9 3 512,
      .alu .or64 13 11 12,
      .alu .and64 14 10 13,
      .sliceStore .w64 15 0 9 14 3 0,
      .const64 .i64 16 0,
      .sliceStore .w64 17 0 9 16 15 512,
      .sliceLoad .w64 true 18 0 6 17 768,
      .const64 .i64 19 allOnes,
      .cmp .eq false 20 14 19,
      .const64 .i64 21 1,
      .alu .shl64 22 21 7,
      .alu .xor64 23 22 19,
      .alu .and64 24 18 23,
      .alu .shl64 25 20 7,
      .alu .or64 26 24 25,
      .sliceStore .w64 27 0 6 26 17 768,
      .ret .i64 14 retTok]
    #[0, 1, 2]

/-- Arguments are payload pointer, word index and view base. Store and
    return the survivors, clear the marks and update summary bit w at +768. -/
def mach_incinerator_sweep_word64 : SinterFunc := sweepKernel 27

def incineratorRuntimeFuncs : Array SinterFunc :=
  #[mach_incinerator_seg_base_and_free, mach_incinerator_sweep_word64]

def incineratorRuntimeModule : SinterModule := { funcs := incineratorRuntimeFuncs, entryFunc := 0 }

open Trjitt.FastByteSlab

/-- A view of one segment's metadata, including the guard tail. -/
private def sampleMetadata : ArenaView :=
  let b := ByteArray.mk { toList := List.replicate 1040 0 }
  let b := baWriteU64LE b 8 0x5b
  let b := baWriteU64LE b 264 1
  let b := baWriteU64LE b 520 0x1a
  let b := baWriteU64LE b 768 3
  { basePtr := 0x18000, maskPow2Minus1 := 1023, byteLen := 1024, bytes := b }

private theorem test_shifted_bit (x : UInt64) (i : Nat) (hi : i < 64) :
    (((x >>> i.toUInt64) &&& 1) == 1) = bit x i := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
      show i.toUInt64.toNat = i from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change x.toNat / 2^i % 2 = 1 ↔ x.toNat.testBit i = true
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- The actual SinterSSA CTZ operator agrees with the bitmap search for
    every mask, including the width sentinel on an exhausted word. -/
theorem evalAlu_ctz64 (x y : UInt64) :
    evalAlu .ctz64 x y = some (tzcnt x).toUInt64 := by
  let p := fun i : Nat => ((x >>> i.toUInt64) &&& 1) == 1
  change some (evalBitCtz64 x) = _
  unfold evalBitCtz64
  by_cases hz : x.toBitVec = 0#64
  · have miss : (List.range 64).find? p = none := by
      apply List.find?_range_eq_none.mpr
      intro i hi
      dsimp only [p]
      rw [test_shifted_bit x i hi]
      simp [bit, hz]
    rw [miss, tzcnt, hz, BitVec.ctz_zero]
    rfl
  · have lt : tzcnt x < 64 := (BitVec.ctz_lt_iff_ne_zero (x := x.toBitVec)).mpr hz
    obtain ⟨hit, earlier⟩ := tzcnt_first x lt
    have found : (List.range 64).find? p = some (tzcnt x) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨(test_shifted_bit x _ lt).trans hit, List.mem_range.mpr lt, ?_⟩
      intro j hj
      dsimp only [p]
      rw [test_shifted_bit x j (Nat.lt_trans hj lt), earlier j hj]
      rfl
    rw [found]

/-- The mask and bit-scan arithmetic used after the allocation-word load. -/
theorem eval_free_scan (a : UInt64) (c : Nat) (hc : c < 64) :
    (do
      let inv ← evalAlu .xor64 a allOnes
      let suffix ← evalAlu .shl64 allOnes c.toUInt64
      let free ← evalAlu .and64 inv suffix
      evalAlu .ctz64 free free) = some (tzcnt (freeMask a c)).toUInt64 := by
  have hmask : c.toUInt64 &&& 63 = c.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2^6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,
        show c.toUInt64.toNat = c from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        Nat.mod_eq_of_lt hc]
  change evalAlu .ctz64 ((a ^^^ allOnes) &&& (allOnes <<< (c.toUInt64 &&& 63)))
    ((a ^^^ allOnes) &&& (allOnes <<< (c.toUInt64 &&& 63))) = _
  rw [evalAlu_ctz64, hmask, show a ^^^ allOnes = ~~~a from UInt64.xor_neg_one, freeMask, ite_eq_left hc]

/-- Metadata addresses in both kernels are offsets from the view base. -/
def bitmapOffset (v : ArenaView) (ptr w : UInt64) : UInt64 :=
  (segmentBase ptr - v.basePtr) ||| ((w &&& 31) <<< 3)

private theorem guarded_suffix (a c : UInt64) :
    (a ^^^ allOnes) &&& ((if evalCmp .ult false c 64 != 0 then allOnes else 0) <<< (c &&& 63)) =
      freeMask a c.toNat := by
  rw [show a ^^^ allOnes = ~~~a from UInt64.xor_neg_one]
  by_cases hc : c < 64
  · have small : c.toNat < 64 := hc
    have mask : c &&& 63 = c := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2^6 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
    simp [evalCmp, hc, freeMask, small, mask]
  · have big : ¬c.toNat < 64 := hc
    simp [evalCmp, hc, freeMask, big]

/-- The guarded shift gives the width sentinel on every exhausted cursor. -/
theorem eval_guarded_free_scan (a c : UInt64) :
    (do
      let inv ← evalAlu .xor64 a allOnes
      let seed := if evalCmp .ult false c 64 != 0 then allOnes else 0
      let suffix ← evalAlu .shl64 seed c
      let free ← evalAlu .and64 inv suffix
      evalAlu .ctz64 free free) =
    some (if c < 64 then (tzcnt (freeMask a c.toNat)).toUInt64 else 64) := by
  let m := (a ^^^ allOnes) &&& ((if evalCmp .ult false c 64 != 0 then allOnes else 0) <<< (c &&& 63))
  change evalAlu .ctz64 m m = _
  rw [evalAlu_ctz64, show m = freeMask a c.toNat from guarded_suffix a c]
  split
  · rfl
  · next big =>
    rw [freeMask, ite_eq_right (show ¬c.toNat < 64 from big)]
    rfl

set_option maxRecDepth 16384 in
/-- #tooth A 32 KiB aligned arena spanning two segments must select
    word one at byte 8, then at 32776. An exhausted cursor never wraps. -/
theorem tooth_cursor_and_segment_offset :
    let v := { sampleMetadata with maskPow2Minus1 := 0xffff, byteLen := 0x10000 }
    v.maskedOff (bitmapOffset v 0x1dfe0 33) 0 = 8 ∧
    v.maskedOff (bitmapOffset v 0x25fe0 33) 0 = 32776 ∧
    (match evalModule 18 incineratorRuntimeModule [0x1dfe0, 33, 64, 0x18000] #[sampleMetadata] with
     | some (.returned rv _ _) => rv == 0x18040
     | _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_cursor_and_segment_offset
#trjitt_verify_axioms guarded_suffix
#trjitt_verify_axioms eval_guarded_free_scan

set_option maxRecDepth 32768 in
theorem sampleRuntimeExecution :
    sampleMetadata.wf = true ∧
    (match evalModule 18 incineratorRuntimeModule [0x1dfe0, 33, 3, 0x18000] #[sampleMetadata] with
     | some (.returned rv _ _) => rv == 0x18005
     | _ => false) = true ∧
    (match evalModule 25 { incineratorRuntimeModule with entryFunc := 1 }
       [0x1dfe0, 33, 0x18000] #[sampleMetadata] with
     | some (.returned rv views _) =>
       rv == sweepWord64 0x5b 1 0x1a && baReadU64LE views[0]!.bytes 8 == 0x1b &&
       baReadU64LE views[0]!.bytes 520 == 0 && baReadU64LE views[0]!.bytes 768 == 1
     | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
theorem incineratorRuntimeModule_wf : checkModuleWf incineratorRuntimeModule = true := by
  decide +kernel

set_option maxRecDepth 32768 in
/-- #tooth Returning with the first store token is rejected. -/
theorem tooth_stale_sweep_token_refused :
    checkModuleWf { funcs := #[sweepKernel 15], entryFunc := 0 } = false := by decide +kernel

#trjitt_verify_axioms test_shifted_bit
#trjitt_verify_axioms evalAlu_ctz64
#trjitt_verify_axioms eval_free_scan
#trjitt_verify_axioms sampleRuntimeExecution
#trjitt_verify_axioms incineratorRuntimeModule_wf
#trjitt_verify_axioms tooth_stale_sweep_token_refused


/-- Events identify dynamic instructions, including the generation of a
    reused inbox or acknowledgement word. Reads-from relates a particular
    write to the read of its value. Equality of two payloads is insufficient. -/
structure AtomicEvent where
  serial : Nat
  order : MemOrder

def AtomicEvent.hasRelease (e : AtomicEvent) : Prop :=
  e.order = .release ∨ e.order = .acqRel ∨ e.order = .seqCst

def AtomicEvent.hasAcquire (e : AtomicEvent) : Prop :=
  e.order = .acquire ∨ e.order = .acqRel ∨ e.order = .seqCst

abbrev EventRelation := AtomicEvent → AtomicEvent → Prop

inductive HappensBefore (po rf : EventRelation) : EventRelation where
  | program {a b} : po a b → HappensBefore po rf a b
  | synchronize {a b} : a.hasRelease → b.hasAcquire → rf a b → HappensBefore po rf a b
  | trans {a b c} : HappensBefore po rf a b → HappensBefore po rf b c → HappensBefore po rf a c

/-- Reverse modification order of the votes for one epoch. Each RMW
    reads its immediate predecessor, even when two domains race. -/
inductive Votes (rf : EventRelation) : AtomicEvent → List AtomicEvent → Prop where
  | first (e : AtomicEvent) : e.order = .acqRel → Votes rf e [e]
  | next {a b rest} : Votes rf a rest → rf a b → b.order = .acqRel →
      Votes rf b (b :: rest)

def Segment.nonFullSummary (s : Segment) := s.fullSummary ^^^ 0xffffffff

end Sinter.Runtime.IncineratorGc

