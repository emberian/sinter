/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorOps
/-!
# Non-moving hybrid segment collector

Slot numbers name stable payloads. The allocation, ownership and tracing bitmaps
are separate. A positive count belongs to one vat. Zero in an allocated cell
transfers responsibility to the tracer. All concurrency statements use atomic
interleavings of the operations below, including publication of barrier entries.
-/

set_option autoImplicit false

set_option Elab.async false
namespace Sinter.Runtime.IncineratorGc
open Sinter.Ir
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

/-- Thirty-two independent 64-bit updates. Clear the trace bitmap for the next
    cycle and rebuild the summary from the survivors. -/
def sweepSegmentBitwise (s : Segment) : Segment :=
  let a := Array.ofFn fun w : Fin 32 =>
    sweepWord64 (word s.allocWords w) (word s.perceusOwnedWords w) (word s.markWords w)
  Segment.ofWords a s.perceusOwnedWords emptyWords (by simp [a]) s.ownedSize rfl

theorem sweepSegmentBitwise_preserves_perceus_and_marked (s : Segment) (i : Nat) (hi : i < 2048) :
    (sweepSegmentBitwise s).isAllocated i =
      (s.isAllocated i && (s.isOwned i || s.isMarked i)) := by
  have hw : i / 64 < 32 := by omega
  simp only [sweepSegmentBitwise, Segment.ofWords, Segment.isAllocated, Segment.isOwned,
    Segment.isMarked, testSlot, word, Array.getElem?_ofFn, dite_eq_left hw, Option.getD_some,
    sweepWord64, bit, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]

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

theorem shared_zero_writes {h : Heap} {i : Nat} (a : h.seg.isAllocated i = true)
    (z : h.rc i = RC_INCINERATOR) : h.dup i = some h ∧ h.drop i = some h := by
  simp [dup, drop, a, z]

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

end Sinter.Runtime.IncineratorGc
