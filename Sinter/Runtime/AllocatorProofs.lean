/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Runtime.RuntimeWf

set_option autoImplicit false
-- Avoid keeping multiple large interpreter witnesses live during elaboration.
set_option Elab.async false

namespace Sinter.Runtime
open Sinter.Ir.Slab Sinter.Ir

set_option maxRecDepth 65536 in
/-- Both default allocator arenas (`4096 B` heap + `1024 B` worklist) satisfy `ArenaView.wf = true`. -/
theorem mkFreshHeapArenas_wf :
    (mkFreshHeapArenas)[0]!.wf = true ∧ (mkFreshHeapArenas)[1]!.wf = true :=
  ⟨rfl, rfl⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- Full SSA dominance, `WireQty.one` linear arena-token discipline, and coarse `ObservePt`
    loop-back-edge slack verification for all runtime procedures in `allocatorModule`. -/
theorem allocatorModule_wf :
    checkModuleWf allocatorModule = true := by
  rw [checkModuleWf_eq_fast, checkSuffix_eq runtimeFuncs runtimeFuncs_wf _ (by witness_refl)]
  decide +kernel

/-! ## Traced leases -/

/-- On a sweep the reserved tail contributes exactly 2048 - capacity
    ones. Counting both parts detects emptiness even on a partial word. -/
theorem sweep_occupancy (cap live : Nat) (bound : cap ≤ 2048) (fits : live ≤ cap) :
    evalCmp .ne false (2048 - cap + live).toUInt64 (2048 - cap.toUInt64) =
      if live = 0 then 0 else 1 := by
  have small (n : Nat) (h : n ≤ 2048) : n.toUInt64.toNat = n :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hc := small cap bound
  have sub : ((2048 : UInt64) - cap.toUInt64).toNat = 2048 - cap := by
    rw [UInt64.toNat_sub_of_le _ _ (by change cap.toUInt64.toNat ≤ 2048; omega), hc]
    rfl
  have eq : (2048 - cap + live).toUInt64 = 2048 - cap.toUInt64 ↔ live = 0 := by
    rw [← UInt64.toNat_inj, small _ (by omega), sub]
    omega
  change (if (2048 - cap + live).toUInt64 != 2048 - cap.toUInt64 then (1 : UInt64) else 0) = _
  simp only [bne_iff_ne, ne_eq, eq, ite_not]

/-- A claimed run beginning at the first available bit stops before
    every existing reservation, including the one possible root. -/
theorem trace_run_disjoint (taken : UInt64) (first i : Nat)
    (lo : first ≤ i) (hi : i < 64) (hit : IncineratorGc.bit taken i = true) :
    IncineratorGc.tzcnt ((IncineratorGc.allOnes <<< first.toUInt64) &&& taken) ≤ i := by
  apply Nat.le_of_not_gt
  intro lt
  have no : IncineratorGc.bit ((IncineratorGc.allOnes <<< first.toUInt64) &&& taken) i = false :=
    BitVec.getLsbD_false_of_lt_ctz lt
  have hs : (first.toUInt64.toBitVec % 64).toNat = first := by
    change first.toUInt64.toNat % 64 = first
    rw [show first.toUInt64.toNat = first from
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega), Nat.mod_eq_of_lt (by omega)]
  unfold IncineratorGc.bit at no hit
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, hit, UInt64.toBitVec_shiftLeft,
      BitVec.shiftLeft_eq', hs, BitVec.getLsbD_shiftLeft,
      show IncineratorGc.allOnes.toBitVec = ~~~(0#64) by rfl, BitVec.getLsbD_not] at no
  simp [hi, Nat.not_lt.mpr lo, show i-first < 64 by omega] at no

/-- The two compact fallbacks fit wholly in the unused segment padding.
    Neither slot can overwrite the previous live leaf. -/
theorem compact_trace_slots (p : Nat) :
    let q := if p = 1152 then 1216 else 1152
    256 + 880 ≤ q ∧ q + 56 ≤ 1272 ∧ q ≠ p := by
  dsimp
  split <;> omega

open Sinter.Perceus in
private def tracedPair : AnfFunDecl :=
  { name := "trace_trial", params := [(0,.owned)], signature := .scalars [0] true
    body := .letVal 1 (.ctorBox 21 [.var 0])
      (.dup 1 (.letVal 2 (.ctorBox 20 [.var 0])
        (.drop 1 (.letVal 3 (.projField 2 0)
          (.drop 2 (.letVal 4 (.projField 1 0) (.drop 1 (.ret (.var 4))))))))) }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
/-- The first leaf crosses the second refill. Every RC site disappears
    and only the two constructor initializations write a header. -/
theorem traced_pair_lowering :
    let ops := (Sinter.Perceus.lowerAnfDecl allocatorRuntime tracedPair).decodeAllSlots.getD []
    (ops.filterMap fun
      | .call _ _ _ i .. => some i
      | _ => none) = [procIncinTickIdx, procIncinTickIdx] ∧
    ops.countP (fun | .sliceStore .w64 _ 0 _ _ _ 0 => true | _ => false) = 2 := by
  decide +kernel

/-! ## Packed RC and scanning contracts -/

/-- Interpret the two ALU instructions emitted by scanBound. -/
def scanLimit (hdr : UInt64) : UInt64 :=
  ((evalAlu .lshr64 hdr 48).bind fun pair => evalAlu .and64 pair 255).getD 0

theorem scanLimit_exact (hdr : UInt64) :
    (scanLimit hdr).toNat = (unpackHdrNumScanFields hdr).toNat := by
  have low (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8
  have pair (x : Nat) : x &&& 65535 = x % 65536 := Nat.and_two_pow_sub_one_eq_mod x 16
  change ((hdr >>> 48) &&& 255).toNat = ((((hdr >>> 48) &&& 65535).toUInt16).toUInt8).toNat
  rw [UInt64.toNat_and, UInt16.toNat_toUInt8, UInt64.toNat_toUInt16, UInt64.toNat_and,
      show (255 : UInt64).toNat = 255 from rfl, show (65535 : UInt64).toNat = 65535 from rfl,
      low, pair]
  omega

/-- The load and recursive drop are dominated by this unsigned comparison.
    Any index in the scalar suffix fails, independent of contents. -/
theorem scan_guard_excludes_raw (rc : UInt32) (tag : UInt16) (scan raw : UInt8) (i : UInt64) :
    evalCmp .ult false i (scanLimit (packSplitHdr rc tag scan raw)) = 1 ↔ i.toNat < scan.toNat := by
  have bound := scanLimit_exact (packSplitHdr rc tag scan raw)
  rw [(unpack_packHdr rc tag scan raw).2.2.1] at bound
  simp [evalCmp, UInt64.lt_iff_toNat_lt, bound]

/-- A consumer can record addresses, enqueue or decrement. Neither reads
    nor state transitions depend on even one word of the raw suffix. -/
theorem scan_prefix_only {α : Type} (consume : α → UInt64 → α) (init : α)
    (rc : UInt32) (tag : UInt16) (fields tail : List UInt64)
    (scan raw : UInt8) (len : fields.length = scan.toNat) :
    ((fields ++ tail).take (scanLimit (packSplitHdr rc tag scan raw)).toNat).foldl consume init =
      fields.foldl consume init := by
  rw [scanLimit_exact, (unpack_packHdr rc tag scan raw).2.2.1, ← len, List.take_left]

/-! ## 4. Reference slab model

This model tracks logical blocks, ownership and the drain budget. Its
bump and free-entry placement is independent of physical segment addresses.
The executable segment witnesses below check the packed procedures. -/

/-- Lifecycle state of an allocated slab block inside `[128, bumpPtr)`. -/
inductive BlockKind where
  | live       (rc : Nat) (tag : UInt16) (children : List Nat)
  | queuedDrop (tag : UInt16) (children : List Nat)
  | reuseSlot
  | freeEntry
  deriving DecidableEq, Repr, Inhabited

/-- Physical byte footprint of an `nfields` block (`(max 1 nfields + 1) * 8 ≥ 16` bytes, 8-B aligned). -/
def slabBlockBytes (nfields : Nat) : Nat :=
  ((if nfields == 0 then 1 else nfields) + 1) * 8

theorem slabBlockBytes_ge_16 (nfields : Nat) : 16 ≤ slabBlockBytes nfields := by
  unfold slabBlockBytes
  by_cases h : nfields == 0
  · simp [h]
  · have hne : nfields ≠ 0 := fun h0 => h (beq_iff_eq.mpr h0)
    simp [h]
    omega

theorem slabBlockBytes_mod_8 (nfields : Nat) : slabBlockBytes nfields % 8 = 0 := by
  unfold slabBlockBytes
  omega

/-- Logical size classes in the reference slab. -/
def sizeClassOf (nfields : Nat) : Nat :=
  if 1 ≤ nfields ∧ nfields ≤ 8 then nfields - 1 else 8

/-- One physical block carved from `Arena 0` `[128, bumpPtr)`. -/
structure SlabBlock where
  addr    : Nat
  nfields : Nat
  kind    : BlockKind
  deriving DecidableEq, Repr, Inhabited

namespace SlabBlock

def byteSize (b : SlabBlock) : Nat :=
  slabBlockBytes b.nfields

def endAddr (b : SlabBlock) : Nat :=
  b.addr + b.byteSize

def isLive (b : SlabBlock) : Bool :=
  match b.kind with
  | .live rc _ _ => decide (1 ≤ rc)
  | _ => false

def childrenOf (b : SlabBlock) : List Nat :=
  match b.kind with
  | .live _ _ chs     => chs
  | .queuedDrop _ chs => chs
  | .reuseSlot        => []
  | .freeEntry        => []

theorem byteSize_ge_16 (b : SlabBlock) : 16 ≤ b.byteSize :=
  slabBlockBytes_ge_16 b.nfields

theorem byteSize_mod_8 (b : SlabBlock) : b.byteSize % 8 = 0 :=
  slabBlockBytes_mod_8 b.nfields

theorem addr_lt_endAddr (b : SlabBlock) : b.addr < b.endAddr := by
  have h16 := b.byteSize_ge_16
  unfold endAddr
  omega

end SlabBlock

/-- Half-open byte-interval non-overlap predicate `[a1, a1 + s1) ∩ [a2, a2 + s2) = ∅`. -/
def DisjointRange (a1 s1 a2 s2 : Nat) : Prop :=
  a1 + s1 ≤ a2 ∨ a2 + s2 ≤ a1

def disjointRangeBool (b1 b2 : SlabBlock) : Bool :=
  decide (b1.endAddr ≤ b2.addr ∨ b2.endAddr ≤ b1.addr)

def blockInBoundsBool (bumpPtr : Nat) (b : SlabBlock) : Bool :=
  decide (128 ≤ b.addr) && decide (b.addr % 8 = 0) && decide (b.endAddr ≤ bumpPtr)

def allDisjointFrom (b : SlabBlock) : List SlabBlock → Bool
  | [] => true
  | x :: xs => disjointRangeBool b x && allDisjointFrom b xs

def pairwiseDisjointBlocks : List SlabBlock → Bool
  | [] => true
  | b :: bs => allDisjointFrom b bs && pairwiseDisjointBlocks bs

def allBlocksInBounds (bumpPtr : Nat) : List SlabBlock → Bool
  | [] => true
  | b :: bs => blockInBoundsBool bumpPtr b && allBlocksInBounds bumpPtr bs

def findBlock? (addr : Nat) : List SlabBlock → Option SlabBlock
  | [] => none
  | b :: bs => if b.addr == addr then some b else findBlock? addr bs

def setBlockKind (addr : Nat) (k : BlockKind) : List SlabBlock → List SlabBlock
  | [] => []
  | b :: bs =>
    if b.addr == addr then { b with kind := k } :: bs
    else b :: setBlockKind addr k bs

def nodupAddrs : List Nat → Bool
  | [] => true
  | a :: as => !as.contains a && nodupAddrs as

def freeEntryValid (blocks : List SlabBlock) (cls addr : Nat) : Bool :=
  match findBlock? addr blocks with
  | some b =>
    (b.kind == .freeEntry) &&
    (cls == sizeClassOf b.nfields) &&
    (if cls < 8 then b.nfields == cls + 1 else true)
  | none => false

def allFreeEntriesValid (blocks : List SlabBlock) : List (Nat × Nat) → Bool
  | [] => true
  | (cls, addr) :: rest =>
    freeEntryValid blocks cls addr && allFreeEntriesValid blocks rest

def popFreeClass (cls : Nat) : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | [] => none
  | (c, a) :: rest =>
    if c == cls then some (a, rest)
    else
      match popFreeClass cls rest with
      | some (found, rest') => some (found, (c, a) :: rest')
      | none => none

/-- Pure specification state of the Zero-C Size-Class Slab & Bounded-Budget Lazy-Drop Allocator. -/
structure SlabModel where
  bumpPtr     : Nat := 128
  heapLimit   : Nat := 4096
  blocks      : List SlabBlock := []
  freeEntries : List (Nat × Nat) := []
  worklist    : List Nat := []
  allocCount  : Nat := 0
  reuseCount  : Nat := 0
  dropSteps   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Per-size-class LIFO free list view of the reference model. -/
def SlabModel.freeListFor (s : SlabModel) (nfields : Nat) : List Nat :=
  let cls := sizeClassOf nfields
  (s.freeEntries.filter (fun p => p.1 == cls)).map Prod.snd

/-- Executable slab spatial-confinement, pairwise `DisjointRange`, and live/free partition checker. -/
def checkSlabDisjoint (s : SlabModel) : Bool :=
  decide (128 ≤ s.bumpPtr) &&
  decide (s.bumpPtr % 8 = 0) &&
  decide (s.bumpPtr ≤ s.heapLimit) &&
  allBlocksInBounds s.bumpPtr s.blocks &&
  pairwiseDisjointBlocks s.blocks &&
  nodupAddrs (s.freeEntries.map Prod.snd) &&
  allFreeEntriesValid s.blocks s.freeEntries

/-- Count distinct live heap nodes (`rc ≥ 1`) by structural recursion. -/
def countLiveBlocks : List SlabBlock → Nat
  | [] => 0
  | b :: bs => (if b.isLive then 1 else 0) + countLiveBlocks bs

/-- Number of distinct live heap blocks (`rc ≥ 1`) in `s`. -/
def SlabModel.liveUniqueNodes (s : SlabModel) : Nat :=
  countLiveBlocks s.blocks

/-- Global termination potential `2 * liveUniqueNodes + worklist.length`. -/
def drainMeasure (s : SlabModel) : Nat :=
  2 * s.liveUniqueNodes + s.worklist.length

/-- Reference slab transition corresponding to `proc 5` (`mach_free_shell`): transitions an active non-free block at
    `addr` into `.freeEntry` and pushes `(sizeClassOf b.nfields, addr)` onto `freeEntries`. -/
def freeShellSpec (s : SlabModel) (addr : Nat) : SlabModel :=
  if addr < 128 || addr % 2 != 0 then s else
  match findBlock? addr s.blocks with
  | some b =>
    if b.kind == .freeEntry then s
    else
      let cls := sizeClassOf b.nfields
      { s with
        blocks      := setBlockKind addr .freeEntry s.blocks
        freeEntries := (cls, addr) :: s.freeEntries }
  | none => s

/-- Reference slab transition corresponding to `proc 2` (`mach_drop_lazy`):
    - unboxed / non-live: no-op,
    - `rc > 1`: decrements `rc` in place (`rc - 1`),
    - `rc == 1`: marks `.queuedDrop` (`rc = 0`) and pushes `addr` onto LIFO `worklist`. -/
def dropLazySpec (s : SlabModel) (val : Nat) : SlabModel :=
  if val < 128 || val % 2 != 0 then s else
  match findBlock? val s.blocks with
  | some b =>
    match b.kind with
    | .live rc tag chs =>
      if 1 < rc then
        { s with blocks := setBlockKind val (.live (rc - 1) tag chs) s.blocks }
      else if rc == 1 then
        { s with
          blocks   := setBlockKind val (.queuedDrop tag chs) s.blocks
          worklist := val :: s.worklist }
      else s
    | _ => s
  | none => s

/-- Reference slab transition corresponding to `proc 3` (`mach_reset_obj`):
    - `rc > 1`: decrements `rc` and returns `(s', none)`,
    - `rc == 1`: lazily drops all `children` via `dropLazySpec`, detaches `addr` into `.reuseSlot`,
      increments `reuseCount`, and returns `(s', some addr)`. -/
def resetSpec (s : SlabModel) (addr : Nat) : SlabModel × Option Nat :=
  if addr < 128 || addr % 2 != 0 then (s, none) else
  match findBlock? addr s.blocks with
  | some b =>
    match b.kind with
    | .live rc tag chs =>
      if 1 < rc then
        ({ s with blocks := setBlockKind addr (.live (rc - 1) tag chs) s.blocks }, none)
      else if rc == 1 then
        let sDetached := { s with
          blocks     := setBlockKind addr .reuseSlot s.blocks
          reuseCount := s.reuseCount + 1 }
        let sQueued := chs.foldl dropLazySpec sDetached
        (sQueued, some addr)
      else (s, none)
    | _ => (s, none)
  | none => (s, none)

/-- Reference slab transition corresponding to `proc 0` (`mach_alloc_obj`):
    Pops from uniform size-class free list `0..7` when `1 ≤ nfields ≤ 8` and non-empty; otherwise
    bump-allocates `(max 1 nfields + 1) * 8` bytes at `s.bumpPtr` within `s.heapLimit`. -/
def allocSpec (s : SlabModel) (tag : UInt16) (nfields : Nat) : Option (Nat × SlabModel) :=
  if _hSmall : 1 ≤ nfields ∧ nfields ≤ 8 then
    match popFreeClass (nfields - 1) s.freeEntries with
    | some (addr, free') =>
      some (addr, { s with
        blocks      := setBlockKind addr (.live 1 tag []) s.blocks
        freeEntries := free'
        allocCount  := s.allocCount + 1 })
    | none =>
      let bytes := slabBlockBytes nfields
      if nfields ≤ 0xFFFF ∧ s.bumpPtr + bytes ≤ s.heapLimit then
        let addr := s.bumpPtr
        let blk : SlabBlock := { addr, nfields, kind := .live 1 tag [] }
        some (addr, { s with
          bumpPtr    := s.bumpPtr + bytes
          blocks     := blk :: s.blocks
          allocCount := s.allocCount + 1 })
      else none
  else
    let bytes := slabBlockBytes nfields
    if nfields ≤ 0xFFFF ∧ s.bumpPtr + bytes ≤ s.heapLimit then
      let addr := s.bumpPtr
      let blk : SlabBlock := { addr, nfields, kind := .live 1 tag [] }
      some (addr, { s with
        bumpPtr    := s.bumpPtr + bytes
        blocks     := blk :: s.blocks
        allocCount := s.allocCount + 1 })
    else none

/-- Reference slab transition corresponding to `proc 4` (`mach_reuse_or_alloc`):
    Reuses `.reuseSlot` at `tok` in place (`0` increment to `allocCount`!) when `b.nfields == nfields`,
    or frees a mismatched `.reuseSlot` via `freeShellSpec` and delegates to `allocSpec`. -/
def reuseOrAllocSpec (s : SlabModel) (reuseTok? : Option Nat) (tag : UInt16) (nfields : Nat) :
    Option (Nat × SlabModel) :=
  match reuseTok? with
  | none => allocSpec s tag nfields
  | some addr =>
    if addr < 128 || addr % 2 != 0 then
      allocSpec s tag nfields
    else
      match findBlock? addr s.blocks with
      | some b =>
        if b.kind == .reuseSlot && b.nfields == nfields then
          some (addr, { s with blocks := setBlockKind addr (.live 1 tag []) s.blocks })
        else if b.kind == .reuseSlot then
          allocSpec (freeShellSpec s addr) tag nfields
        else
          allocSpec s tag nfields
      | none => allocSpec s tag nfields

/-- Single step of `proc 6` (`mach_drain_drops`): pops one node from `s.worklist`, lazily drops its
    children via `dropLazySpec`, recycles its shell via `freeShellSpec`, and increments `dropSteps`. -/
def drainDropsStepSpec (s : SlabModel) : Option SlabModel :=
  match s.worklist with
  | [] => none
  | ptr :: rest =>
    let children :=
      match findBlock? ptr s.blocks with
      | some b => b.childrenOf
      | none   => []
    let sPopped  := { s with worklist := rest }
    let sDropped := children.foldl dropLazySpec sPopped
    let sFreed   := freeShellSpec sDropped ptr
    some { sFreed with dropSteps := sFreed.dropSteps + 1 }

/-- Bounded-budget lazy drop drain specification (`proc 6`), returning `(stepsDone, finalSlab)`. -/
def drainDropsSpec : Nat → SlabModel → Nat × SlabModel
  | 0, s => (0, s)
  | budget + 1, s =>
    match drainDropsStepSpec s with
    | none => (0, s)
    | some s' =>
      let (remSteps, sFinal) := drainDropsSpec budget s'
      (remSteps + 1, sFinal)

/-! ## 5. Bounded-Budget Cap & Strict Potential Decrease Proofs -/

/-- Inhabited 3-node chain slab state used to witness `drainDropsSpec` budget preemption & measure drop. -/
def sampleChainSlab : SlabModel :=
  { bumpPtr   := 200
    heapLimit := 4096
    blocks    := [
      { addr := 176, nfields := 2, kind := .queuedDrop 3 [152] },
      { addr := 152, nfields := 2, kind := .live 1 2 [128] },
      { addr := 128, nfields := 2, kind := .live 1 1 [] }
    ]
    worklist  := [176] }

/-- Concrete inhabited witness before `drainDropsSpec_steps_le_maxSteps` & `drainDropsSpec_measure_decreases`:
    Draining `sampleChainSlab` (`drainMeasure = 2*2 + 1 = 5`) with `maxSteps = 2` executes exactly
    `2` steps (`2 ≤ 2`), leaving `[128]` on `worklist` and strictly dropping `drainMeasure`
    `5 → 4 → 3 → 1`! -/
theorem sampleChainSlab_drain_witness :
    let (steps2, sAfter2) := drainDropsSpec 2 sampleChainSlab
    checkSlabDisjoint sampleChainSlab == true &&
    drainMeasure sampleChainSlab == 5 &&
    steps2 == 2 &&
    sAfter2.worklist == [128] &&
    drainMeasure sAfter2 == 1 &&
    checkSlabDisjoint sAfter2 == true := rfl

/-- **Strict Frame-Budget Enforcement Theorem (`stepsDone ≤ maxSteps`):**
    For ALL budgets `maxSteps` and ALL initial heap/worklist states `s`, `drainDropsSpec` performs
    at most `maxSteps` worklist node reclamations. -/
theorem drainDropsSpec_steps_le_maxSteps (maxSteps : Nat) (s : SlabModel) :
    (drainDropsSpec maxSteps s).1 ≤ maxSteps := by
  induction maxSteps generalizing s with
  | zero =>
    simp [drainDropsSpec]
  | succ budget ih =>
    unfold drainDropsSpec
    cases drainDropsStepSpec s with
    | none =>
      dsimp only
      omega
    | some s' =>
      have h := ih s'
      dsimp only
      omega

private theorem countLiveBlocks_setBlockKind_nonLive (addr : Nat) (k : BlockKind)
    (hk : (SlabBlock.mk 0 0 k).isLive = false) (bs : List SlabBlock) :
    countLiveBlocks (setBlockKind addr k bs) ≤ countLiveBlocks bs := by
  induction bs with
  | nil => simp [setBlockKind, countLiveBlocks]
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp only [h, ↓reduceIte, countLiveBlocks]
      have hkl : ({ b with kind := k } : SlabBlock).isLive = false := hk
      simp only [hkl, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, countLiveBlocks]
      omega

private theorem countLiveBlocks_setBlockKind_of_find {addr : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (k : BlockKind) (hfind : findBlock? addr bs = some b) :
    countLiveBlocks (setBlockKind addr k bs) + (if b.isLive then 1 else 0) =
      countLiveBlocks bs + (if ({ b with kind := k } : SlabBlock).isLive then 1 else 0) := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    unfold findBlock? at hfind
    unfold setBlockKind
    by_cases hx : x.addr == addr
    · simp only [hx, ↓reduceIte] at hfind ⊢
      injection hfind with hxb
      subst hxb
      simp only [countLiveBlocks]
      omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
      have hrec := ih hfind
      simp only [countLiveBlocks]
      omega

/-- `dropLazySpec` never increases `2 * liveUniqueNodes + worklist.length` (decreasing it by `1`
    whenever a unique `rc == 1` child is enqueued, and preserving it on scalars and `rc > 1` DAG nodes). -/
theorem dropLazySpec_measure_le (s : SlabModel) (val : Nat) :
    drainMeasure (dropLazySpec s val) ≤ drainMeasure s := by
  unfold dropLazySpec
  by_cases hskip : (val < 128 || val % 2 != 0) = true
  · rw [ite_eq_left hskip]
    exact Nat.le_refl _
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? val s.blocks with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact Nat.le_refl _
      | live rc tag chs =>
        dsimp only
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          have hcnt := countLiveBlocks_setBlockKind_of_find (.live (rc - 1) tag chs) hfind
          have hbLive : b.isLive = true := by
            unfold SlabBlock.isLive; rw [hkind]; simp; omega
          have hkLive : ({ b with kind := .live (rc - 1) tag chs } : SlabBlock).isLive = true := by
            unfold SlabBlock.isLive; dsimp only; simp; omega
          rw [hbLive, hkLive] at hcnt
          simp only [↓reduceIte] at hcnt
          unfold drainMeasure SlabModel.liveUniqueNodes
          dsimp only
          omega
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            have hrc1 : rc = 1 := beq_iff_eq.mp heq1
            have hcnt := countLiveBlocks_setBlockKind_of_find (.queuedDrop tag chs) hfind
            have hbLive : b.isLive = true := by
              unfold SlabBlock.isLive; rw [hkind, hrc1]; rfl
            have hkLive : ({ b with kind := .queuedDrop tag chs } : SlabBlock).isLive = false := rfl
            rw [hbLive, hkLive] at hcnt
            simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
            unfold drainMeasure SlabModel.liveUniqueNodes
            dsimp only [List.length_cons]
            omega
          · rw [ite_eq_right heq1]
            exact Nat.le_refl _

private theorem foldl_dropLazySpec_measure_le (chs : List Nat) (s : SlabModel) :
    drainMeasure (chs.foldl dropLazySpec s) ≤ drainMeasure s := by
  induction chs generalizing s with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (dropLazySpec s c)) (dropLazySpec_measure_le s c)

private theorem freeShellSpec_measure_le (s : SlabModel) (addr : Nat) :
    drainMeasure (freeShellSpec s addr) ≤ drainMeasure s := by
  unfold freeShellSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]
    exact Nat.le_refl _
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact Nat.le_refl _
    | some b =>
      dsimp only
      by_cases hfree : (b.kind == .freeEntry) = true
      · rw [ite_eq_left hfree]
        exact Nat.le_refl _
      · rw [ite_eq_right hfree]
        have hcnt := countLiveBlocks_setBlockKind_nonLive addr .freeEntry rfl s.blocks
        unfold drainMeasure SlabModel.liveUniqueNodes
        dsimp only
        omega

/-- **Lazy-Drop Termination Potential Theorem (`2 * liveUniqueNodes + worklist.length`):**
    Every executed step of `drainDropsStepSpec` strictly decreases `2 * liveUniqueNodes + worklist.length`
    across ALL heap states (including arbitrary `nfields` fanout and shared `rc > 1` DAG nodes). -/
theorem drainDropsSpec_measure_decreases (s s' : SlabModel)
    (hstep : drainDropsStepSpec s = some s') :
    2 * s'.liveUniqueNodes + s'.worklist.length <
      2 * s.liveUniqueNodes + s.worklist.length := by
  change drainMeasure s' < drainMeasure s
  unfold drainDropsStepSpec at hstep
  cases hw : s.worklist with
  | nil => rw [hw] at hstep; nomatch hstep
  | cons ptr rest =>
    rw [hw] at hstep
    dsimp only at hstep
    injection hstep with hs'
    rw [← hs']
    let children := match findBlock? ptr s.blocks with | some b => b.childrenOf | none => []
    let sPopped : SlabModel := { s with worklist := rest }
    let sDropped := children.foldl dropLazySpec sPopped
    let sFreed := freeShellSpec sDropped ptr
    have hpop : drainMeasure sPopped + 1 = drainMeasure s := by
      unfold drainMeasure SlabModel.liveUniqueNodes
      simp [sPopped, hw]
      omega
    have hdrop : drainMeasure sDropped ≤ drainMeasure sPopped :=
      foldl_dropLazySpec_measure_le children sPopped
    have hfree : drainMeasure sFreed ≤ drainMeasure sDropped :=
      freeShellSpec_measure_le sDropped ptr
    have hfin : drainMeasure { sFreed with dropSteps := sFreed.dropSteps + 1 } = drainMeasure sFreed := rfl
    rw [hfin]
    omega

/-- Corollary: when `maxSteps ≥ drainMeasure s`, `drainDropsSpec` completely drains `worklist` to `[]`. -/
theorem drainDropsSpec_complete_of_measure_le (maxSteps : Nat) (s : SlabModel)
    (hcap : drainMeasure s ≤ maxSteps) :
    (drainDropsSpec maxSteps s).2.worklist = [] := by
  induction maxSteps generalizing s with
  | zero =>
    have hm0 : drainMeasure s = 0 := by omega
    unfold drainMeasure at hm0
    have hw0 : s.worklist.length = 0 := by omega
    cases hw : s.worklist with
    | nil => simp [drainDropsSpec, hw]
    | cons _ _ => rw [hw] at hw0; simp at hw0
  | succ budget ih =>
    unfold drainDropsSpec
    cases hstep : drainDropsStepSpec s with
    | none =>
      dsimp only
      unfold drainDropsStepSpec at hstep
      cases hw : s.worklist with
      | nil => rfl
      | cons _ _ => rw [hw] at hstep; nomatch hstep
    | some s' =>
      dsimp only
      have hlt : drainMeasure s' < drainMeasure s :=
        drainDropsSpec_measure_decreases s s' hstep
      exact ih s' (by omega)

/-! ## 6. Slab Spatial Confinement, Pairwise `DisjointRange` & Free-List Conservation Proofs -/

private theorem findBlock?_setBlockKind_self (addr : Nat) (k : BlockKind) (bs : List SlabBlock) :
    findBlock? addr (setBlockKind addr k bs) =
      (findBlock? addr bs).map (fun b => { b with kind := k }) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind findBlock?
    by_cases h : b.addr == addr
    · simp [h]
    · simp [h, ih]

private theorem findBlock?_setBlockKind_ne {a addr : Nat} (hne : a ≠ addr)
    (k : BlockKind) (bs : List SlabBlock) :
    findBlock? a (setBlockKind addr k bs) = findBlock? a bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind findBlock?
    by_cases h : b.addr == addr
    · have hba : b.addr = addr := beq_iff_eq.mp h
      have hne' : (b.addr == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [h, hne']
    · by_cases ha : b.addr == a
      · simp [h, ha]
      · simp [h, ha, ih]

private theorem disjointRangeBool_setKind_right (x b : SlabBlock) (k : BlockKind) :
    disjointRangeBool x { b with kind := k } = disjointRangeBool x b := rfl

private theorem allDisjointFrom_setKind_left (b : SlabBlock) (k : BlockKind) (xs : List SlabBlock) :
    allDisjointFrom { b with kind := k } xs = allDisjointFrom b xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold allDisjointFrom
    rw [ih]
    rfl

private theorem allDisjointFrom_setBlockKind (x : SlabBlock) (addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    allDisjointFrom x (setBlockKind addr k bs) = allDisjointFrom x bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp [h, allDisjointFrom, disjointRangeBool_setKind_right]
    · simp [h, allDisjointFrom, ih]

private theorem pairwiseDisjointBlocks_setBlockKind (addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    pairwiseDisjointBlocks (setBlockKind addr k bs) = pairwiseDisjointBlocks bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp [h, pairwiseDisjointBlocks, allDisjointFrom_setKind_left]
    · simp [h, pairwiseDisjointBlocks, allDisjointFrom_setBlockKind, ih]

private theorem allBlocksInBounds_setBlockKind (bump addr : Nat) (k : BlockKind)
    (bs : List SlabBlock) :
    allBlocksInBounds bump (setBlockKind addr k bs) = allBlocksInBounds bump bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold setBlockKind
    by_cases h : b.addr == addr
    · simp only [h, ↓reduceIte, allBlocksInBounds, blockInBoundsBool, SlabBlock.endAddr, SlabBlock.byteSize]
      rfl
    · simp [h, allBlocksInBounds, ih]

private theorem allBlocksInBounds_mono {b1 b2 : Nat} (hle : b1 ≤ b2) (bs : List SlabBlock)
    (h : allBlocksInBounds b1 bs = true) :
    allBlocksInBounds b2 bs = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1, by omega⟩, ih h.2⟩

private theorem allDisjointFrom_of_inBounds (newBlk : SlabBlock) (bs : List SlabBlock)
    (hIn : allBlocksInBounds newBlk.addr bs = true) :
    allDisjointFrom newBlk bs = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    simp only [allDisjointFrom, disjointRangeBool, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Or.inr hIn.1.2, ih hIn.2⟩

private theorem findBlock?_addr_and_end_le {bump a : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (hIn : allBlocksInBounds bump bs = true) (hfind : findBlock? a bs = some b) :
    b.addr = a ∧ b.endAddr ≤ bump := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    unfold findBlock? at hfind
    by_cases hx : x.addr == a
    · simp only [hx, ↓reduceIte] at hfind
      injection hfind with hxb
      subst hxb
      exact ⟨beq_iff_eq.mp hx, hIn.1.2⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind
      exact ih hIn.2 hfind

private theorem allFreeEntriesValid_cons_newBlk (newBlk : SlabBlock) (bs : List SlabBlock)
    (entries : List (Nat × Nat))
    (hIn : allBlocksInBounds newBlk.addr bs = true)
    (hValid : allFreeEntriesValid bs entries = true) :
    allFreeEntriesValid (newBlk :: bs) entries = true := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid ⊢
    refine ⟨?_, ih hValid.2⟩
    have hv := hValid.1
    unfold freeEntryValid at hv ⊢
    cases hf : findBlock? a bs with
    | none => rw [hf] at hv; nomatch hv
    | some b =>
      rw [hf] at hv
      obtain ⟨hba, hend⟩ := findBlock?_addr_and_end_le hIn hf
      have hlt : b.addr < b.endAddr := b.addr_lt_endAddr
      have hne : (newBlk.addr == a) = false := beq_eq_false_iff_ne.mpr (by omega)
      unfold findBlock?
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hf]
      exact hv

private theorem contains_false_of_nonFree {addr : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (entries : List (Nat × Nat))
    (hValid : allFreeEntriesValid bs entries = true)
    (hfind : findBlock? addr bs = some b)
    (hnotFree : (b.kind == .freeEntry) = false) :
    (entries.map Prod.snd).contains addr = false := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    have hv := hValid.1
    have hne : (addr == a) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      subst heq
      unfold freeEntryValid at hv
      rw [hfind] at hv
      dsimp only at hv
      rw [hnotFree] at hv
      nomatch hv
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff]
    exact ⟨hne, ih hValid.2⟩

private theorem allFreeEntriesValid_setBlockKind_not_contains
    (addr : Nat) (k : BlockKind) (bs : List SlabBlock) (entries : List (Nat × Nat))
    (hnc : (entries.map Prod.snd).contains addr = false) :
    allFreeEntriesValid (setBlockKind addr k bs) entries = allFreeEntriesValid bs entries := by
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨cls, a⟩
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hnc
    have hne : a ≠ addr := fun h => by
      subst h
      simp at hnc
    unfold allFreeEntriesValid freeEntryValid
    rw [findBlock?_setBlockKind_ne hne, ih hnc.2]

private theorem popFreeClass_valid {cls addr : Nat} {entries free' : List (Nat × Nat)}
    {bs : List SlabBlock}
    (hValid : allFreeEntriesValid bs entries = true)
    (hpop : popFreeClass cls entries = some (addr, free')) :
    freeEntryValid bs cls addr = true ∧ allFreeEntriesValid bs free' = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      have hce : c = cls := beq_iff_eq.mp hc
      subst hce
      exact ⟨hValid.1, hValid.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        obtain ⟨hv1, hv2⟩ := ih hValid.2 hsub
        exact ⟨hv1, by simp [allFreeEntriesValid, hValid.1, hv2]⟩

private theorem popFreeClass_mem_sub {cls addr : Nat} {entries free' : List (Nat × Nat)}
    (hpop : popFreeClass cls entries = some (addr, free')) :
    (entries.map Prod.snd).contains addr = true ∧
      ∀ x, (free'.map Prod.snd).contains x = true → (entries.map Prod.snd).contains x = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      subst h1; subst h2
      refine ⟨by simp only [List.map_cons, List.contains_cons, beq_self_eq_true, Bool.true_or], ?_⟩
      intro x hx
      simp only [List.map_cons, List.contains_cons, hx, Bool.or_true]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        subst h1; subst h2
        obtain ⟨hm, hsubM⟩ := ih hsub
        refine ⟨by simp only [List.map_cons, List.contains_cons, hm, Bool.or_true], ?_⟩
        intro x hx
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_true] at hx ⊢
        rcases hx with hxa | hxr
        · exact Or.inl hxa
        · exact Or.inr (hsubM x hxr)

private theorem popFreeClass_nodup {cls addr : Nat} {entries free' : List (Nat × Nat)}
    (hnd : nodupAddrs (entries.map Prod.snd) = true)
    (hpop : popFreeClass cls entries = some (addr, free')) :
    (free'.map Prod.snd).contains addr = false ∧ nodupAddrs (free'.map Prod.snd) = true := by
  induction entries generalizing free' with
  | nil => nomatch hpop
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [List.map_cons, nodupAddrs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    unfold popFreeClass at hpop
    by_cases hc : c == cls
    · simp only [hc, ↓reduceIte] at hpop
      injection hpop with hp
      obtain ⟨h1, h2⟩ := Prod.mk.inj hp
      subst h1; subst h2
      exact ⟨hnd.1, hnd.2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpop
      cases hsub : popFreeClass cls rest with
      | none => rw [hsub] at hpop; nomatch hpop
      | some res =>
        rcases res with ⟨fnd, rst'⟩
        rw [hsub] at hpop
        injection hpop with hp
        obtain ⟨h1, h2⟩ := Prod.mk.inj hp
        subst h1; subst h2
        obtain ⟨hncR, hndR⟩ := ih hnd.2 hsub
        obtain ⟨hmAddr, hsubM⟩ := popFreeClass_mem_sub hsub
        have hne : (fnd == a) = false := by
          apply beq_eq_false_iff_ne.mpr
          intro heq
          subst heq
          rw [hnd.1] at hmAddr
          nomatch hmAddr
        have haNotIn : (rst'.map Prod.snd).contains a = false := by
          cases hca : (rst'.map Prod.snd).contains a with
          | false => rfl
          | true =>
            have hin := hsubM a hca
            rw [hnd.1] at hin
            nomatch hin
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.contains_cons, hne, hncR, Bool.or_self]
        · simp only [List.map_cons, nodupAddrs, haNotIn, hndR, Bool.not_false, Bool.and_self]

/-- `dropLazySpec` preserves `checkSlabDisjoint = true`. -/
theorem dropLazySpec_preserves_disjoint (s : SlabModel) (val : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (dropLazySpec s val) = true := by
  unfold dropLazySpec
  by_cases hskip : (val < 128 || val % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? val s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact hwf
      | live rc tag chs =>
        dsimp only
        have hnotFree : (b.kind == .freeEntry) = false := by rw [hkind]; rfl
        have hwfCopy := hwf
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          simp only [checkSlabDisjoint, Bool.and_eq_true,
                     allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            simp only [checkSlabDisjoint, Bool.and_eq_true,
                       allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                       allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
            exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
          · rw [ite_eq_right heq1]; exact hwfCopy

private theorem foldl_dropLazySpec_preserves_disjoint (chs : List Nat) (s : SlabModel)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (chs.foldl dropLazySpec s) = true := by
  induction chs generalizing s with
  | nil => exact hwf
  | cons c cs ih =>
    simp only [List.foldl_cons]
    exact ih (dropLazySpec s c) (dropLazySpec_preserves_disjoint s c hwf)

/-- `freeShellSpec` preserves `checkSlabDisjoint = true`. -/
theorem freeShellSpec_preserves_disjoint (s : SlabModel) (addr : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (freeShellSpec s addr) = true := by
  unfold freeShellSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hfree : b.kind == .freeEntry with
      | true => simp [hwf]
      | false =>
        have hnotF : ¬(false = true) := Bool.noConfusion
        rw [ite_eq_right hnotF]
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hfree
        have hHeadValid : freeEntryValid (setBlockKind addr .freeEntry s.blocks)
            (sizeClassOf b.nfields) addr = true := by
          unfold freeEntryValid
          rw [findBlock?_setBlockKind_self, hfind]
          dsimp only [Option.map]
          have hcls : (if sizeClassOf b.nfields < 8 then b.nfields == sizeClassOf b.nfields + 1 else true) = true := by
            unfold sizeClassOf
            by_cases hsm : 1 ≤ b.nfields ∧ b.nfields ≤ 8
            · rw [ite_eq_left hsm]
              have hlt8 : b.nfields - 1 < 8 := by omega
              rw [ite_eq_left hlt8, beq_iff_eq]
              omega
            · rw [ite_eq_right hsm]
              have hnlt : ¬(8 < 8) := by decide
              rw [ite_eq_right hnlt]
          simpa using hcls
        have hTailValid : allFreeEntriesValid (setBlockKind addr .freeEntry s.blocks) s.freeEntries = true := by
          rw [allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact hFree
        simp only [checkSlabDisjoint, Bool.and_eq_true,
                   allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind]
        refine ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, ?_⟩, ?_⟩
        · simp only [List.map_cons, nodupAddrs, hnc, hNd, Bool.not_false, Bool.and_self]
        · simp only [allFreeEntriesValid, hHeadValid, hTailValid, Bool.and_self]

/-- `resetSpec` preserves `checkSlabDisjoint = true`. -/
theorem resetSpec_preserves_disjoint (s : SlabModel) (addr : Nat)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (resetSpec s addr).1 = true := by
  unfold resetSpec
  by_cases hskip : (addr < 128 || addr % 2 != 0) = true
  · rw [ite_eq_left hskip]; exact hwf
  · rw [ite_eq_right hskip]
    cases hfind : findBlock? addr s.blocks with
    | none => exact hwf
    | some b =>
      dsimp only
      cases hkind : b.kind with
      | queuedDrop _ _ | reuseSlot | freeEntry => exact hwf
      | live rc tag chs =>
        dsimp only
        have hnotFree : (b.kind == .freeEntry) = false := by rw [hkind]; rfl
        have hwfCopy := hwf
        simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf
        rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
        by_cases hgt : 1 < rc
        · rw [ite_eq_left hgt]
          simp only [checkSlabDisjoint, Bool.and_eq_true,
                     allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hgt]
          by_cases heq1 : (rc == 1) = true
          · rw [ite_eq_left heq1]
            have hDetached : checkSlabDisjoint { s with
                blocks := setBlockKind addr .reuseSlot s.blocks
                reuseCount := s.reuseCount + 1 } = true := by
              simp only [checkSlabDisjoint, Bool.and_eq_true,
                         allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                         allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
              exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
            exact foldl_dropLazySpec_preserves_disjoint chs _ hDetached
          · rw [ite_eq_right heq1]; exact hwfCopy

private theorem bumpAlloc_preserves_disjoint (s : SlabModel) (tag : UInt16) (nfields : Nat)
    (hwf : checkSlabDisjoint s = true)
    (hlim : s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit) :
    let blk : SlabBlock := { addr := s.bumpPtr, nfields, kind := .live 1 tag [] }
    checkSlabDisjoint { s with
      bumpPtr    := s.bumpPtr + slabBlockBytes nfields
      blocks     := blk :: s.blocks
      allocCount := s.allocCount + 1 } = true := by
  dsimp only
  simp only [checkSlabDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, _hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
  let bytes := slabBlockBytes nfields
  let blk : SlabBlock := { addr := s.bumpPtr, nfields, kind := .live 1 tag [] }
  have hbytes8 : bytes % 8 = 0 := by unfold bytes slabBlockBytes; omega
  have hNewIn : allBlocksInBounds (s.bumpPtr + bytes) (blk :: s.blocks) = true := by
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hb1, hb2⟩, ?_⟩, allBlocksInBounds_mono (by omega) s.blocks hIn⟩
    unfold SlabBlock.endAddr SlabBlock.byteSize
    exact Nat.le_refl _
  have hNewDisj : pairwiseDisjointBlocks (blk :: s.blocks) = true := by
    simp only [pairwiseDisjointBlocks, Bool.and_eq_true]
    exact ⟨allDisjointFrom_of_inBounds blk s.blocks hIn, hDisj⟩
  have hNewFree : allFreeEntriesValid (blk :: s.blocks) s.freeEntries = true :=
    allFreeEntriesValid_cons_newBlk blk s.blocks s.freeEntries hIn hFree
  exact ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, hlim⟩, hNewIn⟩, hNewDisj⟩, hNd⟩, hNewFree⟩

/-- `allocSpec` preserves `checkSlabDisjoint = true` on BOTH free-list pop and bump-pointer paths. -/
theorem allocSpec_preserves_disjoint (s s' : SlabModel) (tag : UInt16) (nfields addr : Nat)
    (hwf : checkSlabDisjoint s = true)
    (halloc : allocSpec s tag nfields = some (addr, s')) :
    checkSlabDisjoint s' = true := by
  unfold allocSpec at halloc
  by_cases hSmall : 1 ≤ nfields ∧ nfields ≤ 8
  · rw [dite_eq_left hSmall] at halloc
    cases hpop : popFreeClass (nfields - 1) s.freeEntries with
    | some pair =>
      rcases pair with ⟨fAddr, free'⟩
      rw [hpop] at halloc
      injection halloc with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf ⊢
      rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
      obtain ⟨_hv1, hvRest⟩ := popFreeClass_valid hFree hpop
      obtain ⟨hncF, hndF⟩ := popFreeClass_nodup hNd hpop
      simp only [allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                 allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hncF]
      exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hndF⟩, hvRest⟩
    | none =>
      rw [hpop] at halloc
      dsimp only at halloc
      by_cases hfits : nfields ≤ 0xFFFF ∧ s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit
      · rw [ite_eq_left hfits] at halloc
        injection halloc with hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact bumpAlloc_preserves_disjoint s tag nfields hwf hfits.2
      · rw [ite_eq_right hfits] at halloc
        nomatch halloc
  · rw [dite_eq_right hSmall] at halloc
    by_cases hfits : nfields ≤ 0xFFFF ∧ s.bumpPtr + slabBlockBytes nfields ≤ s.heapLimit
    · rw [ite_eq_left hfits] at halloc
      injection halloc with hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact bumpAlloc_preserves_disjoint s tag nfields hwf hfits.2
    · rw [ite_eq_right hfits] at halloc
      nomatch halloc

/-- `reuseOrAllocSpec` preserves `checkSlabDisjoint = true`. -/
theorem reuseOrAllocSpec_preserves_disjoint (s s' : SlabModel)
    (tok? : Option Nat) (tag : UInt16) (nfields addr : Nat)
    (hwf : checkSlabDisjoint s = true)
    (hreuse : reuseOrAllocSpec s tok? tag nfields = some (addr, s')) :
    checkSlabDisjoint s' = true := by
  unfold reuseOrAllocSpec at hreuse
  cases tok? with
  | none => exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
  | some tAddr =>
    dsimp only at hreuse
    by_cases hskip : (tAddr < 128 || tAddr % 2 != 0) = true
    · rw [ite_eq_left hskip] at hreuse
      exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
    · rw [ite_eq_right hskip] at hreuse
      cases hfind : findBlock? tAddr s.blocks with
      | none =>
        rw [hfind] at hreuse
        exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse
      | some b =>
        rw [hfind] at hreuse
        dsimp only at hreuse
        by_cases hhit : (b.kind == .reuseSlot && b.nfields == nfields) = true
        · rw [ite_eq_left hhit] at hreuse
          injection hreuse with hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          have hnotFree : (b.kind == .freeEntry) = false := by rw [hhit.1]; rfl
          simp only [checkSlabDisjoint, Bool.and_eq_true] at hwf ⊢
          rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
          have hnc := contains_false_of_nonFree s.freeEntries hFree hfind hnotFree
          simp only [allBlocksInBounds_setBlockKind, pairwiseDisjointBlocks_setBlockKind,
                     allFreeEntriesValid_setBlockKind_not_contains _ _ _ _ hnc]
          exact ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, hNd⟩, hFree⟩
        · rw [ite_eq_right hhit] at hreuse
          by_cases hmiss : (b.kind == .reuseSlot) = true
          · rw [ite_eq_left hmiss] at hreuse
            exact allocSpec_preserves_disjoint (freeShellSpec s tAddr) s' tag nfields addr
              (freeShellSpec_preserves_disjoint s tAddr hwf) hreuse
          · rw [ite_eq_right hmiss] at hreuse
            exact allocSpec_preserves_disjoint s s' tag nfields addr hwf hreuse

/-- `drainDropsSpec` preserves `checkSlabDisjoint = true` across all budgets `maxSteps`. -/
theorem drainDropsSpec_preserves_disjoint (maxSteps : Nat) (s : SlabModel)
    (hwf : checkSlabDisjoint s = true) :
    checkSlabDisjoint (drainDropsSpec maxSteps s).2 = true := by
  induction maxSteps generalizing s with
  | zero => exact hwf
  | succ budget ih =>
    unfold drainDropsSpec
    cases hstep : drainDropsStepSpec s with
    | none => exact hwf
    | some s' =>
      dsimp only
      have hwf' : checkSlabDisjoint s' = true := by
        unfold drainDropsStepSpec at hstep
        cases hw : s.worklist with
        | nil => rw [hw] at hstep; nomatch hstep
        | cons ptr rest =>
          rw [hw] at hstep
          dsimp only at hstep
          injection hstep with hs'
          rw [← hs']
          have hpop : checkSlabDisjoint { s with worklist := rest } = true := hwf
          have hdrop := foldl_dropLazySpec_preserves_disjoint
            (match findBlock? ptr s.blocks with | some b => b.childrenOf | none => [])
            { s with worklist := rest } hpop
          have hfree := freeShellSpec_preserves_disjoint _ ptr hdrop
          exact hfree
      exact ih s' hwf'

private theorem allBlocksInBounds_getElem {bump : Nat} {bs : List SlabBlock}
    (hIn : allBlocksInBounds bump bs = true) (i : Nat) (hi : i < bs.length) :
    128 ≤ bs[i].addr ∧ bs[i].addr % 8 = 0 ∧ bs[i].endAddr ≤ bump := by
  induction bs generalizing i with
  | nil => nomatch hi
  | cons b rest ih =>
    simp only [allBlocksInBounds, blockInBoundsBool, Bool.and_eq_true, decide_eq_true_eq] at hIn
    cases i with
    | zero => exact ⟨hIn.1.1.1, hIn.1.1.2, hIn.1.2⟩
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih hIn.2 k (by omega)

private theorem allDisjointFrom_getElem {b : SlabBlock} {bs : List SlabBlock}
    (h : allDisjointFrom b bs = true) (k : Nat) (hk : k < bs.length) :
    DisjointRange b.addr b.byteSize bs[k].addr bs[k].byteSize := by
  induction bs generalizing k with
  | nil => nomatch hk
  | cons x xs ih =>
    simp only [allDisjointFrom, disjointRangeBool, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero =>
      unfold DisjointRange SlabBlock.endAddr at *
      exact h.1
    | succ m =>
      simp only [List.length_cons] at hk
      exact ih h.2 m (by omega)

private theorem pairwiseDisjointBlocks_getElem {bs : List SlabBlock}
    (h : pairwiseDisjointBlocks bs = true) (i j : Nat) (hij : i < j) (hj : j < bs.length) :
    DisjointRange bs[i].addr bs[i].byteSize bs[j].addr bs[j].byteSize := by
  induction bs generalizing i j with
  | nil => nomatch hj
  | cons b rest ih =>
    simp only [pairwiseDisjointBlocks, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ m =>
        simp only [List.length_cons] at hj
        exact allDisjointFrom_getElem h.1 m (by omega)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.length_cons] at hj
        exact ih h.2 i' j' (by omega) (by omega)

private theorem findBlock?_getElem_idx {a : Nat} {bs : List SlabBlock} {b : SlabBlock}
    (hfind : findBlock? a bs = some b) :
    ∃ (k : Nat) (hk : k < bs.length), bs[k] = b := by
  induction bs with
  | nil => nomatch hfind
  | cons x xs ih =>
    unfold findBlock? at hfind
    by_cases hx : x.addr == a
    · simp only [hx, ↓reduceIte] at hfind
      injection hfind with hxb
      exact ⟨0, by simp, hxb⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfind
      obtain ⟨k, hk, hkb⟩ := ih hfind
      exact ⟨k + 1, by simp; omega, hkb⟩

private theorem allFreeEntriesValid_mem {bs : List SlabBlock} {entries : List (Nat × Nat)}
    (hValid : allFreeEntriesValid bs entries = true) {cls fAddr : Nat}
    (hmem : (cls, fAddr) ∈ entries) :
    freeEntryValid bs cls fAddr = true := by
  induction entries with
  | nil => nomatch hmem
  | cons p rest ih =>
    rcases p with ⟨c, a⟩
    simp only [allFreeEntriesValid, Bool.and_eq_true] at hValid
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with h1 h2
      subst h1; subst h2
      exact hValid.1
    · exact ih hValid.2 htail

/-- Concrete inhabited multi-operation slab conservation witness before `slab_alloc_free_non_overlap`
    and `slab_conservation`: allocates two blocks, frees the first, resets/reuses the second, and
    re-allocates the freed slot in $O(1)$ without advancing `bumpPtr`! -/
theorem sampleSlabConservation_witness :
    (match allocSpec {} 10 2 with
     | some (a1, s1) =>
       match allocSpec s1 20 2 with
       | some (a2, s2) =>
         let s3 := freeShellSpec s2 a1
         let (s4, tok?) := resetSpec s3 a2
         match reuseOrAllocSpec s4 tok? 99 2 with
         | some (a2', s5) =>
           match allocSpec s5 30 2 with
           | some (a1', s6) =>
             a1 == 128 && a2 == 152 && a2' == 152 && a1' == 128 &&
             s6.bumpPtr == 176 && s6.reuseCount == 1 && checkSlabDisjoint s6
           | none => false
         | none => false
       | none => false
     | none => false) = true := rfl

/-- **Slab Spatial Confinement & Live/Free Non-Overlap Theorem (`checkSlabDisjoint` Soundness):**
    Whenever `checkSlabDisjoint s = true`:
    1. Every block `s.blocks[i]` lies strictly within `[128, s.bumpPtr)` (`8`-byte aligned, `s.bumpPtr ≤ s.heapLimit`),
    2. Every pair of distinct blocks `i < j` in `s.blocks` satisfies `DisjointRange`,
    3. Every size-class free-list entry `(cls, fAddr) ∈ s.freeEntries` resolves to a `.freeEntry`
       block whose byte interval is `DisjointRange` from **every** live block (`isLive = true`) in `s.blocks`! -/
theorem slab_conservation (s : SlabModel) (hwf : checkSlabDisjoint s = true) :
    (128 ≤ s.bumpPtr ∧ s.bumpPtr % 8 = 0 ∧ s.bumpPtr ≤ s.heapLimit) ∧
    (∀ (i : Nat) (hi : i < s.blocks.length),
      128 ≤ s.blocks[i].addr ∧ s.blocks[i].addr % 8 = 0 ∧ s.blocks[i].endAddr ≤ s.bumpPtr) ∧
    (∀ (i j : Nat) (_hij : i < j) (hj : j < s.blocks.length),
      DisjointRange (s.blocks[i]'(Nat.lt_trans _hij hj)).addr
                    (s.blocks[i]'(Nat.lt_trans _hij hj)).byteSize
                    s.blocks[j].addr s.blocks[j].byteSize) ∧
    (∀ (cls fAddr : Nat), (cls, fAddr) ∈ s.freeEntries →
      ∃ (fb : SlabBlock),
        findBlock? fAddr s.blocks = some fb ∧
        fb.kind = .freeEntry ∧
        ∀ (i : Nat) (hi : i < s.blocks.length),
          s.blocks[i].isLive = true →
          DisjointRange fb.addr fb.byteSize s.blocks[i].addr s.blocks[i].byteSize) := by
  simp only [checkSlabDisjoint, Bool.and_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hIn⟩, hDisj⟩, _hNd⟩, hFree⟩
  refine ⟨⟨hb1, hb2, hb3⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact allBlocksInBounds_getElem hIn i hi
  · intro i j hij hj
    exact pairwiseDisjointBlocks_getElem hDisj i j hij hj
  · intro cls fAddr hmem
    have hfv := allFreeEntriesValid_mem hFree hmem
    unfold freeEntryValid at hfv
    cases hfind : findBlock? fAddr s.blocks with
    | none => rw [hfind] at hfv; nomatch hfv
    | some fb =>
      rw [hfind] at hfv
      simp only [Bool.and_eq_true, beq_iff_eq] at hfv
      have hkind : fb.kind = .freeEntry := hfv.1.1
      obtain ⟨k, hk, hkb⟩ := findBlock?_getElem_idx hfind
      refine ⟨fb, rfl, hkind, ?_⟩
      intro i hi hlive
      have hneIdx : k ≠ i := by
        intro heq
        subst heq
        rw [hkb] at hlive
        unfold SlabBlock.isLive at hlive
        rw [hkind] at hlive
        nomatch hlive
      rcases Nat.lt_trichotomy k i with hlt | heq | hgt
      · have hd := pairwiseDisjointBlocks_getElem hDisj k i hlt hi
        simpa [hkb] using hd
      · exact absurd heq hneIdx
      · have hd := pairwiseDisjointBlocks_getElem hDisj i k hgt hk
        rw [hkb] at hd
        rcases hd with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2

/-- **All-Operations Slab Non-Overlap Preservation Theorem:**
    `checkSlabDisjoint` (and hence pairwise `DisjointRange`, `[128, bumpPtr)` confinement, and
    live/free-list partition disjointness via `slab_conservation`) holds on the initial slab `{}`
    and is preserved across `allocSpec`, `freeShellSpec`, `resetSpec`, `reuseOrAllocSpec`, and
    `drainDropsSpec`. -/
theorem slab_alloc_free_non_overlap :
    checkSlabDisjoint {} = true ∧
    (∀ (s s' : SlabModel) (tag : UInt16) (nfields addr : Nat),
      checkSlabDisjoint s = true → allocSpec s tag nfields = some (addr, s') →
      checkSlabDisjoint s' = true) ∧
    (∀ (s : SlabModel) (addr : Nat),
      checkSlabDisjoint s = true → checkSlabDisjoint (freeShellSpec s addr) = true) ∧
    (∀ (s : SlabModel) (addr : Nat),
      checkSlabDisjoint s = true → checkSlabDisjoint (resetSpec s addr).1 = true) ∧
    (∀ (s s' : SlabModel) (tok? : Option Nat) (tag : UInt16) (nfields addr : Nat),
      checkSlabDisjoint s = true → reuseOrAllocSpec s tok? tag nfields = some (addr, s') →
      checkSlabDisjoint s' = true) ∧
    (∀ (maxSteps : Nat) (s : SlabModel),
      checkSlabDisjoint s = true → checkSlabDisjoint (drainDropsSpec maxSteps s).2 = true) :=
  ⟨rfl,
   allocSpec_preserves_disjoint,
   freeShellSpec_preserves_disjoint,
   resetSpec_preserves_disjoint,
   reuseOrAllocSpec_preserves_disjoint,
   drainDropsSpec_preserves_disjoint⟩

/-! ## 7. Inhabited 7-Node Binary Tree Lifecycle Witness in `Sinter.Ir.evalModule` -/

open AllocBuildM in
/-- A shared leaf and two passes of the bounded worklist. -/
def treeLifecycleDriver : SinterFunc :=
  buildProc "mach_tree_lifecycle_driver" 0 do
    let b0 ← reserveBlock []
    enterBlock b0
    let cZero ← constI64 0
    let cNil  ← constI64 1 -- tagged scalar `(0 <<< 1) ||| 1`
    let cTwo  ← constI64 2

    -- 1. Allocate 7-node binary tree (`N1` shared `rc = 2`, `N2..N7` unique `rc = 1`;
    --    freshly initialized payload words start at null sentinel `0 < 128`, plus explicit tagged `cNil = 1`)
    let n1     ← callI64 procAllocIdx [← constI64 10, cTwo] -- 1280 (shared leaf)
    let n1Keep ← callI64 procDupIdx [n1]                    -- N1.rc := 2

    let n2 ← callI64 procAllocIdx [← constI64 20, cTwo]     -- 1344 (left = N1, right = tagged 1)
    store64 heapViewId n2 n1 8
    store64 heapViewId n2 cNil 16

    let n3 ← callI64 procAllocIdx [← constI64 30, cTwo]     -- 1408 (leaf: null 0, 0)

    let n4 ← callI64 procAllocIdx [← constI64 40, cTwo]     -- 1472 (left = N2, right = N3)
    store64 heapViewId n4 n2 8
    store64 heapViewId n4 n3 16

    let n5 ← callI64 procAllocIdx [← constI64 50, cTwo]     -- 1536 (leaf: null 0, 0)

    let n6 ← callI64 procAllocIdx [← constI64 60, cTwo]     -- 1600 (left = N5, right = null 0)
    store64 heapViewId n6 n5 8

    let n7 ← callI64 procAllocIdx [← constI64 70, cTwo]     -- 1664 (root: left = N4, right = N6)
    store64 heapViewId n7 n4 8
    store64 heapViewId n7 n6 16

    -- 2. O(1) Perceus `mach_reset_obj` + `mach_reuse_or_alloc` on unique root `N7 (1664)`
    let reuseTok   ← callI64 procResetIdx [n7]
    let reusedRoot ← callI64 procReuseAllocIdx [reuseTok, ← constI64 77, cTwo]
    store64 heapViewId reusedRoot n1Keep 8
    store64 heapViewId reusedRoot cNil 16
    let acAfterReuse ← load64 heapViewId cZero offAllocCount -- must still be 7!
    let whAfterReuse ← load64 heapViewId cZero offWorkHead   -- must be 2 (`N4, N6` queued)!

    -- 3. Strict budget drain `mach_drain_drops(maxSteps := 2)`
    let steps1        ← callI64 procDrainDropsIdx [cTwo]     -- must be 2!
    let whAfterDrain1 ← load64 heapViewId cZero offWorkHead  -- must be 1 (`N4` still queued)!

    -- 4. Drain remainder `mach_drain_drops(maxSteps := 16)` & allocate recycled 2-field node
    let steps2       ← callI64 procDrainDropsIdx [← constI64 16] -- must be 3!
    let recycledNode ← callI64 procAllocIdx [← constI64 88, cTwo] -- reissue the lowest released slot

    -- Pack all 6 mid-flight observations into 64-bit return word:
    -- `[recycledNode:24 | steps2:8 | whAfterDrain1:8 | steps1:8 | whAfterReuse:8 | acAfterReuse:8]`
    let w1 ← alu .or64 acAfterReuse (← aluI .shl64 whAfterReuse 8)
    let w2 ← alu .or64 w1 (← aluI .shl64 steps1 16)
    let w3 ← alu .or64 w2 (← aluI .shl64 whAfterDrain1 24)
    let w4 ← alu .or64 w3 (← aluI .shl64 steps2 32)
    let rv ← alu .or64 w4 (← aluI .shl64 recycledNode 40)
    endRet rv

def treeLifecycleModule : SinterModule :=
  { funcs := runtimeFuncs.push treeLifecycleDriver, entryFunc := runtimeFuncs.size.toUInt16 }

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
theorem treeLifecycleModule_wf :
    checkModuleWf treeLifecycleModule = true := by
  rw [checkModuleWf_eq_fast, checkSuffix_eq runtimeFuncs runtimeFuncs_wf _ (by witness_refl)]
  decide +kernel

/-! ### Predecoded kernel evaluator

    Function, instruction and argument indices share immutable tails.
    Register writes replace a 64-bit field of a packed natural. The
    explicit bound retains the old list's ignored out-of-range writes
    and zero reads. Frames retain the previous register value. -/

private structure RegFile where
  count : Nat
  data : Nat := 0
  high : Nat := 0

private def RegFile.read (regs : RegFile) (i : Nat) : UInt64 :=
  (regs.data >>> (64 * i)).toUInt64

private def RegFile.set (regs : RegFile) (i : Nat) (w : UInt64) : RegFile :=
  if i < regs.count then
    let delta := (regs.read i ^^^ w).toNat
    { regs with data := regs.data ^^^ (delta <<< (64*i)) }
  else regs

private def RegFile.hi (regs : RegFile) (r : VReg) : UInt64 :=
  (regs.high >>> (64 * r.toNat)).toUInt64

private def RegFile.pair (regs : RegFile) (r : VReg) (lo hi : UInt64) : RegFile :=
  if r.toNat < regs.count then
    { regs.set r.toNat lo with high := regs.high ^^^ ((regs.hi r ^^^ hi).toNat <<< (64*r.toNat)) }
  else regs

private structure FastAllocFunc where
  numRegs   : Nat
  blocks    : List SinterBlock
  slots     : TailIndex SinterSlot
  argsWords : TailIndex VReg
  nArgs     : Nat

private structure FastAllocFrame where
  callerFunc : Nat
  callerBlk  : Nat
  resumePc   : Nat
  retDst     : Nat
  callerRegs : RegFile

private structure FastAllocArena where
  mask    : UInt64
  byteLen : UInt64
  words   : TailIndex (List UInt8)

/-- The last word retains its actual length, including any guard tail. -/
private def chunkWords : List UInt8 → List (List UInt8)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    [a,b,c,d,e,f,g,h] :: chunkWords rest
  | [] => []
  | rest => [rest]

private def listGetAt? {α : Type} (xs : List α) (i : Nat) : Option α :=
  (xs.drop i).head?

private def fastReadU64List (bs : List UInt8) (off : Nat) : UInt64 :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
  | _ => 0

private def fastWriteU64List (bs : List UInt8) (off : Nat) (val : UInt64) : List UInt8 :=
  let pfx := bs.take off
  let sfx := bs.drop (off + 8)
  let mid : List UInt8 := [
    (val &&& 0xFF).toUInt8,
    ((val >>> 8)  &&& 0xFF).toUInt8,
    ((val >>> 16) &&& 0xFF).toUInt8,
    ((val >>> 24) &&& 0xFF).toUInt8,
    ((val >>> 32) &&& 0xFF).toUInt8,
    ((val >>> 40) &&& 0xFF).toUInt8,
    ((val >>> 48) &&& 0xFF).toUInt8,
    ((val >>> 56) &&& 0xFF).toUInt8
  ]
  pfx ++ mid ++ sfx

-- One head per leaf of the balanced index. Never use a shared tail
-- after a write. Flatten only for unaligned accesses and at return.
private def replaceWord : TailIndex (List UInt8) → Nat → List UInt8 → TailIndex (List UInt8)
  | .leaf _, _, w => .leaf [w]
  | .fork mid l r, i, w =>
    if i < mid then .fork mid (replaceWord l i w) r
    else .fork mid l (replaceWord r (i-mid) w)

private def bytesAux : TailIndex (List UInt8) → List UInt8 → List UInt8
  | .leaf ws, bs => ws.headD [] ++ bs
  | .fork _ l r, bs => bytesAux l (bytesAux r bs)

private def FastAllocArena.bytes (ar : FastAllocArena) := bytesAux ar.words []

private def FastAllocArena.read (ar : FastAllocArena) (off : Nat) : UInt64 :=
  if off % 8 == 0 then fastReadU64List ((ar.words.get? (off / 8)).getD []) 0
  else fastReadU64List ar.bytes off

private def FastAllocArena.write (ar : FastAllocArena) (off : Nat) (v : UInt64) : FastAllocArena :=
  let i := off / 8
  if off % 8 == 0 && ((ar.words.get? i).getD []).length == 8 then
    { ar with words := replaceWord ar.words i (fastWriteU64List [] 0 v) }
  else
    { ar with words := .ofList (chunkWords (fastWriteU64List ar.bytes off v)) }

private def decodeArgsStreamFast : List UInt8 → List VReg
  | b0 :: b1 :: rest => (b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: decodeArgsStreamFast rest
  | _ => []

private def prepFastAllocFunc (fn : SinterFunc) : FastAllocFunc :=
    let sls := fn.decodeAllSlots.getD []
    { numRegs   := fn.numRegs.toNat
      blocks    := fn.blocks.toList
      slots     := .ofList sls
      argsWords := .ofList (decodeArgsStreamFast fn.argsSlab.data.toList)
      nArgs := fn.argsSlab.size / 2 }

private def fastBindRegs (regs : RegFile) (formals : List VReg) (vals : List UInt64) : RegFile :=
  (formals.zip vals).foldl (fun acc (f, v) => acc.set f.toNat v) regs

private def fastEvalSteps (fns : TailIndex FastAllocFunc) :
    Nat → Nat → Nat → Nat → RegFile → List FastAllocFrame → List FastAllocArena →
    Option (UInt64 × List FastAllocArena)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, fid, bid, pc, regs, frames, arenas =>
    match fns.get? fid with
    | none => none
    | some fn =>
      match fn.slots.get? pc with
      | none => none
      | some slot =>
        let rd (r : VReg) : UInt64 := regs.read r.toNat
        let getA (off : UInt16) (cnt : UInt8) : List VReg := (fn.argsWords.suffix off.toNat).take cnt.toNat
        match slot with
        | .const64 _ dst imm =>
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat imm) frames arenas
        | .mov _ dst src =>
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat (rd src)) frames arenas
        | .alu op dst s1 s2 =>
          match evalAlu op (rd s1) (rd s2) with
          | some v => fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
          | none   => none
        | .aluImm op dst s1 imm32 =>
          let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
          match evalAlu op (rd s1) imm64 with
          | some v => fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
          | none   => none
        | .wide op dstLo dstHi s1 s2 s3 =>
          let carry := if s3 == noReg then 0 else rd s3
          let (lo,hi) := evalWide op (rd s1) (rd s2) carry
          fastEvalSteps fns fuel fid bid (pc + 1)
            ((regs.set dstLo.toNat lo).set dstHi.toNat hi) frames arenas
        | .cmp cc is32 dst s1 s2 =>
          let v := evalCmp cc is32 (rd s1) (rd s2)
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .select _ dst cond vt vf =>
          let v := if rd cond != 0 then rd vt else rd vf
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .atomicFence .. =>
          fastEvalSteps fns fuel fid bid (pc+1) regs frames arenas
        | .atomicLoad64 dst _ _ vid i _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat (ar.read off)) frames arenas
        | .atomicStore64 _ _ vid i x _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          fastEvalSteps fns fuel fid bid (pc+1) regs frames (arenas.set vid.toNat (ar.write off (rd x)))
        | .atomicRmw64 op dst _ _ vid i x _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          let old := ar.read off
          let mem := ar.write off (op.apply old (rd x))
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat old) frames (arenas.set vid.toNat mem)
        | .atomicCas64 dst _ _ vid i x y _ d => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (ArenaView.atomicIndex (rd i) d &&& ar.mask).toNat
          let old := ar.read off
          let mem := if old == rd x then arenas.set vid.toNat (ar.write off (rd y)) else arenas
          fastEvalSteps fns fuel fid bid (pc+1) (regs.set dst.toNat old) frames mem
        | .fpSimd op dst a b c imm => do
          let (lo, hi) ← Sinter.Isa.FloatSimd.evalFpSimdCode op
            (rd a) (regs.hi a) (rd b) (regs.hi b) (rd c) (regs.hi c) imm
          fastEvalSteps fns fuel fid bid (pc+1) (regs.pair dst lo hi) frames arenas
        | .sliceLoad .w128 _ dst vid idx _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          fastEvalSteps fns fuel fid bid (pc+1)
            (regs.pair dst (ar.read off) (ar.read (off+8))) frames arenas
        | .sliceStore .w128 _ vid idx valR _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          let mem := (ar.write off (rd valR)).write (off+8) (regs.hi valR)
          fastEvalSteps fns fuel fid bid (pc+1) regs frames (arenas.set vid.toNat mem)
        | .sliceLoad .w8 true dst vid idx _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          let word ← ar.words.get? (off / 8)
          let b ← listGetAt? word (off % 8)
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat b.toUInt64) frames arenas
        | .sliceStore .w8 _ vid idx valR _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          let word ← ar.words.get? (off / 8)
          let ar' := { ar with words := replaceWord ar.words (off / 8) (word.set (off % 8) (rd valR).toUInt8) }
          fastEvalSteps fns fuel fid bid (pc + 1) regs frames (arenas.set vid.toNat ar')
        | .sliceStore .w32 _ vid idx valR _ disp => do
          let ar ← listGetAt? arenas vid.toNat
          let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
          guard (off % 8 == 0)
          let value := (ar.read off &&& 0xffffffff00000000) ||| (rd valR).toUInt32.toUInt64
          fastEvalSteps fns fuel fid bid (pc + 1) regs frames (arenas.set vid.toNat (ar.write off value))
        | .sliceLoad .w64 _ dst vid idx _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let v := ar.read off
            fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .sliceStore .w64 _ vid idx valR _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let ar' := ar.write off (rd valR)
            fastEvalSteps fns fuel fid bid (pc + 1) regs frames (arenas.set vid.toNat ar')
        | .viewLen dst vid _ =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat ar.byteLen) frames arenas
        | .observePt _ _ =>
          fastEvalSteps fns fuel fid bid (pc + 1) regs frames arenas
        | .br tgt aOff aCnt _ =>
          match listGetAt? fn.blocks tgt.toNat with
          | none => none
          | some tb =>
            let vals := (getA aOff aCnt).map rd
            let formals := getA tb.paramsOff tb.paramsCnt
            fastEvalSteps fns fuel fid tgt.toNat tb.startOp.toNat (fastBindRegs regs formals vals) frames arenas
        | .brTable r off count d _ =>
          if off.toNat + count.toNat > fn.nArgs then none else
          let ts := (fn.argsWords.suffix off.toNat).take count.toNat
          let tgt := tableTarget ts d (rd r)
          match listGetAt? fn.blocks tgt.toNat with
          | some tb =>
            if tb.paramsCnt != 0 then none else
            fastEvalSteps fns fuel fid tgt.toNat tb.startOp.toNat regs frames arenas
          | none => none
        | .brCond cond tb tOff tCnt fb fOff fCnt _ =>
          let (tgt, aOff, aCnt) := if rd cond != 0 then (tb, tOff, tCnt) else (fb, fOff, fCnt)
          match listGetAt? fn.blocks tgt.toNat with
          | none => none
          | some tbBlk =>
            let vals := (getA aOff aCnt).map rd
            let formals := getA tbBlk.paramsOff tbBlk.paramsCnt
            fastEvalSteps fns fuel fid tgt.toNat tbBlk.startOp.toNat (fastBindRegs regs formals vals) frames arenas
        | .call _ dst _ cid aOff aCnt _ =>
          match fns.get? cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.suffix entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs {count := callee.numRegs} formals vals
              let fr : FastAllocFrame := {
                callerFunc := fid, callerBlk := bid, resumePc := pc + 1,
                retDst := dst.toNat, callerRegs := regs }
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs (fr :: frames) arenas
        | .tailCall cid aOff aCnt _ =>
          match fns.get? cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.suffix entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs {count := callee.numRegs} formals vals
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs frames arenas
        | .ret _ valR _ =>
          let rv := rd valR
          match frames with
          | [] => some (rv, arenas)
          | fr :: rest =>
            fastEvalSteps fns fuel fr.callerFunc fr.callerBlk fr.resumePc
              (fr.callerRegs.set fr.retDst rv) rest arenas
        | _ => none

/-- Separate validation from preparation so a proved prefix can be
    reused. Index the complete table, including its original call IDs. -/
def ready (fs : List SinterFunc) : Bool := fs.all fun f => f.decodeAllSlots.isSome

def evalFrom (first fuel : Nat) (m : SinterModule) (args : List UInt64)
    (arenas : Array ArenaView) : Option (UInt64 × List (List UInt8)) :=
  if ready (m.funcs.toList.drop first) then
    let fns := TailIndex.ofList (m.funcs.toList.map prepFastAllocFunc)
    match fns.get? m.entryFunc.toNat with
    | none => none
    | some fn =>
      match fn.blocks.head? with
      | none => none
      | some b0 =>
        let formals := (fn.argsWords.suffix b0.paramsOff.toNat).take b0.paramsCnt.toNat
        if formals.length != args.length then none else
        let regs0 := fastBindRegs {count := fn.numRegs} formals args
        let fArenas := arenas.toList.map fun a =>
          { mask := a.maskPow2Minus1, byteLen := a.byteLen, words := .ofList (chunkWords a.bytes.data.toList) }
        (fastEvalSteps fns fuel m.entryFunc.toNat 0 b0.startOp.toNat regs0 [] fArenas).map fun (rv, ars) =>
          (rv, ars.map fun ar => ar.bytes)
  else none

private def replayTwiceWith {α : Type} (observe : FastAllocArena → α)
    (fuel : Nat) (m : SinterModule) (arenas : Array ArenaView) :
    Option (UInt64 × UInt64 × List α) := do
  guard (ready m.funcs.toList)
  let fns := TailIndex.ofList (m.funcs.toList.map prepFastAllocFunc)
  let fn ← fns.get? m.entryFunc.toNat
  let b ← fn.blocks.head?
  guard (b.paramsCnt == 0)
  let run := fastEvalSteps fns fuel m.entryFunc.toNat 0 b.startOp.toNat {count := fn.numRegs} []
  let (p, a) ← run (arenas.toList.map fun v =>
    { mask := v.maskPow2Minus1, byteLen := v.byteLen, words := .ofList (chunkWords v.bytes.data.toList) })
  let (q, out) ← run a
  return (p, q, out.map observe)

/-- Invoke a nullary entry twice without flattening and reparsing
    the heap between calls. Each invocation starts with fresh registers. -/
def replayTwice := replayTwiceWith FastAllocArena.bytes

/-- Inspect individual fields without materializing the entire byte list. -/
def replayTwiceIndexed := replayTwiceWith FastAllocArena.read

/-- Reject any undecodable function before execution, including dead
    procedures. Keep the original fuel, entry arity and byte result. -/
def evalModulePredecoded (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option (UInt64 × List (List UInt8)) := evalFrom 0 fuel m args arenas

private theorem runtime_ready : ready runtimeFuncs.toList = true := by
  apply List.all_eq_true.mpr
  intro f hf
  have h := List.all_eq_true.mp (runtimeFuncs_wf []) f hf
  unfold WfFast.check at h
  cases e : f.decodeAllSlots with
  | some => rfl
  | none => simp [e, WfFast.slices, WfFast.checkSlices, WfFast.checkSlicesAt] at h

theorem eval_ready (fuel : Nat) (m : SinterModule)
    (h : ready m.funcs.toList = true) :
    evalModulePredecoded fuel m = evalFrom m.funcs.size fuel m := by
  funext args ar
  unfold evalModulePredecoded evalFrom
  rw [List.drop_zero, h, show m.funcs.toList.drop m.funcs.size = [] by simp]
  rfl

theorem eval_runtime (fuel : Nat) (m : SinterModule)
    (h : m.funcs.toList.take runtimeFuncs.size = runtimeFuncs.toList) :
    evalModulePredecoded fuel m = evalFrom runtimeFuncs.size fuel m := by
  have eq : ready (m.funcs.toList.drop 0) = ready (m.funcs.toList.drop runtimeFuncs.size) := by
    rw [List.drop_zero]
    conv => lhs; arg 1; rw [← List.take_append_drop runtimeFuncs.size m.funcs.toList, h]
    have ok := runtime_ready
    unfold ready at ok ⊢
    rw [List.all_append, ok, Bool.true_and]
  funext args ar
  unfold evalModulePredecoded evalFrom
  rw [eq]

private def wideResultAt (result : VReg) : Option (UInt64 × UInt64) := do
  let f := SinterFunc.ofSlots "product" 2 .i64 #[.i64,.i64,.tok,.i64,.i64]
    #[{startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 2, tokParam := 2}]
    #[.wide .umulWide64 3 4 0 1 noReg, .ret .i64 result 2] #[0,1]
  let m : SinterModule := {funcs := #[f], entryFunc := 0}
  let xs := [0xffffffffffffffff,0xffffffffffffffff]
  guard (checkModuleWf m)
  let .returned word .. ← evalModule 2 m xs #[] | none
  let (fast,_) ← evalModulePredecoded 2 m xs #[]
  return (word,fast)

set_option maxRecDepth 16384 in
/-- #tooth. Swapping the two destinations or discarding the high half
    breaks agreement with the exact product of two maximal words. -/
theorem predecoded_wide_product :
    wideResultAt 3 = some (1,1) ∧
    wideResultAt 4 = some (0xfffffffffffffffe,0xfffffffffffffffe) := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- The first released slot is issued again. The shared leaf survives
    with one reference and the reused root keeps its address. -/
theorem treeLifecycle_eval_witness :
    (match evalModulePredecoded 4300 treeLifecycleModule [] (mkFreshHeapArenas 2048 64) with
     | some (rv, b0 :: _) =>
       let acAfterReuse  := rv &&& 0xFF
       let whAfterReuse  := (rv >>> 8) &&& 0xFF
       let steps1        := (rv >>> 16) &&& 0xFF
       let whAfterDrain1 := (rv >>> 24) &&& 0xFF
       let steps2        := (rv >>> 32) &&& 0xFF
       let recycledNode  := rv >>> 40
       let sharedLeafHdr := fastReadU64List b0 1280
       let reusedRootHdr := fastReadU64List b0 1664
       let recycledHdr   := fastReadU64List b0 1344
       acAfterReuse == 7 &&
       whAfterReuse == 2 &&
       steps1 == 2 &&
       whAfterDrain1 == 1 &&
       steps2 == 3 &&
       recycledNode == 1344 &&
       fastReadU64List b0 offBumpPtr.toNat == 2048 &&
       fastReadU64List b0 offWorkHead.toNat == 0 &&
       fastReadU64List b0 offAllocCount.toNat == 8 &&
       fastReadU64List b0 offReuseCount.toNat == 1 &&
       fastReadU64List b0 offDropSteps.toNat == 5 &&
       fastReadU64List b0 (256 + offLease.toNat) == 4028 &&
       unpackHdrRc sharedLeafHdr == 1 &&
       unpackHdrTag sharedLeafHdr == 10 &&
       unpackHdrRc reusedRootHdr == 1 &&
       unpackHdrTag reusedRootHdr == 77 &&
       unpackHdrRc recycledHdr == 1 &&
       unpackHdrTag recycledHdr == 88
     | _ => false) = true := by
  rw [eval_runtime]
  · decide +kernel
  · witness_refl

/-! ## 8. `#tooth` Negative / Mutation Refusal Witnesses -/

/-- Mutated `SlabModel` (`#tooth` #1): off-by-one-word bump corruption causing block `[144, 168)`
    to overlap live block `[128, 152)` on `[144, 152)`. -/
def mutatedOverlappingSlab : SlabModel :=
  { bumpPtr     := 176
    heapLimit   := 4096
    blocks      := [
      { addr := 144, nfields := 2, kind := .freeEntry },
      { addr := 128, nfields := 2, kind := .live 1 10 [] }
    ]
    freeEntries := [(1, 144)] }

/-- `#tooth` refusal witness #1: overlapping live & free-list blocks are deterministically rejected. -/
theorem tooth_overlapping_slab_refused :
    checkSlabDisjoint mutatedOverlappingSlab = false := rfl

/-- Mutated `SlabModel` (`#tooth` #2): double-free / use-after-free corruption placing a `.live`
    block's address `128` onto `freeEntries`. -/
def mutatedLiveOnFreeListSlab : SlabModel :=
  { bumpPtr     := 152
    heapLimit   := 4096
    blocks      := [{ addr := 128, nfields := 2, kind := .live 1 10 [] }]
    freeEntries := [(1, 128)] }

/-- `#tooth` refusal witness #2: a live object aliased onto a size-class free list is rejected. -/
theorem tooth_live_on_freelist_refused :
    checkSlabDisjoint mutatedLiveOnFreeListSlab = false := rfl

/-- Mutated `freeShellFunc` reusing stale linear arena token `bFree.tokP` after `sliceStore`
    already consumed `bFree.tokP → tok1`! -/
def mutatedStaleTokFreeShellFunc : SinterFunc :=
  SinterFunc.ofSlots "mach_free_shell_stale_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.const64 .i64 2 0,
      .sliceStore .w64 3 heapViewId 0 2 1 0, -- consumes linear token 1 -> 3
      .sliceStore .w64 4 heapViewId 0 2 1 8, -- STALE linear token 1 reused!
      .const64 .i64 5 0,
      .ret .i64 5 4]
    #[0]

/-- Mutated `allocatorModule` (`#tooth` #3): replaces `proc 5` (`freeShellFunc`) with
    `mutatedStaleTokFreeShellFunc` violating `WireQty.one` linear arena-token threading. -/
def mutatedAllocatorModule : SinterModule :=
  { funcs := runtimeFuncs.set! procFreeShellIdx.toNat mutatedStaleTokFreeShellFunc
    entryFunc := procDrainDropsIdx }

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
/-- `#tooth` refusal witness #3: reusing a stale `WireQty.one` arena token inside `allocatorModule`
    is statically rejected by `checkModuleWf`. -/
theorem tooth_stale_tok_allocator_refused :
    checkModuleWf mutatedAllocatorModule = false := by
  rw [checkModuleWf, ← WfFast.check_eq]
  decide +kernel

/-! ## Packed positive and mutation witnesses -/

open AllocBuildM in
private def scanDriver (reset : Bool) : SinterFunc :=
  buildProc "scan_driver" 0 do
    let entry ← reserveBlock
    enterBlock entry
    let z ← constI64 0
    let layout ← constI64 0x101
    let child ← callI64 procAllocIdx [z,z]
    let _ ← callI64 procDupIdx [child]
    let victim ← callI64 procAllocIdx [z,z]
    let _ ← callI64 procDupIdx [victim]
    let obj ← callI64 procAllocIdx [z,layout]
    store64 heapViewId obj child 8
    store64 heapViewId obj victim 16
    if reset then
      let _ ← callI64 procResetIdx [obj]
      pure ()
    else
      let _ ← callI64 procDropLazyIdx [obj]
      let _ ← callI64 procDrainDropsIdx [← constI64 1]
      pure ()
    let realRc ← load64 heapViewId child
    let victimRc ← load64 heapViewId victim
    endRet (← alu .or64 realRc (← aluI .shl64 victimRc 8))

private def scanTrial (reset mutate : Bool) : Option UInt64 :=
  let funcs := if mutate then
      runtimeFuncs.set! procDrainDropsIdx.toNat (buildDrain fun hdr => do
        AllocBuildM.totalFields (← AllocBuildM.aluI .lshr64 hdr 48))
    else runtimeFuncs
  let m : SinterModule := { funcs := funcs.push (scanDriver reset), entryFunc := funcs.size.toUInt16 }
  (evalModulePredecoded 2300 m [] (mkFreshHeapArenas 2048 64)).map Prod.fst

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
/-- The raw word is literally a live, aligned heap address. Reset and
    drain decrement the scanned child from two to one, leaving the raw
    victim at two. #tooth Changing only the bound corrupts that victim. -/
theorem tooth_raw_alias :
    scanTrial true false = some 0x201 ∧ scanTrial false false = some 0x201 ∧
    scanTrial false true = some 0x101 := by decide +kernel

open AllocBuildM in
private def sharedDriver (publish : Bool) : SinterFunc :=
  buildProc "shared_driver" 0 do
    let entry ← reserveBlock
    enterBlock entry
    let p ← callI64 procAllocIdx [← constI64 77, ← constI64 0x100]
    if publish then
      let _ ← callI64 procPromoteSharedIdx [p]
      pure ()
    let _ ← callI64 procDupIdx [p]
    let _ ← callI64 procDropLazyIdx [p]
    let _ ← callI64 procDropLazyIdx [p]
    endRet (← load64 heapViewId p)

private def sharedTrial (publish : Bool) : Option (UInt64 × UInt64 × UInt64) := do
  let m : SinterModule :=
    { funcs := runtimeFuncs.push (sharedDriver publish), entryFunc := runtimeFuncs.size.toUInt16 }
  let (hdr,heap :: _) ← evalModulePredecoded 1600 m [] (mkFreshHeapArenas 2048 64) | none
  return (hdr, fastReadU64List heap 16, fastReadU64List heap (256 + offOwned.toNat) &&& 1)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
/-- #tooth The same zero header without promotion is a pending local
    drop. Only publication clears ownership and suppresses enqueue. -/
theorem tooth_shared_vs_queued :
    sharedTrial true = some (packSplitHdr 0 77 0 1,0,0) ∧
    sharedTrial false = some (packSplitHdr 0 77 0 1,1,1) := by decide +kernel

end Sinter.Runtime
