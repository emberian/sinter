/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem
import Sinter.Backend.RegAlloc

/-!
# Proof-Carrying Rich Splice Contracts (`Sinter.Splice.Contract`)

Target-agnostic contract layer binding a **pure Lean specification** (usable in `#eval`,
ledger conservation theorems, `SinterSSA`, and native x86-64/ARM64 compilation) to a
**parametric machine-region generator** and **kernel-checked resource & aliasing certificate**:

1. **Compiler-Allocated Non-Overlapping Typed Arena Layout (`ArenaLayout`, `SliceRef`)**:
   Replaces fragile manual magic byte offsets (`384`, `768`, `1536`) with aligned, non-overlapping
   typed arena slots validated by `checkArenaLayout` (`checkArenaLayout_slots_disjoint`).
2. **Linear Slice Aliasing Contracts (`SliceMode`, `SliceParam`, `checkSliceCallSite`)**:
   Expresses `refSlice` (shared read borrow), `mutDisjoint` (exclusive mutable slice), and
   `mutMayAliasInput idx` (in-place-capable output that may exactly equal input `idx` while
   remaining strictly disjoint from every other slice argument `j ≠ idx`, rejecting partial
   overlaps!).
3. **Semantic Precondition & Postcondition Flow (`SliceInvariant`, `FactCtx`)**:
   Flows high-level refined value/slice invariants (such as `canonicalBbLimbs 5`:
   `∀ i < 5, limb[i] < 2013265921`) across splice boundaries as machine-refinement hypotheses,
   and automatically invalidates (`killOverlapping`) any invariant overlapping a mutated slice.
4. **Allocator-Coordinated Register Signatures & Static Resource Rollup (`SpliceRegBinding`, `ResourceBound`)**:
   Coordinates symbolic input/slice-pointer/output/scratch physical register bindings alongside
   hardware-pinned registers and worst-case `(cuBound, stackBytes)` budgets (`maxFrameBytes ≤ 4096`).
-/

set_option autoImplicit false

namespace Sinter.Splice

/-- BabyBear prime modulus `PB = 15 * 2^27 + 1 = 2,013,265,921`. -/
abbrev BB_PRIME : Nat := 2013265921

/-- Solana `sBPFv3` maximum per-frame stack budget in bytes (`SIMD-0189`). -/
abbrev SOLANA_MAX_FRAME_BYTES : Nat := 4096

/-- Little-endian 32-bit word reader matching `Trjitt.Sbpf.readU32LE` definitionally. -/
@[inline] def readU32LEBytes (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

/-- Little-endian 64-bit word reader matching `Trjitt.Sbpf.readU64LE` definitionally. -/
@[inline] def readU64LEBytes (b : ByteArray) (off : Nat) : UInt64 :=
  (readU32LEBytes b off).toUInt64 ||| ((readU32LEBytes b (off + 4)).toUInt64 <<< 32)

/-! ## 1. Typed Non-Overlapping Arena / Scratch Layout -/

abbrev SliceId := Nat

/-- Declarative typed scratch or account-region slot request. -/
structure SlotDecl where
  name    : String
  byteLen : Nat
  align   : Nat := 8
  deriving DecidableEq, Repr, Inhabited

/-- Concrete compiler-allocated slot inside an `ArenaLayout`. -/
structure SliceSlot where
  id      : SliceId
  name    : String
  offset  : Nat
  byteLen : Nat
  align   : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Validated arena layout over `[baseOff, baseOff + capacity)`. -/
structure ArenaLayout where
  baseOff  : Nat
  capacity : Nat
  slots    : Array SliceSlot
  deriving DecidableEq, Repr, Inhabited

/-- Typed sub-slice reference `[slot.offset + subOff, slot.offset + subOff + byteLen)`. -/
structure SliceRef where
  slotId  : SliceId
  subOff  : Nat := 0
  byteLen : Nat
  deriving DecidableEq, Repr, Inhabited

namespace SliceRef

/-- Whole-slot reference covering `[0, slot.byteLen)`. -/
@[inline] def whole (slot : SliceSlot) : SliceRef :=
  { slotId := slot.id, subOff := 0, byteLen := slot.byteLen }

/-- Sub-window `[subOff, subOff + len)` within `slot`. -/
@[inline] def sub (slot : SliceSlot) (subOff len : Nat) : SliceRef :=
  { slotId := slot.id, subOff, byteLen := len }

end SliceRef

/-- Align `off` upward to the next multiple of `align` (`align > 0`). -/
def alignUp (off align : Nat) : Nat :=
  if align == 0 then off
  else
    let rem := off % align
    if rem == 0 then off else off + (align - rem)

/-- Decidable byte-interval disjointness on `[off1, off1 + len1)` and `[off2, off2 + len2)`. -/
@[inline] def disjointIntervals (off1 len1 off2 len2 : Nat) : Bool :=
  decide (off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1)

theorem disjointIntervals_symm (o1 l1 o2 l2 : Nat) :
    disjointIntervals o1 l1 o2 l2 = disjointIntervals o2 l2 o1 l1 := by
  unfold disjointIntervals
  by_cases h : o1 + l1 ≤ o2 ∨ o2 + l2 ≤ o1
  · have h' : o2 + l2 ≤ o1 ∨ o1 + l1 ≤ o2 := h.symm
    simp [h, h']
  · have h' : ¬ (o2 + l2 ≤ o1 ∨ o1 + l1 ≤ o2) := fun hc => h hc.symm
    simp [h, h']

theorem disjointIntervals_sub {o1 L1 o2 L2 s1 l1 s2 l2 : Nat}
    (hd : disjointIntervals o1 L1 o2 L2 = true)
    (h1 : s1 + l1 ≤ L1) (h2 : s2 + l2 ≤ L2) :
    disjointIntervals (o1 + s1) l1 (o2 + s2) l2 = true := by
  unfold disjointIntervals at hd ⊢
  simp only [decide_eq_true_eq] at hd ⊢
  rcases hd with hle | hge
  · left; omega
  · right; omega

private def allocSlotsLoop (limit : Nat) :
    Nat → Nat → List SlotDecl → List SliceSlot → Option (List SliceSlot)
  | _, _, [], acc => some acc.reverse
  | nextId, cursor, d :: rest, acc =>
    if d.align == 0 || d.byteLen == 0 then none
    else
      let aligned := alignUp cursor d.align
      if aligned + d.byteLen ≤ limit then
        let sl : SliceSlot := {
          id := nextId, name := d.name, offset := aligned, byteLen := d.byteLen, align := d.align }
        allocSlotsLoop limit (nextId + 1) (aligned + d.byteLen) rest (sl :: acc)
      else none

/-- Compiler-allocate aligned, non-overlapping slots inside `[baseOff, baseOff + capacity)`. -/
def ArenaLayout.allocAll (baseOff capacity : Nat) (decls : List SlotDecl) : Option ArenaLayout :=
  match allocSlotsLoop (baseOff + capacity) 0 baseOff decls [] with
  | some sls => some { baseOff, capacity, slots := sls.toArray }
  | none     => none

/-- Total validator checking slot indices, non-zero sizes/alignments, alignment divisibility,
    arena bounds `[baseOff, baseOff + capacity)`, and pairwise byte-range disjointness. -/
def checkArenaLayout (layout : ArenaLayout) : Bool :=
  let n := layout.slots.size
  (List.range n).all fun i =>
    let si := layout.slots[i]!
    si.id == i &&
    decide (0 < si.align) &&
    decide (0 < si.byteLen) &&
    decide (layout.baseOff ≤ si.offset) &&
    decide (si.offset + si.byteLen ≤ layout.baseOff + layout.capacity) &&
    decide (si.offset % si.align = 0) &&
    (List.range n).all fun j =>
      decide (i = j) || disjointIntervals si.offset si.byteLen (layout.slots[j]!).offset (layout.slots[j]!).byteLen

/-- Resolve a `SliceRef` against `layout`, checking sub-slice bounds within its parent `SliceSlot`. -/
def SliceRef.absOffset? (layout : ArenaLayout) (ref : SliceRef) : Option Nat :=
  if h : ref.slotId < layout.slots.size then
    let sl := layout.slots[ref.slotId]
    if ref.subOff + ref.byteLen ≤ sl.byteLen then
      some (sl.offset + ref.subOff)
    else none
  else none

theorem checkArenaLayout_slot_in_bounds {layout : ArenaLayout} (hok : checkArenaLayout layout = true)
    {i : Nat} (hi : i < layout.slots.size) :
    let si := layout.slots[i]
    si.id = i ∧ 0 < si.align ∧ 0 < si.byteLen ∧
    layout.baseOff ≤ si.offset ∧
    si.offset + si.byteLen ≤ layout.baseOff + layout.capacity ∧
    si.offset % si.align = 0 := by
  have hall := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
  have hbang : layout.slots[i]! = layout.slots[i] := getElem!_pos layout.slots i hi
  rw [hbang] at hall
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
  exact ⟨hall.1.1.1.1.1.1, hall.1.1.1.1.1.2, hall.1.1.1.1.2, hall.1.1.1.2, hall.1.1.2, hall.1.2⟩

theorem checkArenaLayout_slots_disjoint {layout : ArenaLayout} (hok : checkArenaLayout layout = true)
    {i j : Nat} (hi : i < layout.slots.size) (hj : j < layout.slots.size) (hne : i ≠ j) :
    disjointIntervals layout.slots[i].offset layout.slots[i].byteLen
                      layout.slots[j].offset layout.slots[j].byteLen = true := by
  have hall := List.all_eq_true.mp hok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hall
  have hjAll := List.all_eq_true.mp hall.2 j (List.mem_range.mpr hj)
  have hbi : layout.slots[i]! = layout.slots[i] := getElem!_pos layout.slots i hi
  have hbj : layout.slots[j]! = layout.slots[j] := getElem!_pos layout.slots j hj
  rw [hbi, hbj] at hjAll
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hjAll
  rcases hjAll with heq | hdisj
  · exact absurd heq hne
  · exact hdisj

theorem sliceRef_in_bounds {layout : ArenaLayout} (hok : checkArenaLayout layout = true)
    {ref : SliceRef} {absOff : Nat} (href : ref.absOffset? layout = some absOff) :
    layout.baseOff ≤ absOff ∧ absOff + ref.byteLen ≤ layout.baseOff + layout.capacity := by
  unfold SliceRef.absOffset? at href
  split at href
  · rename_i hlt
    dsimp only at href
    split at href
    · rename_i hsub
      injection href with hEq
      have hsl := checkArenaLayout_slot_in_bounds hok hlt
      omega
    · nomatch href
  · nomatch href

theorem sliceRef_disjoint_of_ne_slots {layout : ArenaLayout} (hok : checkArenaLayout layout = true)
    {r1 r2 : SliceRef} {o1 o2 : Nat}
    (h1 : r1.absOffset? layout = some o1) (h2 : r2.absOffset? layout = some o2)
    (hne : r1.slotId ≠ r2.slotId) :
    disjointIntervals o1 r1.byteLen o2 r2.byteLen = true := by
  unfold SliceRef.absOffset? at h1 h2
  by_cases hs1 : r1.slotId < layout.slots.size
  · simp only [hs1, ↓reduceDIte] at h1
    by_cases hs2 : r2.slotId < layout.slots.size
    · simp only [hs2, ↓reduceDIte] at h2
      split at h1
      · rename_i hsub1
        split at h2
        · rename_i hsub2
          injection h1 with ho1
          injection h2 with ho2
          rw [← ho1, ← ho2]
          exact disjointIntervals_sub (checkArenaLayout_slots_disjoint hok hs1 hs2 hne) hsub1 hsub2
        · nomatch h2
      · nomatch h1
    · simp [hs2] at h2
  · simp [hs1] at h1

/-! ## 2. Linear Slice Aliasing Contracts & Register Constraint Signatures -/

/-- Register placement constraint on a splice operand or result:
    - `.any`: Sinter's register allocator chooses any available physical GPR.
    - `.fixed p`: Pinned to physical register `p` (e.g. `r1, r2, r3` for Solana syscalls). -/
inductive RegPin where
  | any
  | fixed (physReg : UInt8)
  deriving DecidableEq, Repr, Inhabited

namespace RegPin

@[inline] def matchesReg (pin : RegPin) (r : UInt8) : Bool :=
  match pin with
  | .any     => true
  | .fixed p => r == p

end RegPin

/-- Static memory-slice aliasing & mutability discipline for a splice parameter:
    - `refSlice`: Read-only shared borrow (`RefSlice byteLen`).
    - `mutDisjoint`: Exclusive mutable output (`MutSlice byteLen`), strictly disjoint from ALL
      other slice arguments at the call site.
    - `mutMayAliasInput inputIdx`: Mutable output (`MayAliasDst inputIdx byteLen`) that MAY
      equal `sliceArgs[inputIdx]` (exact same base offset & length for zero-copy in-place
      mutation, e.g. `dst == a` in `ext5Mul`), OR be strictly disjoint from `sliceArgs[inputIdx]`
      (forbidding partial overlaps!), and MUST be strictly disjoint from every `j ∉ {self, inputIdx}`. -/
inductive SliceMode where
  | refSlice
  | mutDisjoint
  | mutMayAliasInput (inputIdx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace SliceMode

@[inline] def isMutable : SliceMode → Bool
  | .refSlice           => false
  | .mutDisjoint        => true
  | .mutMayAliasInput _ => true

end SliceMode

/-- Typed memory-slice parameter in a splice contract signature.
    When `consumablePtr = true` (valid only on `.refSlice`), the splice reads all needed bytes
    from its base pointer before modifying scratch temporaries, allowing the register allocator
    to reuse a non-aliased transient slice base register as a scratch register. -/
structure SliceParam where
  name          : String
  mode          : SliceMode
  byteLen       : Nat
  align         : Nat := 4
  ptrPin        : RegPin := .any
  consumablePtr : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Resolve a list of `SliceRef`s against `layout` into concrete absolute byte offsets. -/
def resolveSliceOffsets (layout : ArenaLayout) : List SliceRef → Option (List Nat)
  | []      => some []
  | r :: rs =>
    match r.absOffset? layout, resolveSliceOffsets layout rs with
    | some o, some tail => some (o :: tail)
    | _, _              => none

/-- Check one slice parameter `k` against all call-site slice arguments. -/
def checkOneSliceParam (params : List SliceParam) (args : List SliceRef) (offs : List Nat)
    (k : Nat) : Bool :=
  let pk := params[k]!
  let ak := args[k]!
  let ok := offs[k]!
  let sizeAndAlignOk :=
    decide (0 < pk.align) &&
    decide (pk.byteLen ≤ ak.byteLen) &&
    decide (ok % pk.align = 0)
  let modeOk :=
    match pk.mode with
    | .refSlice => true
    | .mutDisjoint =>
      (List.range params.length).all fun j =>
        decide (j = k) || disjointIntervals ok pk.byteLen offs[j]! (params[j]!).byteLen
    | .mutMayAliasInput idx =>
      decide (idx < params.length) &&
      decide (idx ≠ k) &&
      ((params[idx]!).mode == .refSlice) &&
      (List.range params.length).all fun j =>
        if j == k then true
        else if j == idx then
          (decide (ok = offs[idx]! ∧ pk.byteLen = (params[idx]!).byteLen)) ||
          disjointIntervals ok pk.byteLen offs[idx]! (params[idx]!).byteLen
        else
          disjointIntervals ok pk.byteLen offs[j]! (params[j]!).byteLen
  sizeAndAlignOk && modeOk

/-- Total call-site slice aliasing, bounds, and alignment validator (`checkSliceCallSite`). -/
def checkSliceCallSite (layout : ArenaLayout) (params : List SliceParam) (args : List SliceRef) : Bool :=
  checkArenaLayout layout &&
  decide (params.length = args.length) &&
  match resolveSliceOffsets layout args with
  | none => false
  | some offs =>
    decide (offs.length = params.length) &&
    (List.range params.length).all (checkOneSliceParam params args offs)

theorem resolveSliceOffsets_length {layout : ArenaLayout} {args : List SliceRef} {offs : List Nat}
    (h : resolveSliceOffsets layout args = some offs) :
    offs.length = args.length := by
  induction args generalizing offs with
  | nil =>
    unfold resolveSliceOffsets at h
    injection h with hEq
    rw [← hEq]; rfl
  | cons r rs ih =>
    unfold resolveSliceOffsets at h
    cases hr : r.absOffset? layout with
    | none => simp [hr] at h
    | some o =>
      cases hrs : resolveSliceOffsets layout rs with
      | none => simp [hr, hrs] at h
      | some tail =>
        simp only [hr, hrs] at h
        injection h with hEq
        rw [← hEq, List.length_cons, ih hrs, List.length_cons]

theorem resolveSliceOffsets_getElem {layout : ArenaLayout} {args : List SliceRef} {offs : List Nat}
    (h : resolveSliceOffsets layout args = some offs) {k : Nat}
    (hkA : k < args.length) (hkO : k < offs.length) :
    args[k].absOffset? layout = some offs[k] := by
  induction args generalizing offs k with
  | nil => nomatch hkA
  | cons r rs ih =>
    unfold resolveSliceOffsets at h
    cases hr : r.absOffset? layout with
    | none => simp [hr] at h
    | some o =>
      cases hrs : resolveSliceOffsets layout rs with
      | none => simp [hr, hrs] at h
      | some tail =>
        simp only [hr, hrs] at h
        injection h with hEq
        subst hEq
        cases k with
        | zero => exact hr
        | succ k' =>
          exact ih hrs (Nat.lt_of_succ_lt_succ hkA) (Nat.lt_of_succ_lt_succ hkO)

/-- **Mechanized Call-Site Linear Slice Soundness Theorem:**
    Whenever `checkSliceCallSite layout params args = true`:
    1. All slice offsets resolve inside `[layout.baseOff, layout.baseOff + layout.capacity)` with
       validated length and alignment.
    2. Every `.mutDisjoint` parameter `k` is strictly disjoint in memory from ALL `j ≠ k`.
    3. Every `.mutMayAliasInput idx` parameter `k` either shares the **exact** interval
       `(offs[k] = offs[idx] ∧ byteLen[k] = byteLen[idx])` with read-only input `idx` OR is strictly
       disjoint from `idx` (zero partial overlap!), AND is strictly disjoint from all `j ∉ {k, idx}`! -/
theorem checkSliceCallSite_sound {layout : ArenaLayout} {params : List SliceParam} {args : List SliceRef}
    (hok : checkSliceCallSite layout params args = true) :
    ∃ (offs : List Nat) (hlenOP : offs.length = params.length),
      checkArenaLayout layout = true ∧
      args.length = params.length ∧
      resolveSliceOffsets layout args = some offs ∧
      (∀ k (hk : k < params.length),
        let pk := params[k]
        let ok := offs[k]'(by omega)
        layout.baseOff ≤ ok ∧
        ok + pk.byteLen ≤ layout.baseOff + layout.capacity ∧
        ok % pk.align = 0 ∧
        (pk.mode = .mutDisjoint →
          ∀ j (hj : j < params.length), j ≠ k →
            disjointIntervals ok pk.byteLen (offs[j]'(by omega)) params[j].byteLen = true) ∧
        (∀ idx, pk.mode = .mutMayAliasInput idx →
          ∃ (hidxLt : idx < params.length),
            idx ≠ k ∧
            ((ok = (offs[idx]'(by omega)) ∧ pk.byteLen = params[idx].byteLen) ∨
              disjointIntervals ok pk.byteLen (offs[idx]'(by omega)) params[idx].byteLen = true) ∧
            (∀ j (hj : j < params.length), j ≠ k → j ≠ idx →
              disjointIntervals ok pk.byteLen (offs[j]'(by omega)) params[j].byteLen = true))) := by
  unfold checkSliceCallSite at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hlay, hlenPA⟩, hrest⟩ := hok
  cases hres : resolveSliceOffsets layout args with
  | none => rw [hres] at hrest; nomatch hrest
  | some offs =>
    rw [hres] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨hlenOP, hallK⟩ := hrest
    refine ⟨offs, hlenOP, hlay, hlenPA.symm, rfl, ?_⟩
    intro k hk
    have hkA : k < args.length := by omega
    have hkO : k < offs.length := by omega
    have hOne := List.all_eq_true.mp hallK k (List.mem_range.mpr hk)
    unfold checkOneSliceParam at hOne
    have hpkB : params[k]! = params[k] := getElem!_pos params k hk
    have hakB : args[k]! = args[k] := getElem!_pos args k hkA
    have hokB : offs[k]! = offs[k] := getElem!_pos offs k hkO
    rw [hpkB, hakB, hokB] at hOne
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOne
    obtain ⟨⟨⟨_, hlenPkAk⟩, halignK⟩, hmodeK⟩ := hOne
    have habsK := resolveSliceOffsets_getElem hres hkA hkO
    have hbndK := sliceRef_in_bounds hlay habsK
    refine ⟨hbndK.1, by omega, halignK, ?_, ?_⟩
    · intro hmd j hj hjne
      rw [hmd] at hmodeK
      have hjO : j < offs.length := by omega
      have hjChk := List.all_eq_true.mp hmodeK j (List.mem_range.mpr hj)
      rw [getElem!_pos offs j hjO, getElem!_pos params j hj] at hjChk
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hjChk
      rcases hjChk with rfl | hdisj
      · exact absurd rfl hjne
      · exact hdisj
    · intro idx hma
      rw [hma] at hmodeK
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmodeK
      obtain ⟨⟨⟨hidxLt, hidxNe⟩, _⟩, hallJ⟩ := hmodeK
      have hidxO : idx < offs.length := by omega
      refine ⟨hidxLt, hidxNe, ?_, ?_⟩
      · have hAtIdx := List.all_eq_true.mp hallJ idx (List.mem_range.mpr hidxLt)
        simp only [hidxNe, ↓reduceIte,
          getElem!_pos offs idx hidxO, getElem!_pos params idx hidxLt,
          Bool.or_eq_true, decide_eq_true_eq] at hAtIdx
        exact hAtIdx
      · intro j hj hjNeK hjNeIdx
        have hAtJ := List.all_eq_true.mp hallJ j (List.mem_range.mpr hj)
        have hjO : j < offs.length := by omega
        simp only [hjNeK, hjNeIdx, ↓reduceIte,
          getElem!_pos offs j hjO, getElem!_pos params j hj] at hAtJ
        exact hAtJ

/-! ## 3. Semantic Precondition & Postcondition Flow (`SliceInvariant`, `FactCtx`) -/

/-- Refined semantic invariants on typed arena slices that flow from high-level Lean checks
    into low-level assembly refinement proofs. -/
inductive SliceInvariant where
  /-- Every 32-bit little-endian limb `0 .. numLimbs - 1` is strictly `< 2013265921` (`BB_PRIME`). -/
  | canonicalBbLimbs (numLimbs : Nat)
  /-- At least one byte in `[0, byteLen)` is non-zero. -/
  | nonZeroBytes     (byteLen : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace SliceInvariant

/-- Byte span read by `inv` starting at `absOff`. -/
def footprintBytes : SliceInvariant → Nat
  | .canonicalBbLimbs n => 4 * n
  | .nonZeroBytes n     => n

/-- Mathematical meaning of `inv` on `arenaBytes` at `absOff`. -/
def denote (inv : SliceInvariant) (arenaBytes : ByteArray) (absOff : Nat) : Prop :=
  match inv with
  | .canonicalBbLimbs n =>
    absOff + 4 * n ≤ arenaBytes.size ∧
    ∀ i, i < n → (readU32LEBytes arenaBytes (absOff + 4 * i)).toNat < BB_PRIME
  | .nonZeroBytes n =>
    absOff + n ≤ arenaBytes.size ∧
    ∃ i, i < n ∧ arenaBytes.get! (absOff + i) ≠ 0

theorem denote_frame_outside {inv : SliceInvariant} {b1 b2 : ByteArray} {absOff : Nat}
    (hsz : b2.size = b1.size)
    (hagree : ∀ idx, absOff ≤ idx → idx < absOff + inv.footprintBytes → b2.get! idx = b1.get! idx)
    (h1 : inv.denote b1 absOff) :
    inv.denote b2 absOff := by
  cases inv with
  | canonicalBbLimbs n =>
    dsimp [footprintBytes] at hagree
    obtain ⟨hbnd, hlimbs⟩ := h1
    refine ⟨by omega, fun i hi => ?_⟩
    have hb0 : b2.get! (absOff + 4 * i) = b1.get! (absOff + 4 * i) :=
      hagree _ (by omega) (by omega)
    have hb1 : b2.get! (absOff + 4 * i + 1) = b1.get! (absOff + 4 * i + 1) :=
      hagree _ (by omega) (by omega)
    have hb2 : b2.get! (absOff + 4 * i + 2) = b1.get! (absOff + 4 * i + 2) :=
      hagree _ (by omega) (by omega)
    have hb3 : b2.get! (absOff + 4 * i + 3) = b1.get! (absOff + 4 * i + 3) :=
      hagree _ (by omega) (by omega)
    have hrw : readU32LEBytes b2 (absOff + 4 * i) = readU32LEBytes b1 (absOff + 4 * i) := by
      unfold readU32LEBytes
      rw [hb0, hb1, hb2, hb3]
    rw [hrw]
    exact hlimbs i hi
  | nonZeroBytes n =>
    dsimp [footprintBytes] at hagree
    obtain ⟨hbnd, i, hi, hnz⟩ := h1
    refine ⟨by omega, i, hi, ?_⟩
    rw [hagree (absOff + i) (by omega) (by omega)]
    exact hnz

end SliceInvariant

/-- Precondition required on `sliceArgs[sliceParamIdx]` before entering a splice. -/
structure PrecondSpec where
  sliceParamIdx : Nat
  inv           : SliceInvariant
  deriving DecidableEq, Repr, Inhabited

/-- Postcondition established on `sliceArgs[sliceParamIdx]` upon splice completion. -/
structure PostcondSpec where
  sliceParamIdx : Nat
  inv           : SliceInvariant
  deriving DecidableEq, Repr, Inhabited

/-- Compile-time proof-flow context tracking established `SliceInvariant`s on `SliceRef`s. -/
abbrev FactCtx := List (SliceRef × SliceInvariant)

namespace FactCtx

/-- Semantic validity of `ctx` in `arenaBytes` under `layout`. -/
def holds (layout : ArenaLayout) (ctx : FactCtx) (arenaBytes : ByteArray) : Prop :=
  ∀ ref inv, (ref, inv) ∈ ctx →
    ∃ absOff, ref.absOffset? layout = some absOff ∧
      inv.footprintBytes ≤ ref.byteLen ∧
      inv.denote arenaBytes absOff

/-- True iff `ctx` contains an exact witness `(targetRef, inv)`. -/
def hasFact (ctx : FactCtx) (targetRef : SliceRef) (inv : SliceInvariant) : Bool :=
  ctx.any fun (r, i) => r == targetRef && i == inv

/-- Check that every precondition in `reqs` is present in `ctx` for `sliceArgs`. -/
def checkPreconds (ctx : FactCtx) (sliceArgs : List SliceRef) (reqs : List PrecondSpec) : Bool :=
  reqs.all fun req =>
    decide (req.sliceParamIdx < sliceArgs.length) &&
    hasFact ctx sliceArgs[req.sliceParamIdx]! req.inv

/-- Invalidate by the bytes read by the fact, not the capacity of its
    reference. An empty read or write cannot conflict. -/
def killRange (layout : ArenaLayout) (ctx : FactCtx) (off len : Nat) : FactCtx :=
  ctx.filter fun (r, inv) =>
    match r.absOffset? layout with
    | none => false
    | some start => decide (inv.footprintBytes = 0 ∨ len = 0) ||
        disjointIntervals start inv.footprintBytes off len

/-- Exact survival criterion in terms of shared absolute byte indices.
    This accounts for aliases with different origins and lengths. -/
theorem mem_killRange {layout : ArenaLayout} {ctx : FactCtx} {off len : Nat}
    {r : SliceRef} {inv : SliceInvariant} {start : Nat}
    (resolved : r.absOffset? layout = some start) :
    (r,inv) ∈ killRange layout ctx off len ↔ (r,inv) ∈ ctx ∧
      ∀ i, start ≤ i → i < start + inv.footprintBytes → i < off ∨ off + len ≤ i := by
  simp only [killRange,List.mem_filter,resolved,Bool.or_eq_true,disjointIntervals,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h i lo hi; omega
  · intro h
    have a := h start
    have b := h off
    omega

/-- An unresolved mutation has no proven frame. -/
def killOverlapping (layout : ArenaLayout) (ctx : FactCtx) (mutRef : SliceRef) : FactCtx :=
  match mutRef.absOffset? layout with
  | none => []
  | some mutOff => killRange layout ctx mutOff mutRef.byteLen

/-- Intersect two branch `FactCtx`s at a control-flow join (`ite`). -/
def intersect (ctxA ctxB : FactCtx) : FactCtx :=
  ctxA.filter fun (r, inv) => hasFact ctxB r inv

theorem hasFact_sound {layout : ArenaLayout} {ctx : FactCtx} {arenaBytes : ByteArray}
    (hctx : holds layout ctx arenaBytes) {ref : SliceRef} {inv : SliceInvariant}
    (hhas : hasFact ctx ref inv = true) :
    ∃ absOff, ref.absOffset? layout = some absOff ∧
      inv.footprintBytes ≤ ref.byteLen ∧
      inv.denote arenaBytes absOff := by
  unfold hasFact at hhas
  obtain ⟨⟨r, i⟩, hmem, hbeq⟩ := List.any_eq_true.mp hhas
  simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
  rw [← hbeq.1, ← hbeq.2]
  exact hctx r i hmem

/-- **Precondition Flow Soundness:**
    If `checkPreconds ctx sliceArgs reqs = true` and `FactCtx.holds layout ctx arenaBytes`,
    then every semantic `SliceInvariant` in `reqs` holds on `arenaBytes`! -/
theorem checkPreconds_sound {layout : ArenaLayout} {ctx : FactCtx}
    {sliceArgs : List SliceRef} {reqs : List PrecondSpec} {arenaBytes : ByteArray}
    (hctx : holds layout ctx arenaBytes)
    (hok : checkPreconds ctx sliceArgs reqs = true) :
    ∀ req ∈ reqs, ∃ (hlt : req.sliceParamIdx < sliceArgs.length) (absOff : Nat),
      sliceArgs[req.sliceParamIdx].absOffset? layout = some absOff ∧
      req.inv.footprintBytes ≤ sliceArgs[req.sliceParamIdx].byteLen ∧
      req.inv.denote arenaBytes absOff := by
  intro req hmem
  have h1 := List.all_eq_true.mp hok req hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hlt, hhas⟩ := h1
  rw [getElem!_pos sliceArgs req.sliceParamIdx hlt] at hhas
  obtain ⟨absOff, habs, hfp, hden⟩ := hasFact_sound hctx hhas
  exact ⟨hlt, absOff, habs, hfp, hden⟩

theorem killRange_sound {layout : ArenaLayout} {ctx : FactCtx}
    {off len : Nat} {b1 b2 : ByteArray} (hsz : b2.size = b1.size)
    (hframe : ∀ i, (i < off ∨ off + len ≤ i) → b2.get! i = b1.get! i)
    (hctx : holds layout ctx b1) : holds layout (killRange layout ctx off len) b2 := by
  intro r inv mem
  obtain ⟨start,get,fit,den⟩ := hctx r inv (List.mem_filter.mp mem).1
  have outside := ((mem_killRange get).mp mem).2
  exact ⟨start,get,fit,SliceInvariant.denote_frame_outside hsz
    (fun i lo hi => hframe i (outside i lo hi)) den⟩

/-- **Mutation Invalidation Soundness:**
    Whenever `arenaBytes'` mutates only bytes inside `[mutOff, mutOff + mutRef.byteLen)`,
    `killOverlapping` preserves `FactCtx.holds` on `arenaBytes'`! -/
theorem killOverlapping_sound {layout : ArenaLayout} {ctx : FactCtx}
    {mutRef : SliceRef} {mutOff : Nat} {b1 b2 : ByteArray}
    (hmut : mutRef.absOffset? layout = some mutOff)
    (hsz : b2.size = b1.size)
    (hframe : ∀ idx, (idx < mutOff ∨ mutOff + mutRef.byteLen ≤ idx) → b2.get! idx = b1.get! idx)
    (hctx : holds layout ctx b1) :
    holds layout (killOverlapping layout ctx mutRef) b2 := by
  rw [killOverlapping,hmut]
  exact killRange_sound hsz hframe hctx

theorem intersect_sound_left {layout : ArenaLayout} {ctxA ctxB : FactCtx} {b : ByteArray}
    (hA : holds layout ctxA b) :
    holds layout (intersect ctxA ctxB) b := by
  intro ref inv hmem
  exact hA ref inv (List.mem_filter.mp hmem).1

theorem intersect_sound_right {layout : ArenaLayout} {ctxA ctxB : FactCtx} {b : ByteArray}
    (hB : holds layout ctxB b) :
    holds layout (intersect ctxA ctxB) b := by
  intro ref inv hmem
  exact hasFact_sound hB (List.mem_filter.mp hmem).2

end FactCtx

/-! ## 4. Allocator-Coordinated Register Binding & Static `(CU, Stack)` Budget Rollup -/

/-- Concrete physical register assignment chosen by Sinter's register allocator for a splice site. -/
structure SpliceRegBinding where
  inRegs      : List UInt8 := []
  sliceRegs   : List UInt8 := []
  outRegs     : List UInt8 := []
  scratchRegs : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- Worst-case static compute-unit (`cuBound`) and frame-stack byte (`stackBytes`) envelope. -/
structure ResourceBound where
  cuBound    : Nat
  stackBytes : Nat
  deriving DecidableEq, Repr, Inhabited

namespace ResourceBound

@[inline] def zero : ResourceBound := { cuBound := 0, stackBytes := 0 }

@[inline] def seq (a b : ResourceBound) : ResourceBound :=
  { cuBound := a.cuBound + b.cuBound, stackBytes := max a.stackBytes b.stackBytes }

@[inline] def branch (setupCu : Nat) (a b : ResourceBound) : ResourceBound :=
  { cuBound := setupCu + max a.cuBound b.cuBound, stackBytes := max a.stackBytes b.stackBytes }

@[inline] def loop (iters : Nat) (iterBody : ResourceBound) : ResourceBound :=
  { cuBound := iters * iterBody.cuBound, stackBytes := iterBody.stackBytes }

end ResourceBound

/-- Total static validator for compute-unit budget `cuCap` and Solana's `4,096 B` frame limit. -/
@[inline] def checkResourceBudget (rb : ResourceBound) (cuCap : Nat) : Bool :=
  decide (rb.cuBound ≤ cuCap ∧ rb.stackBytes ≤ SOLANA_MAX_FRAME_BYTES)

theorem checkResourceBudget_sound {rb : ResourceBound} {cuCap : Nat}
    (hok : checkResourceBudget rb cuCap = true) :
    rb.cuBound ≤ cuCap ∧ rb.stackBytes ≤ SOLANA_MAX_FRAME_BYTES := by
  unfold checkResourceBudget at hok
  exact of_decide_eq_true hok

theorem resourceBound_seq_sound {a b : ResourceBound} {cuA cuB : Nat}
    (ha : cuA ≤ a.cuBound) (hb : cuB ≤ b.cuBound) :
    cuA + cuB ≤ (a.seq b).cuBound ∧
    a.stackBytes ≤ (a.seq b).stackBytes ∧
    b.stackBytes ≤ (a.seq b).stackBytes := by
  unfold ResourceBound.seq
  dsimp only
  exact ⟨by omega, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

end Sinter.Splice
