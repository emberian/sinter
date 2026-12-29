/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.ArrayLayout
import Trjitt.ByteBounds
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem

/-!
# Zero-C Size-Class Slab & Bounded-Budget Lazy-Drop Allocator in `SinterSSA` (`Sinter.Runtime.Allocator`)

Implements the standalone `Mach` runtime heap and Perceus memory-recycling engine directly as 14
verified `SinterSSA` procedures (`0` C runtime lines, `0` `mimalloc`, `0` `libleanshared`):

1. **Two-Arena Zero-C Memory Geometry**:
   - **`Arena 0` (`heapViewId = 0`)**:
     - `[0..128)`: 128-byte Slab Control Block (`bumpPtr`, `heapLimit`, `workHead`, `allocCount`,
       `reuseCount`, `dropSteps`, 8 uniform size-class free-list heads `offFreeList 1..8` at
       `[48..112)`, and variable/`0`-field slab head at `112`).
     - `[128..heapLimit)`: 8-byte aligned boxed object heap (`(ptr &&& 1) == 0`, `ptr ≥ 128`).
       Tagged unboxed scalars satisfy `(w &&& 1) == 1` or `w < 128` (`0` null/sentinel).
   - **`Arena 1` (`worklistViewId = 1`)**:
     - Bounded LIFO lazy-drop worklist stack storing 64-bit queued object offsets at `idx * 8`,
       eliminating unbounded recursive drop cascades so every 1 kHz frame tick bounds reclamation
       work strictly by `maxSteps`.

2. **Core `SinterSSA` Runtime Procedures (`runtimeFuncs`)**:
   - `proc 0` (`mach_alloc_obj`): $O(1)$ size-class free-list pop (`1..8` fields) or bump-pointer
     carve with OOM trap check (`bumpPtr + bytes ≤ heapLimit`).
   - `proc 1` (`mach_dup_val`): 1-branch unboxed scalar short-circuit or `rc + 1` header update.
   - `proc 2` (`mach_drop_lazy`): $O(1)$ non-recursive RC decrement; decrements in place when
     `rc > 1`, or clears `rc := 0` and pushes `val` onto `Arena 1` worklist when `rc == 1`.
   - `proc 3` (`mach_reset_obj`): $O(1)$-depth Perceus `reset`; decrements and returns `0` when
     `rc > 1`, or lazily enqueues unique children via `proc 2`, clears `rc := 0`, increments
     `reuseCount`, and returns `scrut` as an in-place reuse shell token when `rc == 1`.
   - `proc 4` (`mach_reuse_or_alloc`): Perceus `reuse` fast path writing the new header in place at
     `reuseTok` (`0` increment to `allocCount`!) when size class matches, or recycling mismatched
     shells via `proc 5` and tail-calling `proc 0`.
   - `proc 5` (`mach_free_shell`): Links a drained or unused shell onto its size-class free list.
   - `proc 6` (`mach_drain_drops`): Bounded-budget worklist drain loop executing at most `maxSteps`
     node reclamations per invocation (`stepsDone ≤ maxSteps`).

3. **Mechanized Soundness, Termination, Disjointness & `#tooth` Refusal Proofs**:
   - `allocatorModule_wf`: `checkModuleWf allocatorModule = true` (SSA dominance, `WireQty.one`
     linear state tokens, and coarse `ObservePt` loop-back-edge slack).
   - `drainDropsSpec_steps_le_maxSteps` & `drainDropsSpec_measure_decreases`: strict budget cap
     `stepsDone ≤ maxSteps` and strict decrease of `2 * liveUniqueNodes + worklist.length` on every
     drain step across arbitrary shared DAGs.
   - `slab_alloc_free_non_overlap` & `slab_conservation`: pairwise `DisjointRange` and
     `[128, bumpPtr)` confinement preserved across `allocSpec`, `freeShellSpec`, `resetSpec`,
     `reuseOrAllocSpec`, and `drainDropsSpec`.
   - `treeLifecycle_eval_witness`: concrete 7-node binary tree (6 unique + 1 shared `rc = 2` leaf)
     executed end-to-end through `Sinter.Ir.evalModule`, demonstrating $O(1)$ `reset`/`reuse`,
     `maxSteps = 2` budget preemption, full worklist drain preserving the `rc = 1` shared leaf,
     and $O(1)$ free-list recycling without advancing `bumpPtr`.
   - `tooth_overlapping_slab_refused` & `tooth_stale_tok_allocator_refused`: `#tooth` mutation
     refusal theorems.
-/

set_option autoImplicit false

namespace Sinter.Runtime

open Trjitt.FastByteSlab
open Sinter.Ir

/-! ## 1. Arena IDs, Control-Block Layout & 64-Bit Header Convention -/

/-- `Arena 0`: Slab Control Block `[0..128)` + Boxed Object Heap `[128..heapLimit)`. -/
def heapViewId : UInt16 := 0

/-- `Arena 1`: Bounded Drop Worklist LIFO stack of `UInt64` object offsets at `idx * 8`. -/
def worklistViewId : UInt16 := 1

/-- Control-block offset `0`: next bump allocation byte offset (initialized to `128`). -/
def offBumpPtr : UInt32 := 0

/-- Control-block offset `8`: byte capacity limit of `Arena 0` (`heapLimit`). -/
def offHeapLimit : UInt32 := 8

/-- Control-block offset `16`: current number of queued pointers on `Arena 1` worklist. -/
def offWorkHead : UInt32 := 16

/-- Control-block offset `24`: monotonic counter of `mach_alloc_obj` (bump + free-list) allocations. -/
def offAllocCount : UInt32 := 24

/-- Control-block offset `32`: monotonic counter of `mach_reset_obj` in-place shell detachments. -/
def offReuseCount : UInt32 := 32

/-- Control-block offset `40`: cumulative worklist nodes drained by `mach_drain_drops`. -/
def offDropSteps : UInt32 := 40

/-- Control-block byte offset of the free-list head for `nfields` payload slots:
    `48 + 8 * (nfields - 1)` for `1 ≤ nfields ≤ 8` (`[48..104]`), and `112` for variable/`0`-field blocks. -/
def offFreeList (nfields : Nat) : UInt32 :=
  if 1 ≤ nfields ∧ nfields ≤ 8 then
    (48 + 8 * (nfields - 1)).toUInt32
  else
    112

/-- First byte offset available for boxed heap objects in `Arena 0` (immediately after `[0..128)`). -/
def heapDataStart : UInt64 := 128

/-- Test whether a 64-bit runtime word is an aligned boxed heap pointer (`(ptr &&& 1) == 0` and `ptr ≥ 128`). -/
@[inline] def isBoxedPtr (w : UInt64) : Bool :=
  (w &&& 1) == 0 && heapDataStart ≤ w

/-- A layout is a pair of bytes, scan count first. -/
abbrev packHdr := Perceus.packObjHdr
abbrev packSplitHdr := Perceus.packSplitObjHdr
abbrev unpackHdrRc := Perceus.unpackObjRc
abbrev unpackHdrTag := Perceus.unpackObjTag
abbrev unpackHdrNumScanFields := Perceus.unpackObjNumScanFields
abbrev unpackHdrNumRawWords := Perceus.unpackObjNumRawWords
abbrev unpackHdrNFields := Perceus.unpackObjTotalFields

theorem packHdr_sample_witness :
    let h := packSplitHdr 2 77 2 3
    unpackHdrRc h == 2 && unpackHdrTag h == 77 && unpackHdrNFields h == 5 := rfl

#trjitt_verify_axioms packHdr_sample_witness

theorem unpack_packHdr (rc : UInt32) (tag : UInt16) (scan raw : UInt8) :
    let h := packSplitHdr rc tag scan raw
    unpackHdrRc h = rc ∧ unpackHdrTag h = tag ∧
    unpackHdrNumScanFields h = scan ∧ unpackHdrNumRawWords h = raw ∧
    unpackHdrNFields h = scan.toUInt16 + raw.toUInt16 :=
  Perceus.unpack_packSplitObjHdr rc tag scan raw

#trjitt_verify_axioms unpack_packHdr

/-! ## 2. Local `StateM` SSA & `WireQty.one` Linear-Token Procedure Builder -/

/-- Procedure indices inside `runtimeFuncs`. -/
def procAllocIdx      : UInt16 := 0
def procDupIdx        : UInt16 := 1
def procDropLazyIdx   : UInt16 := 2
def procResetIdx      : UInt16 := 3
def procReuseAllocIdx : UInt16 := 4
def procFreeShellIdx  : UInt16 := 5
def procDrainDropsIdx : UInt16 := 6

private structure BlkHandle where
  id     : UInt16
  params : List VReg
  tokP   : VReg
  pOff   : UInt16
  pCnt   : UInt8

/-- Iota-strict builder state (`O(1)` list-cons accumulators + explicit `Nat` counters so kernel
    WHNF reduces procedure assembly in `O(N)` steps with zero `StateT` `2^N` beta-duplication). -/
private structure FnBuildSt where
  nRegs    : Nat := 0
  nBlks    : Nat := 0
  nSlots   : Nat := 0
  nArgs    : Nat := 0
  regsRev  : List ValTy := []
  blksRev  : List (Nat × SinterBlock) := []
  slotsRev : List SinterSlot := []
  argsRev  : List VReg := []
  curBlk   : UInt16 := 0
  curStart : Nat := 0
  curParO  : UInt16 := 0
  curParC  : UInt8 := 0
  curTokP  : VReg := 0
  liveTok  : VReg := 0

private structure AllocBuildM (α : Type) where
  run : FnBuildSt → α × FnBuildSt

private instance : Monad AllocBuildM where
  pure a := ⟨fun s => (a, s)⟩
  bind m f := ⟨fun s =>
    match m.run s with
    | (a, ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩) =>
      (f a).run ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩⟩

namespace AllocBuildM

def freshReg (ty : ValTy) : AllocBuildM VReg :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (nr.toUInt16, ⟨nr + 1, nb, ns, na, ty :: rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def mapFreshRegs : List ValTy → AllocBuildM (List VReg)
  | [] => pure []
  | ty :: tys => do
    let r ← freshReg ty
    let rs ← mapFreshRegs tys
    return (r :: rs)

def pushArgs (rs : List VReg) : AllocBuildM (UInt16 × UInt8) :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    let cnt := rs.length
    ((na.toUInt16, cnt.toUInt8),
     ⟨nr, nb, ns, na + cnt, rr, br, sr, rs.reverse ++ ar, cb, cs, po, pc, tp, lt⟩)⟩

def peekLiveTok : AllocBuildM VReg :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (lt, ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def setLiveTok (tokOut : VReg) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, _⟩ =>
    ((), ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, tokOut⟩)⟩

def reserveBlock (paramTys : List ValTy := []) : AllocBuildM BlkHandle := do
  let params ← mapFreshRegs paramTys
  let tokP ← freshReg .tok
  let (pOff, pCnt) ← pushArgs params
  let id ← (⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    (nb.toUInt16, ⟨nr, nb + 1, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩ : AllocBuildM UInt16)
  return { id, params, tokP, pOff, pCnt }

def enterBlock (b : BlkHandle) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, _, _, _, _, _, _⟩ =>
    ((), ⟨nr, nb, ns, na, rr, br, sr, ar, b.id, ns, b.pOff, b.pCnt, b.tokP, b.tokP⟩)⟩

def emit (sl : SinterSlot) : AllocBuildM Unit :=
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    ((), ⟨nr, nb, ns + 1, na, rr, br, sl :: sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def sealBlock (term : SinterSlot) : AllocBuildM Unit := do
  emit term
  ⟨fun ⟨nr, nb, ns, na, rr, br, sr, ar, cb, cs, po, pc, tp, lt⟩ =>
    let blk : SinterBlock := {
      startOp   := cs.toUInt32
      endOp     := ns.toUInt32
      paramsOff := po
      paramsCnt := pc
      tokParam  := tp }
    ((), ⟨nr, nb, ns, na, rr, (cb.toNat, blk) :: br, sr, ar, cb, cs, po, pc, tp, lt⟩)⟩

def constI64 (imm : UInt64) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.const64 .i64 d imm)
  return d

def alu (op : AluOp) (a b : VReg) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.alu op d a b)
  return d

/-- Emit `aluImm` strictly for positive 31-bit immediates (`imm < 0x80000000`) so `Int32` sign-extension is exact. -/
def aluI (op : AluOp) (a : VReg) (imm : UInt32) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.aluImm op d a imm)
  return d

/-- The scan bound is just the low byte. Slab classes count both bytes.
    Keep high bits of oversized requests until the allocation trap checks them. -/
private def totalFields (layout : VReg) : AllocBuildM VReg := do
  alu .add64 (← aluI .and64 layout 255) (← aluI .lshr64 layout 8)

def cmp (cc : CmpCond) (a b : VReg) (is32 : Bool := false) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.cmp cc is32 d a b)
  return d

def sel (cond vt vf : VReg) : AllocBuildM VReg := do
  let d ← freshReg .i64
  emit (.select .i64 d cond vt vf)
  return d

def load64 (vid : UInt16) (idx : VReg) (disp : UInt32 := 0) : AllocBuildM VReg := do
  let d ← freshReg .i64
  let tok ← peekLiveTok
  emit (.sliceLoad .w64 true d vid idx tok disp)
  return d

def store64 (vid : UInt16) (idx valReg : VReg) (disp : UInt32 := 0) : AllocBuildM Unit := do
  let tokIn ← peekLiveTok
  let tokOut ← freshReg .tok
  emit (.sliceStore .w64 tokOut vid idx valReg tokIn disp)
  setLiveTok tokOut

def obs (obsId : UInt32) : AllocBuildM Unit := do
  let tok ← peekLiveTok
  emit (.observePt obsId tok)

def callI64 (calleeId : UInt16) (actuals : List VReg) : AllocBuildM VReg := do
  let (aOff, aCnt) ← pushArgs actuals
  let dst ← freshReg .i64
  let tokOut ← freshReg .tok
  let tokIn ← peekLiveTok
  emit (.call .i64 dst tokOut calleeId aOff aCnt tokIn)
  setLiveTok tokOut
  return dst

def endBr (tgt : BlkHandle) (actuals : List VReg := []) : AllocBuildM Unit := do
  let (aOff, aCnt) ← pushArgs actuals
  let tok ← peekLiveTok
  sealBlock (.br tgt.id aOff aCnt tok)

def endBrCond (cond : VReg) (tb : BlkHandle) (tArgs : List VReg)
    (fb : BlkHandle) (fArgs : List VReg) : AllocBuildM Unit := do
  let (tOff, tCnt) ← pushArgs tArgs
  let (fOff, fCnt) ← pushArgs fArgs
  let tok ← peekLiveTok
  sealBlock (.brCond cond tb.id tOff tCnt fb.id fOff fCnt tok)

def endTailCall (calleeId : UInt16) (actuals : List VReg) : AllocBuildM Unit := do
  let (aOff, aCnt) ← pushArgs actuals
  let tok ← peekLiveTok
  sealBlock (.tailCall calleeId aOff aCnt tok)

def endRet (valReg : VReg) : AllocBuildM Unit := do
  let tok ← peekLiveTok
  sealBlock (.ret .i64 valReg tok)

def endTrap (trapCode : UInt32) : AllocBuildM Unit :=
  sealBlock (.trap trapCode)

def lookupSealedBlock (idx : Nat) : List (Nat × SinterBlock) → SinterBlock
  | [] => default
  | (k, b) :: rest => if k == idx then b else lookupSealedBlock idx rest

def buildProc (name : String) (arity : UInt8) (act : AllocBuildM Unit) : SinterFunc :=
  match act.run {} with
  | (_, ⟨_, nb, _, _, rr, br, sr, ar, _, _, _, _, _, _⟩) =>
    let blks := (List.range nb).map fun i => lookupSealedBlock i br
    SinterFunc.ofSlots name arity .i64 ⟨rr.reverse⟩ ⟨blks⟩ ⟨sr.reverse⟩ ⟨ar.reverse⟩

end AllocBuildM

/-! ## 3. The 7 Zero-C `SinterSSA` Runtime Procedures (`runtimeFuncs`) -/

open AllocBuildM in
/-- `proc 0` — `mach_alloc_obj(tag, layout) -> ptr`:
    With `layout = scan + 256 * raw` and `nfields = scan + raw`, increments `allocCount` (`Arena0[24]`). If `1 ≤ nfields ≤ 8` and `freeHead[nfields] != 0`,
    pops `ptr` from `freeHead[nfields]` in $O(1)$, writes header `1 ||| (tag <<< 32) ||| (layout <<< 48)`
    at `Arena0[ptr]`, and returns `ptr`. Otherwise bump-allocates `(max 1 nfields + 1) * 8` bytes
    from `bumpPtr` (`Arena0[0]`), writes header, and returns `ptr` (trapping if `layout > 0xFFFF`
    or `bumpPtr + bytes > heapLimit`). -/
def allocObjFunc : SinterFunc :=
  buildProc "mach_alloc_obj" 2 do
    let bEntry   ← reserveBlock [.i64, .i64]
    let bTryFree ← reserveBlock []
    let bPopFree ← reserveBlock [.i64, .i64]
    let bBump    ← reserveBlock []
    let bCommit  ← reserveBlock [.i64, .i64]
    let bWrite   ← reserveBlock [.i64]
    let bOomTrap ← reserveBlock []

    -- Block 0: Entry (`tag`, `layout`)
    enterBlock bEntry
    let tag     := bEntry.params[0]!
    let layout  := bEntry.params[1]!
    let nfields ← totalFields layout
    let cZero   ← constI64 0
    let cOne    ← constI64 1
    let cEight  ← constI64 8
    let ge1     ← cmp .uge nfields cOne
    let le8     ← cmp .ule nfields cEight
    let isSmall ← alu .and64 ge1 le8
    endBrCond isSmall bTryFree [] bBump []

    -- Block 1: Check size-class free list `48 + 8 * (nfields - 1)`
    enterBlock bTryFree
    let nfm1    ← aluI .sub64 nfields 1
    let headOff ← aluI .add64 (← aluI .shl64 nfm1 3) 48
    let freePtr ← load64 heapViewId headOff 0
    let hasFree ← cmp .ne freePtr cZero
    endBrCond hasFree bPopFree [headOff, freePtr] bBump []

    -- Block 2: Pop `freePtr` from `Arena0[headOff]` in O(1)
    enterBlock bPopFree
    let pHeadOff := bPopFree.params[0]!
    let pFreePtr := bPopFree.params[1]!
    let nextFree ← load64 heapViewId pFreePtr 8
    store64 heapViewId pHeadOff nextFree 0
    endBr bWrite [pFreePtr]

    -- Block 3: Bump-allocate `(max 1 nfields + 1) * 8` bytes from `Arena0[0]`
    enterBlock bBump
    let cMaxNf  ← constI64 0xFFFF
    let nfFits  ← cmp .ule layout cMaxNf
    let isZeroN ← cmp .eq nfields cZero
    let cTwo    ← constI64 2
    let nfp1    ← aluI .add64 nfields 1
    let words   ← sel isZeroN cTwo nfp1
    let bytes   ← aluI .shl64 words 3
    let bumpPtr ← load64 heapViewId cZero offBumpPtr
    let heapLim ← load64 heapViewId cZero offHeapLimit
    let newBump ← alu .add64 bumpPtr bytes
    let inLim   ← cmp .ule newBump heapLim
    let noWrap  ← cmp .uge newBump bumpPtr
    let bumpOk  ← alu .and64 nfFits (← alu .and64 inLim noWrap)
    endBrCond bumpOk bCommit [bumpPtr, newBump] bOomTrap []

    -- Block 4: Commit updated `bumpPtr`
    enterBlock bCommit
    let cOldBump := bCommit.params[0]!
    let cNewBump := bCommit.params[1]!
    store64 heapViewId cZero cNewBump offBumpPtr
    endBr bWrite [cOldBump]

    -- Block 5: Increment `allocCount` (`Arena0[24]`) and write live `rc = 1` object header
    enterBlock bWrite
    let outPtr  := bWrite.params[0]!
    let oldCnt  ← load64 heapViewId cZero offAllocCount
    let newCnt  ← aluI .add64 oldCnt 1
    store64 heapViewId cZero newCnt offAllocCount
    let tag16   ← aluI .and64 tag 0xFFFF
    let tagSh   ← aluI .shl64 tag16 32
    let nfSh    ← aluI .shl64 layout 48
    let hdr     ← alu .or64 (← alu .or64 cOne tagSh) nfSh
    store64 heapViewId outPtr hdr 0
    endRet outPtr

    -- Block 6: Out-of-memory / oversized header trap
    enterBlock bOomTrap
    endTrap 10

open AllocBuildM in
/-- `proc 1` — `mach_dup_val(val) -> val`:
    If `(val &&& 1) != 0` or `val < 128`, returns `val` immediately.
    Otherwise increments `rc` in `Arena0[val]` (`hdr + 1`) and returns `val`. -/
def dupValFunc : SinterFunc :=
  buildProc "mach_dup_val" 1 do
    let bEntry  ← reserveBlock [.i64]
    let bFast   ← reserveBlock []
    let bBoxed  ← reserveBlock []

    enterBlock bEntry
    let val    := bEntry.params[0]!
    let cZero  ← constI64 0
    let cStart ← constI64 heapDataStart
    let lowBit ← aluI .and64 val 1
    let isOdd  ← cmp .ne lowBit cZero
    let lt128  ← cmp .ult val cStart
    let skip   ← alu .or64 isOdd lt128
    endBrCond skip bFast [] bBoxed []

    enterBlock bFast
    endRet val

    enterBlock bBoxed
    let hdr  ← load64 heapViewId val 0
    let hdr1 ← aluI .add64 hdr 1
    store64 heapViewId val hdr1 0
    endRet val

open AllocBuildM in
/-- `proc 2` — `mach_drop_lazy(val) -> enqueuedFlag`:
    $O(1)$ non-recursive drop! If `(val &&& 1) != 0` or `val < 128`, returns `0`.
    Reads `hdr := Arena0[val]`, `rc := hdr &&& 0xFFFFFFFF`:
    - If `rc > 1`: writes `hdr - 1` and returns `0`.
    - If `rc == 1`: clears `rc := 0` (`hdr &&& 0xFFFFFFFF00000000`), pushes `val` onto `Arena 1`
      worklist (`Arena1[workHead * 8] := val; Arena0[16] := workHead + 1`), and returns `1`. -/
def dropLazyFunc : SinterFunc :=
  buildProc "mach_drop_lazy" 1 do
    let bEntry   ← reserveBlock [.i64]
    let bInspect ← reserveBlock []
    let bDecRc   ← reserveBlock [.i64]
    let bTestOne ← reserveBlock [.i64, .i64]
    let bEnqueue ← reserveBlock [.i64]
    let bRetZero ← reserveBlock []

    enterBlock bEntry
    let val    := bEntry.params[0]!
    let cZero  ← constI64 0
    let cOne   ← constI64 1
    let cStart ← constI64 heapDataStart
    let lowBit ← aluI .and64 val 1
    let isOdd  ← cmp .ne lowBit cZero
    let lt128  ← cmp .ult val cStart
    let skip   ← alu .or64 isOdd lt128
    endBrCond skip bRetZero [] bInspect []

    enterBlock bInspect
    let hdr      ← load64 heapViewId val 0
    let maskLo32 ← constI64 0xFFFFFFFF
    let rc       ← alu .and64 hdr maskLo32
    let gt1      ← cmp .ugt rc cOne
    endBrCond gt1 bDecRc [hdr] bTestOne [hdr, rc]

    enterBlock bDecRc
    let hdrD   := bDecRc.params[0]!
    let hdrDec ← aluI .sub64 hdrD 1
    store64 heapViewId val hdrDec 0
    endRet cZero

    enterBlock bTestOne
    let hdrT := bTestOne.params[0]!
    let rcT  := bTestOne.params[1]!
    let eq1  ← cmp .eq rcT cOne
    endBrCond eq1 bEnqueue [hdrT] bRetZero []

    enterBlock bEnqueue
    let hdrE     := bEnqueue.params[0]!
    let maskHi32 ← constI64 0xFFFFFFFF00000000
    let hdrClr   ← alu .and64 hdrE maskHi32
    store64 heapViewId val hdrClr 0
    let workHead ← load64 heapViewId cZero offWorkHead
    let wByteOff ← aluI .shl64 workHead 3
    store64 worklistViewId wByteOff val 0
    let nextHead ← aluI .add64 workHead 1
    store64 heapViewId cZero nextHead offWorkHead
    endRet cOne

    enterBlock bRetZero
    endRet cZero

open AllocBuildM in
/-- `proc 3` — `mach_reset_obj(scrut) -> reuseTok`:
    $O(1)$-depth Perceus `reset`! If `(scrut &&& 1) != 0` or `scrut < 128`, returns `0`.
    Reads `hdr := Arena0[scrut]`, `rc := hdr &&& 0xFFFFFFFF`, `scan := (hdr >>> 48) &&& 255`:
    - If `rc > 1`: writes `hdr - 1` to `Arena0[scrut]` and returns `0`.
    - If `rc == 1`: clears `rc := 0` in `Arena0[scrut]`, loops `i = 0 .. scan - 1` (with
      `ObservePt`) calling `mach_drop_lazy` (`proc 2`) on each child `Arena0[scrut + 8*(i+1)]`,
      increments `reuseCount` (`Arena0[32]`), and returns `scrut` as the ready-to-reuse shell! -/
def resetObjFunc : SinterFunc :=
  buildProc "mach_reset_obj" 1 do
    let bEntry   ← reserveBlock [.i64]
    let bInspect ← reserveBlock []
    let bDecRc   ← reserveBlock [.i64]
    let bTestOne ← reserveBlock [.i64, .i64]
    let bDetach  ← reserveBlock [.i64]
    let bLoopHdr ← reserveBlock [.i64, .i64]
    let bLoopBdy ← reserveBlock []
    let bFinish  ← reserveBlock []
    let bRetZero ← reserveBlock []

    enterBlock bEntry
    let scrut  := bEntry.params[0]!
    let cZero  ← constI64 0
    let cOne   ← constI64 1
    let cStart ← constI64 heapDataStart
    let lowBit ← aluI .and64 scrut 1
    let isOdd  ← cmp .ne lowBit cZero
    let lt128  ← cmp .ult scrut cStart
    let skip   ← alu .or64 isOdd lt128
    endBrCond skip bRetZero [] bInspect []

    enterBlock bInspect
    let hdr      ← load64 heapViewId scrut 0
    let maskLo32 ← constI64 0xFFFFFFFF
    let rc       ← alu .and64 hdr maskLo32
    let gt1      ← cmp .ugt rc cOne
    endBrCond gt1 bDecRc [hdr] bTestOne [hdr, rc]

    enterBlock bDecRc
    let hdrD   := bDecRc.params[0]!
    let hdrDec ← aluI .sub64 hdrD 1
    store64 heapViewId scrut hdrDec 0
    endRet cZero

    enterBlock bTestOne
    let hdrT := bTestOne.params[0]!
    let rcT  := bTestOne.params[1]!
    let eq1  ← cmp .eq rcT cOne
    endBrCond eq1 bDetach [hdrT] bRetZero []

    enterBlock bDetach
    let hdrU     := bDetach.params[0]!
    let scan     ← aluI .and64 (← aluI .lshr64 hdrU 48) 255
    let maskHi32 ← constI64 0xFFFFFFFF00000000
    let hdrClr   ← alu .and64 hdrU maskHi32
    store64 heapViewId scrut hdrClr 0
    endBr bLoopHdr [cZero, scan]

    enterBlock bLoopHdr
    let idx := bLoopHdr.params[0]!
    let nf  := bLoopHdr.params[1]!
    obs 30
    let more ← cmp .ult idx nf
    endBrCond more bLoopBdy [] bFinish []

    enterBlock bLoopBdy
    let slotOff  ← alu .add64 scrut (← aluI .shl64 idx 3)
    let childVal ← load64 heapViewId slotOff 8
    let _        ← callI64 procDropLazyIdx [childVal]
    let nextIdx  ← aluI .add64 idx 1
    endBr bLoopHdr [nextIdx, nf]

    enterBlock bFinish
    let oldReuse ← load64 heapViewId cZero offReuseCount
    let newReuse ← aluI .add64 oldReuse 1
    store64 heapViewId cZero newReuse offReuseCount
    endRet scrut

    enterBlock bRetZero
    endRet cZero

open AllocBuildM in
/-- `proc 4` — `mach_reuse_or_alloc(reuseTok, tag, layout) -> ptr`:
    If `reuseTok ≥ 128`, `(reuseTok &&& 1) == 0`, and `totalFields(Arena0[reuseTok] >>> 48) == totalFields(layout)`:
    writes new header `1 ||| (tag <<< 32) ||| (layout <<< 48)` in place at `Arena0[reuseTok]`
    (`0` increment to `allocCount`!) and returns `reuseTok`.
    Otherwise recycles `reuseTok` (if boxed) via `proc 5` (`mach_free_shell`) and tail-calls
    `proc 0` (`mach_alloc_obj(tag, layout)`). -/
def reuseOrAllocFunc : SinterFunc :=
  buildProc "mach_reuse_or_alloc" 3 do
    let bEntry     ← reserveBlock [.i64, .i64, .i64]
    let bCheckSize ← reserveBlock []
    let bReuseHit  ← reserveBlock []
    let bFreeMiss  ← reserveBlock []
    let bFallback  ← reserveBlock []

    enterBlock bEntry
    let reuseTok := bEntry.params[0]!
    let tag      := bEntry.params[1]!
    let layout   := bEntry.params[2]!
    let nfields  ← totalFields layout
    let cZero    ← constI64 0
    let cOne     ← constI64 1
    let cStart   ← constI64 heapDataStart
    let ge128    ← cmp .uge reuseTok cStart
    let lowBit   ← aluI .and64 reuseTok 1
    let isEven   ← cmp .eq lowBit cZero
    let isBox    ← alu .and64 ge128 isEven
    endBrCond isBox bCheckSize [] bFallback []

    enterBlock bCheckSize
    let shellHdr ← load64 heapViewId reuseTok 0
    let shellNf  ← totalFields (← aluI .lshr64 shellHdr 48)
    let matchNf  ← alu .and64 (← cmp .eq shellNf nfields) (← cmp .ule layout (← constI64 0xFFFF))
    endBrCond matchNf bReuseHit [] bFreeMiss []

    enterBlock bReuseHit
    let tag16 ← aluI .and64 tag 0xFFFF
    let tagSh ← aluI .shl64 tag16 32
    let nfSh  ← aluI .shl64 layout 48
    let hdr   ← alu .or64 (← alu .or64 cOne tagSh) nfSh
    store64 heapViewId reuseTok hdr 0
    endRet reuseTok

    enterBlock bFreeMiss
    let _ ← callI64 procFreeShellIdx [reuseTok]
    endBr bFallback []

    enterBlock bFallback
    endTailCall procAllocIdx [tag, layout]

open AllocBuildM in
/-- `proc 5` — `mach_free_shell(ptr) -> 0`:
    If `ptr < 128` or `(ptr &&& 1) != 0`, returns `0`.
    Otherwise reads `layout := Arena0[ptr] >>> 48`, sums both counts for `nfields`, computes size-class free-list
    head offset (`48 + 8*(nfields - 1)` for `1 ≤ nfields ≤ 8`, else `112`), writes
    `Arena0[ptr] := (layout <<< 48)`, `Arena0[ptr + 8] := Arena0[headOff]`,
    `Arena0[headOff] := ptr`, and returns `0`. -/
def freeShellFunc : SinterFunc :=
  buildProc "mach_free_shell" 1 do
    let bEntry ← reserveBlock [.i64]
    let bSkip  ← reserveBlock []
    let bFree  ← reserveBlock []

    enterBlock bEntry
    let ptr    := bEntry.params[0]!
    let cZero  ← constI64 0
    let cStart ← constI64 heapDataStart
    let lt128  ← cmp .ult ptr cStart
    let lowBit ← aluI .and64 ptr 1
    let isOdd  ← cmp .ne lowBit cZero
    let skip   ← alu .or64 lt128 isOdd
    endBrCond skip bSkip [] bFree []

    enterBlock bSkip
    endRet cZero

    enterBlock bFree
    let hdr      ← load64 heapViewId ptr 0
    let layout   ← aluI .lshr64 hdr 48
    let nfields  ← totalFields layout
    let cOne     ← constI64 1
    let cEight   ← constI64 8
    let cVarOff  ← constI64 112
    let ge1      ← cmp .uge nfields cOne
    let le8      ← cmp .ule nfields cEight
    let isSmall  ← alu .and64 ge1 le8
    let nfm1     ← aluI .sub64 nfields 1
    let smallOff ← aluI .add64 (← aluI .shl64 nfm1 3) 48
    let tag ← aluI .and64 (← aluI .lshr64 hdr 32) 65535
    let arr ← cmp .eq tag (← constI64 Perceus.arrayObjTag.toUInt64)
    let headOff ← sel arr (← constI64 Perceus.ArrayLayout.freeHead.toUInt64) (← sel isSmall smallOff cVarOff)
    let oldHead  ← load64 heapViewId headOff 0
    let freeHdr  ← aluI .shl64 layout 48
    store64 heapViewId ptr freeHdr 0
    store64 heapViewId ptr oldHead 8
    store64 heapViewId headOff ptr 0
    endRet cZero

open AllocBuildM in
/-- `proc 6` — `mach_drain_drops(maxSteps) -> stepsDone`:
    Bounded-budget worklist drain loop! While `steps < maxSteps` and `workHead > 0`:
    pops `ptr := Arena1[(workHead - 1) * 8]` (`workHead := workHead - 1`), reads
    `scan := (Arena0[ptr] >>> 48) &&& 255`, loops `i = 0 .. scan - 1` (with `ObservePt`)
    calling `proc 2` (`mach_drop_lazy`) on each child `Arena0[ptr + 8*(i+1)]`, calls `proc 5`
    (`mach_free_shell(ptr)`) to push `ptr` onto its size-class free list, increments `dropSteps`
    (`Arena0[40]`) and `steps`, and returns `steps` (`steps ≤ maxSteps`). -/
def drainDropsFunc : SinterFunc :=
  buildProc "mach_drain_drops" 1 do
    let bEntry    ← reserveBlock [.i64]
    let bOuterHdr ← reserveBlock [.i64]
    let bPopNode  ← reserveBlock []
    let bInnerHdr ← reserveBlock [.i64]
    let bInnerBdy ← reserveBlock []
    let bRecycle  ← reserveBlock []
    let bDone     ← reserveBlock []

    enterBlock bEntry
    let maxSteps := bEntry.params[0]!
    let cZero    ← constI64 0
    endBr bOuterHdr [cZero]

    enterBlock bOuterHdr
    let steps := bOuterHdr.params[0]!
    obs 60
    let underCap ← cmp .ult steps maxSteps
    let workHead ← load64 heapViewId cZero offWorkHead
    let hasWork  ← cmp .ugt workHead cZero
    let cont     ← alu .and64 underCap hasWork
    endBrCond cont bPopNode [] bDone []

    enterBlock bPopNode
    let newHead ← aluI .sub64 workHead 1
    store64 heapViewId cZero newHead offWorkHead
    let wOff    ← aluI .shl64 newHead 3
    let ptr     ← load64 worklistViewId wOff 0
    let hdr     ← load64 heapViewId ptr 0
    let fixed ← aluI .and64 (← aluI .lshr64 hdr 48) 255
    let tag ← aluI .and64 (← aluI .lshr64 hdr 32) 65535
    let arr ← cmp .eq tag (← constI64 Perceus.arrayObjTag.toUInt64)
    -- The smallest slab has one word after the header.
    let scan ← sel arr (← load64 0 ptr Perceus.ArrayLayout.sizeOff) fixed
    let payloadBase ← sel arr (← aluI .add64 ptr (Perceus.ArrayLayout.dataOff - 8)) ptr
    endBr bInnerHdr [cZero]

    enterBlock bInnerHdr
    let childIdx := bInnerHdr.params[0]!
    obs 61
    let moreChild ← cmp .ult childIdx scan
    endBrCond moreChild bInnerBdy [] bRecycle []

    enterBlock bInnerBdy
    let slotOff  ← alu .add64 payloadBase (← aluI .shl64 childIdx 3)
    let childVal ← load64 heapViewId slotOff 8
    let _        ← callI64 procDropLazyIdx [childVal]
    let nextIdx  ← aluI .add64 childIdx 1
    endBr bInnerHdr [nextIdx]

    enterBlock bRecycle
    let _       ← callI64 procFreeShellIdx [ptr]
    let oldDrp  ← load64 heapViewId cZero offDropSteps
    let newDrp  ← aluI .add64 oldDrp 1
    store64 heapViewId cZero newDrp offDropSteps
    let steps1  ← aluI .add64 steps 1
    endBr bOuterHdr [steps1]

    enterBlock bDone
    endRet steps

open AllocBuildM Perceus in
/-- Allocate an empty buffer. The free chain links through the former size
    slot, preserving capacity. Unlink only exact matches. -/
def arrayAllocFunc : SinterFunc :=
  buildProc "mach_array_alloc" 1 do
    let entry ← reserveBlock [.i64]
    let search ← reserveBlock [.i64]
    let inspect ← reserveBlock []
    let pop ← reserveBlock []
    let bump ← reserveBlock []
    let commit ← reserveBlock []
    let init ← reserveBlock [.i64]
    let oom ← reserveBlock []
    enterBlock entry
    let cap := entry.params[0]!
    let z ← constI64 0
    let head ← constI64 ArrayLayout.freeHead.toUInt64
    endBrCond (← cmp .ule cap (← constI64 (2^61 - 4))) search [head] oom []
    enterBlock search
    obs 70
    let link := search.params[0]!
    let p ← load64 0 link
    endBrCond (← cmp .eq p z) bump [] inspect []
    enterBlock inspect
    let next ← aluI .add64 p ArrayLayout.sizeOff
    endBrCond (← cmp .eq (← load64 0 p ArrayLayout.capOff) cap) pop [] search [next]
    enterBlock pop
    store64 0 link (← load64 0 next)
    endBr init [p]
    enterBlock bump
    let base ← load64 0 z offBumpPtr
    let bytes ← aluI .add64 (← aluI .shl64 cap 3) ArrayLayout.dataOff
    let stop ← alu .add64 base bytes
    let fits ← cmp .ule stop (← load64 0 z offHeapLimit)
    endBrCond (← alu .and64 fits (← cmp .uge stop base)) commit [] oom []
    enterBlock commit
    store64 0 z stop offBumpPtr
    endBr init [base]
    enterBlock init
    let out := init.params[0]!
    store64 0 out (← constI64 (packObjHdr 1 arrayObjTag 0))
    store64 0 out z ArrayLayout.sizeOff
    store64 0 out cap ArrayLayout.capOff
    store64 0 z (← aluI .add64 (← load64 0 z offAllocCount) 1) offAllocCount
    endRet out
    enterBlock oom
    endTrap 10

open AllocBuildM Perceus in
/-- Consume one reference, yielding a unique buffer. A growing unique
    buffer transfers its references. Shared copies acquire each slot. -/
def arrayPrepareFunc : SinterFunc :=
  buildProc "mach_array_prepare" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let reuse ← reserveBlock []
    let clone ← reserveBlock []
    let loop ← reserveBlock [.i64]
    let copy ← reserveBlock []
    let retain ← reserveBlock []
    let write ← reserveBlock []
    let finish ← reserveBlock []
    let free ← reserveBlock []
    let dec ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let push := entry.params[1]!
    let z ← constI64 0
    let one ← constI64 1
    let hdr ← load64 0 a
    let unique ← cmp .eq hdr one true
    let n ← load64 0 a ArrayLayout.sizeOff
    let cap ← load64 0 a ArrayLayout.capOff
    let grow ← alu .and64 push (← cmp .eq n cap)
    endBrCond (← alu .and64 unique (← cmp .eq grow z)) reuse [] clone []
    enterBlock reuse
    endRet a
    enterBlock clone
    let twice ← aluI .shl64 cap 1
    let four ← constI64 4
    let bigger ← sel (← cmp .ult twice four) four twice
    let dst ← callI64 ArrayLayout.alloc [← sel grow bigger cap]
    store64 0 dst n ArrayLayout.sizeOff
    endBr loop [z]
    enterBlock loop
    obs 80
    let i := loop.params[0]!
    endBrCond (← cmp .ult i n) copy [] finish []
    enterBlock copy
    let off ← aluI .shl64 i 3
    let v ← load64 0 (← alu .add64 a off) ArrayLayout.dataOff
    endBrCond unique write [] retain []
    enterBlock retain
    let _ ← callI64 procDupIdx [v]
    endBr write []
    enterBlock write
    store64 0 (← alu .add64 dst off) v ArrayLayout.dataOff
    endBr loop [← aluI .add64 i 1]
    enterBlock finish
    endBrCond unique free [] dec []
    enterBlock free
    let _ ← callI64 procFreeShellIdx [a]
    endRet dst
    enterBlock dec
    store64 0 a (← aluI .sub64 hdr 1)
    endRet dst

open AllocBuildM Perceus in
def arrayPushFunc : SinterFunc :=
  buildProc "mach_array_push" 2 do
    let entry ← reserveBlock [.i64,.i64]
    enterBlock entry
    let dst ← callI64 ArrayLayout.prepare [entry.params[0]!, ← constI64 1]
    let n ← load64 0 dst ArrayLayout.sizeOff
    store64 0 (← alu .add64 dst (← aluI .shl64 n 3)) entry.params[1]! ArrayLayout.dataOff
    store64 0 dst (← aluI .add64 n 1) ArrayLayout.sizeOff
    endRet dst

open AllocBuildM Perceus in
/-- Check indices before making a copy. An out-of-range set still consumes
    the supplied value. A swap transfers slots without changing their RCs. -/
def arrayUpdateFunc (swap : Bool) : SinterFunc :=
  buildProc (if swap then "mach_array_swap" else "mach_array_set") 3 do
    let entry ← reserveBlock [.i64,.i64,.i64]
    let update ← reserveBlock []
    let skip ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let i := entry.params[1]!
    let x := entry.params[2]!
    let n ← load64 0 a ArrayLayout.sizeOff
    let valid ← cmp .ult i n
    let ok ← if swap then do alu .and64 valid (← cmp .ult x n) else pure valid
    endBrCond ok update [] skip []
    enterBlock update
    let dst ← callI64 ArrayLayout.prepare [a, ← constI64 0]
    let pi ← alu .add64 dst (← aluI .shl64 i 3)
    let old ← load64 0 pi ArrayLayout.dataOff
    if swap then
      let pj ← alu .add64 dst (← aluI .shl64 x 3)
      let other ← load64 0 pj ArrayLayout.dataOff
      store64 0 pj old ArrayLayout.dataOff
      store64 0 pi other ArrayLayout.dataOff
    else
      let _ ← callI64 procDropLazyIdx [old]
      store64 0 pi x ArrayLayout.dataOff
    endRet dst
    enterBlock skip
    if !swap then
      let _ ← callI64 procDropLazyIdx [x]
      pure ()
    endRet a

open AllocBuildM Perceus in
def arrayReplicateFunc : SinterFunc :=
  buildProc "mach_array_replicate" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let loop ← reserveBlock [.i64]
    let fill ← reserveBlock []
    let done ← reserveBlock []
    enterBlock entry
    let n := entry.params[0]!
    let v := entry.params[1]!
    let a ← callI64 ArrayLayout.alloc [n]
    endBr loop [← constI64 0]
    enterBlock loop
    obs 120
    let i := loop.params[0]!
    endBrCond (← cmp .ult i n) fill [] done []
    enterBlock fill
    let _ ← callI64 procDupIdx [v]
    store64 0 (← alu .add64 a (← aluI .shl64 i 3)) v ArrayLayout.dataOff
    endBr loop [← aluI .add64 i 1]
    enterBlock done
    let _ ← callI64 procDropLazyIdx [v]
    store64 0 a n ArrayLayout.sizeOff
    endRet a

open AllocBuildM Perceus in
def arrayGetFunc : SinterFunc :=
  buildProc "mach_array_get" 2 do
    let entry ← reserveBlock [.i64,.i64]
    let read ← reserveBlock []
    let invalid ← reserveBlock []
    enterBlock entry
    let a := entry.params[0]!
    let i := entry.params[1]!
    endBrCond (← cmp .ult i (← load64 0 a ArrayLayout.sizeOff)) read [] invalid []
    enterBlock read
    endRet (← load64 0 (← alu .add64 a (← aluI .shl64 i 3)) ArrayLayout.dataOff)
    enterBlock invalid
    endTrap 11

/-- All 7 Zero-C `SinterSSA` runtime allocator & Perceus RC procedures (`proc 0 .. proc 6`). -/
def coreRuntimeFuncs : Array SinterFunc :=
  #[allocObjFunc, dupValFunc, dropLazyFunc, resetObjFunc,
    reuseOrAllocFunc, freeShellFunc, drainDropsFunc]

/-- Keep the original seven entry indices stable. -/
def runtimeFuncs := coreRuntimeFuncs ++
  #[arrayAllocFunc, arrayPrepareFunc, arrayPushFunc, arrayUpdateFunc false,
    arrayUpdateFunc true, arrayReplicateFunc, arrayGetFunc]

/-- Standalone `SinterModule` for the Zero-C allocator runtime (`entryFunc = 6`: `mach_drain_drops`). -/
def allocatorModule : SinterModule :=
  { funcs := runtimeFuncs, entryFunc := procDrainDropsIdx }

/-- Construct fresh power-of-two `Arena 0` (heap + control block) and `Arena 1` (lazy drop worklist)
    with `Arena0[0] = 128` (`bumpPtr`), `Arena0[8] = heapBytesPow2` (`heapLimit`), and 16-byte SFI
    guard tails so `ArenaView.wf = true` holds on both arenas. -/
def mkFreshHeapArenas (heapBytesPow2 : Nat := 4096) (workBytesPow2 : Nat := 1024) : Array ArenaView :=
  let b0 := ByteArray.mk { toList := List.replicate (heapBytesPow2 + 16) 0 }
  let b0 := baWriteU64LE b0 offBumpPtr.toNat heapDataStart
  let b0 := baWriteU64LE b0 offHeapLimit.toNat heapBytesPow2.toUInt64
  let b1 := ByteArray.mk { toList := List.replicate (workBytesPow2 + 16) 0 }
  #[{ basePtr        := 0x100000
      maskPow2Minus1 := (heapBytesPow2 - 1).toUInt64
      byteLen        := heapBytesPow2.toUInt64
      bytes          := b0 },
    { basePtr        := 0x200000
      maskPow2Minus1 := (workBytesPow2 - 1).toUInt64
      byteLen        := workBytesPow2.toUInt64
      bytes          := b1 }]

set_option maxRecDepth 65536 in
/-- Both default allocator arenas (`4096 B` heap + `1024 B` worklist) satisfy `ArenaView.wf = true`. -/
theorem mkFreshHeapArenas_wf :
    (mkFreshHeapArenas)[0]!.wf = true ∧ (mkFreshHeapArenas)[1]!.wf = true :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms mkFreshHeapArenas_wf

set_option maxRecDepth 65536 in
/-- Full SSA dominance, `WireQty.one` linear arena-token discipline, and coarse `ObservePt`
    loop-back-edge slack verification for all runtime procedures in `allocatorModule`. -/
theorem allocatorModule_wf :
    checkModuleWf allocatorModule = true := rfl

#trjitt_verify_axioms allocatorModule_wf

/-! ## 4. Pure Specification Model (`SlabBlock`, `SlabModel`, `checkSlabDisjoint`, `drainDropsSpec`) -/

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

/-- Size-class bucket `0..8`: `0..7` for uniform `1..8`-field blocks (`offFreeList 1..8`),
    `8` for variable/`0`-field blocks (`offFreeList = 112`). -/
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

/-- Per-size-class LIFO free list view matching `Arena0[offFreeList nfields]`. -/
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

/-- Pure specification of `proc 5` (`mach_free_shell`): transitions an active non-free block at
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

/-- Pure specification of `proc 2` (`mach_drop_lazy`):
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

/-- Pure specification of `proc 3` (`mach_reset_obj`):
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

/-- Pure specification of `proc 0` (`mach_alloc_obj`):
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

/-- Pure specification of `proc 4` (`mach_reuse_or_alloc`):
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

#trjitt_verify_axioms sampleChainSlab_drain_witness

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

#trjitt_verify_axioms drainDropsSpec_steps_le_maxSteps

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

#trjitt_verify_axioms drainDropsSpec_measure_decreases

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

#trjitt_verify_axioms drainDropsSpec_complete_of_measure_le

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

#trjitt_verify_axioms sampleSlabConservation_witness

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

#trjitt_verify_axioms slab_conservation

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

#trjitt_verify_axioms slab_alloc_free_non_overlap

/-! ## 7. Inhabited 7-Node Binary Tree Lifecycle Witness in `Sinter.Ir.evalModule` -/

open AllocBuildM in
/-- `proc 7` — End-to-end 7-node binary tree lifecycle driver exercising all 7 `SinterSSA` runtime
    procedures inside `Sinter.Ir.evalModule` over `mkFreshHeapArenas`:
    1. Allocates a 7-node binary tree (`N1..N7`, `nfields = 2`, `bumpPtr`: `128 → 296`, `allocCount = 7`):
       `6` unique `rc = 1` nodes (`N2..N7`) + `1` shared `rc = 2` leaf (`N1` at `128`, via `mach_dup_val`).
    2. Executes $O(1)$ `mach_reset_obj(N7)` + `mach_reuse_or_alloc(reuseTok, 77, 2)` on root `N7 (272)`:
       `allocCount` stays `7` (`+0`!), `reuseCount` becomes `1`, and children `N4 (200)`, `N6 (248)`
       are queued onto `Arena 1` (`workHead == 2`) without recursing!
    3. Calls `mach_drain_drops(maxSteps := 2)` → returns `stepsDone == 2` with `workHead == 1`
       (`N4` still queued on `Arena 1` — strict frame-budget enforcement!).
    4. Calls `mach_drain_drops(maxSteps := 16)` → finishes draining in `3` steps (`workHead == 0`),
       decrements shared leaf `N1` (`Arena0[128]`) from `rc = 2` to `rc = 1` (NOT freed!), and
       subsequently calls `mach_alloc_obj(88, 2)` which pops recycled 2-field node `152` from
       `freeHead[2]` (`Arena0[56]`) without advancing `bumpPtr` (`296`)! -/
def treeLifecycleDriver : SinterFunc :=
  buildProc "mach_tree_lifecycle_driver" 0 do
    let b0 ← reserveBlock []
    enterBlock b0
    let cZero ← constI64 0
    let cNil  ← constI64 1 -- tagged scalar `(0 <<< 1) ||| 1`
    let cTwo  ← constI64 2

    -- 1. Allocate 7-node binary tree (`N1` shared `rc = 2`, `N2..N7` unique `rc = 1`;
    --    freshly bumped payload words start at null sentinel `0 < 128`, plus explicit tagged `cNil = 1`)
    let n1     ← callI64 procAllocIdx [← constI64 10, cTwo] -- 128 (shared leaf)
    let n1Keep ← callI64 procDupIdx [n1]                    -- N1.rc := 2

    let n2 ← callI64 procAllocIdx [← constI64 20, cTwo]     -- 152 (left = N1, right = tagged 1)
    store64 heapViewId n2 n1 8
    store64 heapViewId n2 cNil 16

    let n3 ← callI64 procAllocIdx [← constI64 30, cTwo]     -- 176 (leaf: null 0, 0)

    let n4 ← callI64 procAllocIdx [← constI64 40, cTwo]     -- 200 (left = N2, right = N3)
    store64 heapViewId n4 n2 8
    store64 heapViewId n4 n3 16

    let n5 ← callI64 procAllocIdx [← constI64 50, cTwo]     -- 224 (leaf: null 0, 0)

    let n6 ← callI64 procAllocIdx [← constI64 60, cTwo]     -- 248 (left = N5, right = null 0)
    store64 heapViewId n6 n5 8

    let n7 ← callI64 procAllocIdx [← constI64 70, cTwo]     -- 272 (root: left = N4, right = N6)
    store64 heapViewId n7 n4 8
    store64 heapViewId n7 n6 16

    -- 2. O(1) Perceus `mach_reset_obj` + `mach_reuse_or_alloc` on unique root `N7 (272)`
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
    let recycledNode ← callI64 procAllocIdx [← constI64 88, cTwo] -- must pop `152` from `freeHead[2]`!

    -- Pack all 6 mid-flight observations into 64-bit return word:
    -- `[recycledNode:24 | steps2:8 | whAfterDrain1:8 | steps1:8 | whAfterReuse:8 | acAfterReuse:8]`
    let w1 ← alu .or64 acAfterReuse (← aluI .shl64 whAfterReuse 8)
    let w2 ← alu .or64 w1 (← aluI .shl64 steps1 16)
    let w3 ← alu .or64 w2 (← aluI .shl64 whAfterDrain1 24)
    let w4 ← alu .or64 w3 (← aluI .shl64 steps2 32)
    let rv ← alu .or64 w4 (← aluI .shl64 recycledNode 40)
    endRet rv

/-- 8-procedure test `SinterModule` (`coreRuntimeFuncs.push treeLifecycleDriver`, `entryFunc = 7`). -/
def treeLifecycleModule : SinterModule :=
  { funcs := coreRuntimeFuncs.push treeLifecycleDriver, entryFunc := 7 }

set_option maxRecDepth 65536 in
theorem treeLifecycleModule_wf :
    checkModuleWf treeLifecycleModule = true := rfl

#trjitt_verify_axioms treeLifecycleModule_wf

/-! ### Pure-`List` Pre-Decoded `SinterModule` Kernel Evaluator (Tomar `2611.00373` WHNF Clean)
    Pre-decodes `opsSlab` and `argsSlab` once via `SinterFunc.decodeAllSlots` into `List SinterSlot`
    and maintains register & arena state as structural `List`s (`List.set`, `(xs.drop i).head?`)
    with zero `Array.set!`, zero `USize`, and zero per-step `baReadU64LE`! -/

private structure FastAllocFunc where
  numRegs   : Nat
  blocks    : List SinterBlock
  slots     : List SinterSlot
  argsWords : List VReg

private structure FastAllocFrame where
  callerFunc : Nat
  callerBlk  : Nat
  resumePc   : Nat
  retDst     : Nat
  callerRegs : List UInt64

private structure FastAllocArena where
  mask    : UInt64
  byteLen : UInt64
  bytes   : List UInt8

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

private def decodeArgsStreamFast : List UInt8 → List VReg
  | b0 :: b1 :: rest => (b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: decodeArgsStreamFast rest
  | _ => []

private def prepFastAllocFunc (fn : SinterFunc) : Option FastAllocFunc :=
  fn.decodeAllSlots.map fun sls =>
    { numRegs   := fn.numRegs.toNat
      blocks    := fn.blocks.toList
      slots     := sls
      argsWords := decodeArgsStreamFast fn.argsSlab.data.toList }

private def fastBindRegs (regs : List UInt64) (formals : List VReg) (vals : List UInt64) : List UInt64 :=
  (formals.zip vals).foldl (fun acc (f, v) => acc.set f.toNat v) regs

private def fastEvalSteps (fns : List FastAllocFunc) :
    Nat → Nat → Nat → Nat → List UInt64 → List FastAllocFrame → List FastAllocArena →
    Option (UInt64 × List FastAllocArena)
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, fid, bid, pc, regs, frames, arenas =>
    match listGetAt? fns fid with
    | none => none
    | some fn =>
      match listGetAt? fn.slots pc with
      | none => none
      | some slot =>
        let rd (r : VReg) : UInt64 := (listGetAt? regs r.toNat).getD 0
        let getA (off : UInt16) (cnt : UInt8) : List VReg := (fn.argsWords.drop off.toNat).take cnt.toNat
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
        | .cmp cc is32 dst s1 s2 =>
          let v := evalCmp cc is32 (rd s1) (rd s2)
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .select _ dst cond vt vf =>
          let v := if rd cond != 0 then rd vt else rd vf
          fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .sliceLoad .w64 _ dst vid idx _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let v := fastReadU64List ar.bytes off
            fastEvalSteps fns fuel fid bid (pc + 1) (regs.set dst.toNat v) frames arenas
        | .sliceStore .w64 _ vid idx valR _ disp =>
          match listGetAt? arenas vid.toNat with
          | none => none
          | some ar =>
            let off := (((rd idx) + disp.toUInt64) &&& ar.mask).toNat
            let ar' := { ar with bytes := fastWriteU64List ar.bytes off (rd valR) }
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
        | .brCond cond tb tOff tCnt fb fOff fCnt _ =>
          let (tgt, aOff, aCnt) := if rd cond != 0 then (tb, tOff, tCnt) else (fb, fOff, fCnt)
          match listGetAt? fn.blocks tgt.toNat with
          | none => none
          | some tbBlk =>
            let vals := (getA aOff aCnt).map rd
            let formals := getA tbBlk.paramsOff tbBlk.paramsCnt
            fastEvalSteps fns fuel fid tgt.toNat tbBlk.startOp.toNat (fastBindRegs regs formals vals) frames arenas
        | .call _ dst _ cid aOff aCnt _ =>
          match listGetAt? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs (List.replicate callee.numRegs 0) formals vals
              let fr : FastAllocFrame := {
                callerFunc := fid, callerBlk := bid, resumePc := pc + 1,
                retDst := dst.toNat, callerRegs := regs }
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs (fr :: frames) arenas
        | .tailCall cid aOff aCnt _ =>
          match listGetAt? fns cid.toNat with
          | none => none
          | some callee =>
            match callee.blocks.head? with
            | none => none
            | some entry =>
              let vals := (getA aOff aCnt).map rd
              let formals := (callee.argsWords.drop entry.paramsOff.toNat).take entry.paramsCnt.toNat
              let cRegs := fastBindRegs (List.replicate callee.numRegs 0) formals vals
              fastEvalSteps fns fuel cid.toNat 0 entry.startOp.toNat cRegs frames arenas
        | .ret _ valR _ =>
          let rv := rd valR
          match frames with
          | [] => some (rv, arenas)
          | fr :: rest =>
            fastEvalSteps fns fuel fr.callerFunc fr.callerBlk fr.resumePc
              (fr.callerRegs.set fr.retDst rv) rest arenas
        | _ => none

/-- Pre-decoded pure-`List` `SinterModule` evaluator matching `evalModule` step-for-step with $O(N)$
    kernel WHNF reduction (zero `ByteArray.get!`/`Array.set!` duplication). -/
def evalModulePredecoded (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option (UInt64 × List (List UInt8)) :=
  match m.funcs.toList.mapM prepFastAllocFunc with
  | none => none
  | some fns =>
    match listGetAt? fns m.entryFunc.toNat with
    | none => none
    | some fn =>
      match fn.blocks.head? with
      | none => none
      | some b0 =>
        let formals := (fn.argsWords.drop b0.paramsOff.toNat).take b0.paramsCnt.toNat
        if formals.length != args.length then none else
        let regs0 := fastBindRegs (List.replicate fn.numRegs 0) formals args
        let fArenas := arenas.toList.map fun a =>
          { mask := a.maskPow2Minus1, byteLen := a.byteLen, bytes := a.bytes.data.toList }
        (fastEvalSteps fns fuel m.entryFunc.toNat 0 b0.startOp.toNat regs0 [] fArenas).map fun (rv, ars) =>
          (rv, ars.map FastAllocArena.bytes)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- Inhabited concrete equivalence witness confirming `evalModulePredecoded` and `Sinter.Ir.evalModule`
    agree identically on `mach_alloc_obj` + `mach_drain_drops` over `mkFreshHeapArenas`! -/
theorem evalModulePredecoded_agrees_with_evalModule_on_alloc :
    (let m : SinterModule := { funcs := runtimeFuncs, entryFunc := procAllocIdx }
     let ars := mkFreshHeapArenas 256 64
     match evalModule 64 m [10, 2] ars, evalModulePredecoded 64 m [10, 2] ars with
     | some (.returned rv1 ars1 _), some (rv2, bs2 :: _) =>
       rv1 == 128 && rv1 == rv2 && ars1[0]!.bytes.data.toList == bs2
     | _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms evalModulePredecoded_agrees_with_evalModule_on_alloc

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
/-- **Inhabited Multi-Node Tree Drop & Reuse Execution Theorem:**
    Verified by pure kernel `decide +kernel` over `mkFreshHeapArenas`:
    1. 7-node binary tree allocated (`bumpPtr = 296`),
    2. `mach_reset_obj` + `mach_reuse_or_alloc` recycles `272` in place (`acAfterReuse == 7`,
       `reuseCount == 1`, `whAfterReuse == 2` children queued on `Arena 1`),
    3. `mach_drain_drops(2)` stops at exact budget `steps1 == 2` with `whAfterDrain1 == 1`
       remaining on `Arena 1`,
    4. `mach_drain_drops(16)` finishes in `steps2 == 3` (`workHead == 0`, total `dropSteps == 5`),
       shared leaf `N1` (`Arena0[128]`) has `rc == 1` and `tag == 10` (NOT freed!), and subsequent
       `mach_alloc_obj(88, 2)` pops recycled 2-field node `152` from `freeHead[2]` (`freeHead[2] == 176`)
       while `bumpPtr` stays `296`! -/
theorem treeLifecycle_eval_witness :
    (match evalModulePredecoded 2000 treeLifecycleModule [] (mkFreshHeapArenas 512 64) with
     | some (rv, b0 :: _) =>
       let acAfterReuse  := rv &&& 0xFF
       let whAfterReuse  := (rv >>> 8) &&& 0xFF
       let steps1        := (rv >>> 16) &&& 0xFF
       let whAfterDrain1 := (rv >>> 24) &&& 0xFF
       let steps2        := (rv >>> 32) &&& 0xFF
       let recycledNode  := rv >>> 40
       let sharedLeafHdr := fastReadU64List b0 128
       let reusedRootHdr := fastReadU64List b0 272
       let recycledHdr   := fastReadU64List b0 152
       acAfterReuse == 7 &&
       whAfterReuse == 2 &&
       steps1 == 2 &&
       whAfterDrain1 == 1 &&
       steps2 == 3 &&
       recycledNode == 152 &&
       fastReadU64List b0 offBumpPtr.toNat == 296 &&
       fastReadU64List b0 offWorkHead.toNat == 0 &&
       fastReadU64List b0 offAllocCount.toNat == 8 &&
       fastReadU64List b0 offReuseCount.toNat == 1 &&
       fastReadU64List b0 offDropSteps.toNat == 5 &&
       fastReadU64List b0 (offFreeList 2).toNat == 176 &&
       unpackHdrRc sharedLeafHdr == 1 &&
       unpackHdrTag sharedLeafHdr == 10 &&
       unpackHdrRc reusedRootHdr == 1 &&
       unpackHdrTag reusedRootHdr == 77 &&
       unpackHdrRc recycledHdr == 1 &&
       unpackHdrTag recycledHdr == 88
     | _ => false) = true := by decide +kernel

#trjitt_verify_axioms treeLifecycle_eval_witness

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

#trjitt_verify_axioms tooth_overlapping_slab_refused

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

#trjitt_verify_axioms tooth_live_on_freelist_refused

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

set_option maxRecDepth 65536 in
/-- `#tooth` refusal witness #3: reusing a stale `WireQty.one` arena token inside `allocatorModule`
    is statically rejected by `checkModuleWf`. -/
theorem tooth_stale_tok_allocator_refused :
    checkModuleWf mutatedAllocatorModule = false := rfl

#trjitt_verify_axioms tooth_stale_tok_allocator_refused

end Sinter.Runtime
