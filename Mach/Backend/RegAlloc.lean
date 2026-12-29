/- SPDX-License-Identifier: Apache-2.0 -/
import Mach.Ir.Sem

/-!
# 2-Pass Backward Liveness & Linear-Scan Register Allocator (`Mach.Backend.RegAlloc`)

Target-parameterized 2-pass linear-scan register allocator + `ObservePt` side-table recovery:
1. **Pass 1 (Backward Liveness)**: Computes live intervals `(defPos, lastUsePos)` across CFG
   blocks and loop back-edges so loop-carried dominating SSA values remain live throughout
   the loop body.
2. **Pass 2 (Linear-Scan Allocation)**: Assigns each non-token `VReg` either a physical GPR
   index `0 .. numPhysGprs - 1` or a 64-bit stack spill slot `0 .. numSpills - 1`, while
   linear `WireQty.one` tokens (`ValTy.tok`) and ghost `ValTy.shapeGuard` proofs erase to zero
   runtime registers (`0` physical register pressure!).
3. **`ObservePt` Side-Table**: Builds `ObserveEntry` descriptors at every `MachSlot.observePt`
   with a proved state-recovery theorem `recoverObserveRegs_sound`.
-/

set_option autoImplicit false

namespace Mach.Backend

open Mach.Ir

/-- Physical storage assigned to a virtual SSA register (`erased` for `ValTy.tok` & `ValTy.shapeGuard`). -/
inductive RegLoc where
  | physGpr  (idx : UInt8)
  | physSimd (idx : UInt8)
  | spill    (slot : UInt16)
  | spill128 (slot : UInt16)
  | erased
  deriving DecidableEq, Repr, Inhabited

namespace RegLoc

@[inline] def isSimd : RegLoc → Bool
  | .physSimd _ | .spill128 _ => true
  | _                         => false

end RegLoc

/-- Complete register-allocation plan for one `MachFunc`. -/
structure AllocPlan where
  numPhysUsed : UInt8
  numSimdUsed : UInt8 := 0
  numSpills   : UInt16
  numSpill128 : UInt16 := 0
  locs        : Array RegLoc
  liveAtObs   : List (UInt32 × UInt16 × UInt32 × List (VReg × RegLoc))
  deriving Repr, Inhabited

namespace AllocPlan

@[inline] def locOf (plan : AllocPlan) (r : VReg) : RegLoc :=
  if h : r.toNat < plan.locs.size then plan.locs[r.toNat] else .erased

end AllocPlan

/-- A parallel copy uses one reserved temporary per register bank. Spill-to-spill
    copies must use a different temporary while a cycle is being rotated. -/
inductive ParallelMove where
  | copy (src dst : VReg)
  | save (src : VReg)
  | restore (dst : VReg)
  deriving Repr, DecidableEq

/-- Schedule one bank of block arguments by physical location, including spills.
    Emit a copy only when its destination has no pending readers. If none is ready,
    distinct destinations imply that the remaining graph consists of cycles. Save
    one source, redirect its readers to the temporary, then drain that cycle before
    breaking another. Each copy needs at most one additional save. -/
def scheduleParallelMoves (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg)
    (simd : Bool) : List ParallelMove :=
  let pairs := (actuals.zip formals).filterMap fun (a, f) =>
    let dst := dstPlan.locOf f
    if dst.isSimd == simd && dst != .erased && srcPlan.locOf a != dst then
      some (some a, f)
    else none
  let rec loop : Nat → List (Option VReg × VReg) → List ParallelMove
    | 0, _ | _, [] => []
    | fuel + 1, pending@((first, _) :: _) =>
      let ready := pending.find? fun (_, f) =>
        !pending.any fun (src, _) => src.any fun a => srcPlan.locOf a == dstPlan.locOf f
      match ready with
      | some (src, f) =>
        let move := match src with
          | some a => ParallelMove.copy a f
          | none => ParallelMove.restore f
        move :: loop fuel (pending.erase (src, f))
      | none =>
        let saved := first.getD noReg
        let rest := pending.map fun (src, f) =>
          if src.any (fun a => srcPlan.locOf a == srcPlan.locOf saved) then (none, f)
          else (src, f)
        .save saved :: loop fuel rest
  loop (2 * pairs.length) pairs

/-- Extract value registers *used* (read) by a `MachSlot` (excluding erased linear tokens/guards). -/
def slotUses (fn : MachFunc) (s : MachSlot) : List VReg :=
  match s with
  | .const64 .. | .viewLen .. | .observePt .. | .trap .. => []
  | .mov _ _ src => [src]
  | .alu _ _ s1 s2 => [s1, s2]
  | .aluImm _ _ s1 _ => [s1]
  | .wide _ _ _ s1 s2 s3 => if s3 == noReg then [s1, s2] else [s1, s2, s3]
  | .cmp _ _ _ s1 s2 => [s1, s2]
  | .select _ _ c vt vf => [c, vt, vf]
  | .sliceLoad _ _ _ _ idx _ _ => [idx]
  | .sliceStore _ _ _ idx valReg _ _ => [idx, valReg]
  | .call _ _ _ _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .fpSimd _ _ s1 s2 s3 _ =>
    [s1] ++ (if s2 == noReg then [] else [s2]) ++ (if s3 == noReg then [] else [s3])
  | .shapeGuard _ obj _ _ => [obj]
  | .shapeLoad _ obj _ _ _ => [obj]
  | .shapeStore _ obj valReg _ _ _ => [obj, valReg]
  | .br _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .brCond cond _ tOff tCnt _ fOff fCnt _ =>
    [cond] ++ (fn.getArgs tOff tCnt).getD [] ++ (fn.getArgs fOff fCnt).getD []
  | .tailCall _ aOff aCnt _ => (fn.getArgs aOff aCnt).getD []
  | .ret _ valReg _ => [valReg]

/-- Extract non-erased value registers *defined* by a `MachSlot`. -/
def slotDefs (s : MachSlot) : List VReg :=
  match s with
  | .const64 _ d _ | .mov _ d _ | .alu _ d _ _ | .aluImm _ d _ _
  | .cmp _ _ d _ _ | .select _ d _ _ _ | .sliceLoad _ _ d _ _ _ _
  | .viewLen d _ _ | .call _ d _ _ _ _ _ | .fpSimd _ d _ _ _ _
  | .shapeLoad d _ _ _ _ => [d]
  | .wide _ dLo dHi _ _ _ => [dLo, dHi]
  | .sliceStore .. | .observePt .. | .shapeGuard .. | .shapeStore ..
  | .br .. | .brCond .. | .tailCall .. | .ret .. | .trap .. => []

private def unionRegs (a b : List VReg) : List VReg :=
  b.foldl (fun acc r => if acc.contains r then acc else r :: acc) a

private def diffRegs (a rem : List VReg) : List VReg :=
  a.filter fun r => !rem.contains r

private def listNthD {α : Type} (xs : List α) (i : Nat) (d : α) : α :=
  ((xs.drop i).head?).getD d

private def liveFixLoop (nb : Nat) (blkInfo : List (List VReg × List VReg × List Nat)) :
    Nat → List (List VReg) → List (List VReg) → List (List VReg) × List (List VReg)
  | 0, curIn, curOut => (curIn, curOut)
  | fuel + 1, curIn, _ =>
    let (nextIn, nextOut) := (List.range nb).reverse.foldl
      (init := (curIn, List.replicate nb ([] : List VReg)))
      fun (lIn, lOut) bi =>
        let (uses, defs, succs) := listNthD blkInfo bi ([], [], [])
        let outB := succs.foldl (fun acc s => unionRegs acc (listNthD lIn s [])) []
        let inB  := unionRegs uses (diffRegs outB defs)
        (lIn.set bi inB, lOut.set bi outB)
    if nextIn == curIn then (nextIn, nextOut)
    else liveFixLoop nb blkInfo fuel nextIn nextOut

/-- Fast backward liveness returning only the per-`ObservePt` live register sets (without allocating
    a per-register interval `Array` — used by `checkAllocNonAliasing` in kernel WHNF!). -/
def computeObserveLiveSets (fn : MachFunc) : List (UInt32 × UInt16 × UInt32 × List VReg) :=
  let blksList := fn.blocks.toList
  let nb := blksList.length
  let bSlicesList := ((fn.blockSlices).map Array.toList).getD (List.replicate nb [])
  let blkInfo : List (List VReg × List VReg × List Nat) :=
    (List.range nb).map fun bi =>
      let blk := listNthD blksList bi default
      let bSlots := listNthD bSlicesList bi []
      let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
      let (uses, defs) := bSlots.foldl
        (init := (([] : List VReg), params))
        fun (uAcc, dAcc) sl =>
          let newUses := (slotUses fn sl).filter fun r => !dAcc.contains r
          (unionRegs uAcc newUses, unionRegs dAcc (slotDefs sl))
      let succs : List Nat :=
        match bSlots.getLast? with
        | some (.br tgt ..) => if tgt.toNat < nb then [tgt.toNat] else []
        | some (.brCond _ tb _ _ fb _ _ _) =>
          (if tb.toNat < nb then [tb.toNat] else []) ++
          (if fb.toNat < nb && fb != tb then [fb.toNat] else [])
        | _ => []
      (uses, defs, succs)
  let initLive : List (List VReg) := List.replicate nb []
  let (_, liveOut) := liveFixLoop nb blkInfo (nb + 1) initLive initLive
  (List.range nb).foldl
    (init := ([] : List (UInt32 × UInt16 × UInt32 × List VReg)))
    fun obsAcc0 bi =>
      let blk := listNthD blksList bi default
      let bSlots := listNthD bSlicesList bi []
      let stop := blk.endOp.toNat
      let (_, _, blkObs) := bSlots.reverse.foldl
        (init := (stop, listNthD liveOut bi [], ([] : List (UInt32 × UInt16 × UInt32 × List VReg))))
        fun (nextPc, liveHere, oAcc) sl =>
          let pc := nextPc - 1
          let defs := slotDefs sl
          let uses := slotUses fn sl
          let liveBefore := unionRegs uses (diffRegs liveHere defs)
          let oAcc' :=
            match sl with
            | .observePt obsId _ => (obsId, bi.toUInt16, pc.toUInt32, liveBefore) :: oAcc
            | _ => oAcc
          (pc, liveBefore, oAcc')
      obsAcc0 ++ blkObs

/-- Allocation distinguishes reads at 2*pc from writes at 2*pc+1. A last-use
    operand can then supply the result register, including in the first slot of
    a block. Block parameters arrive together before the first read. -/
private def computeIntervals (fn : MachFunc) (split : Bool) :
    Array (Option (Nat × Nat)) × List (UInt32 × UInt16 × UInt32 × List VReg) :=
  let blksList := fn.blocks.toList
  let nb := blksList.length
  let nr := fn.numRegs.toNat
  let bSlicesList := ((fn.blockSlices).map Array.toList).getD (List.replicate nb [])
  let blkInfo : List (List VReg × List VReg × List Nat) :=
    (List.range nb).map fun bi =>
      let blk := listNthD blksList bi default
      let bSlots := listNthD bSlicesList bi []
      let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
      let (uses, defs) := bSlots.foldl
        (init := (([] : List VReg), params))
        fun (uAcc, dAcc) sl =>
          let newUses := (slotUses fn sl).filter fun r => !dAcc.contains r
          (unionRegs uAcc newUses, unionRegs dAcc (slotDefs sl))
      let succs : List Nat :=
        match bSlots.getLast? with
        | some (.br tgt ..) => if tgt.toNat < nb then [tgt.toNat] else []
        | some (.brCond _ tb _ _ fb _ _ _) =>
          (if tb.toNat < nb then [tb.toNat] else []) ++
          (if fb.toNat < nb && fb != tb then [fb.toNat] else [])
        | _ => []
      (uses, defs, succs)
  let initLive : List (List VReg) := List.replicate nb []
  let (liveIn, liveOut) := liveFixLoop nb blkInfo (nb + 1) initLive initLive
  let readPos (pc : Nat) := if split then 2 * pc else pc
  let writePos (pc : Nat) := if split then 2 * pc + 1 else pc
  let initIvals : List (Option (Nat × Nat)) := List.replicate nr none
  let extendIval (iv : List (Option (Nat × Nat))) (r : VReg) (pos : Nat) : List (Option (Nat × Nat)) :=
    if r.toNat < nr then
      match listNthD iv r.toNat none with
      | none => iv.set r.toNat (some (pos, pos))
      | some (lo, hi) => iv.set r.toNat (some (min lo pos, max hi pos))
    else iv
  let (ivalsList, obsOut) := (List.range nb).foldl
    (init := (initIvals, ([] : List (UInt32 × UInt16 × UInt32 × List VReg))))
    fun (ivals0, obsAcc0) bi =>
      let blk := listNthD blksList bi default
      let bSlots := listNthD bSlicesList bi []
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
      let ivals1 := params.foldl (fun iv r => extendIval iv r (readPos start)) ivals0
      let ivals2 := (listNthD liveIn bi []).foldl (fun iv r => extendIval iv r (readPos start)) ivals1
      let ivals3 := (listNthD blkInfo bi ([], [], [])).2.2.foldl (init := ivals2) fun iv succ =>
        if (listNthD blksList succ default).startOp.toNat < stop then
          (listNthD liveIn succ []).foldl (fun a r => extendIval a r (readPos (stop - 1))) iv
        else iv
      let (_, _, ivals4, blkObs) := bSlots.reverse.foldl
        (init := (stop, listNthD liveOut bi [], ivals3, ([] : List (UInt32 × UInt16 × UInt32 × List VReg))))
        fun (nextPc, liveHere, iv, oAcc) sl =>
          let pc := nextPc - 1
          let defs := slotDefs sl
          let uses := slotUses fn sl
          let iv := defs.foldl (fun a r =>
            if liveHere.contains r then extendIval a r (writePos pc) else a) iv
          let iv := uses.foldl (fun a r => extendIval a r (readPos pc)) iv
          let liveBefore := unionRegs uses (diffRegs liveHere defs)
          let oAcc' :=
            match sl with
            | .observePt obsId _ => (obsId, bi.toUInt16, pc.toUInt32, liveBefore) :: oAcc
            | _ => oAcc
          (pc, liveBefore, iv, oAcc')
      (ivals4, obsAcc0 ++ blkObs)
  (ivalsList.toArray, obsOut)

/-- Inclusive slot intervals. Dead definitions occupy just their defining slot.
    Observation and interval positions in this public view are always op indices. -/
def computeLiveIntervals (fn : MachFunc) :
    Array (Option (Nat × Nat)) × List (UInt32 × UInt16 × UInt32 × List VReg) :=
  computeIntervals fn false

/-- Pass 2: Linear-scan physical GPR, 128-bit FP/SIMD, & stack-spill allocator over `[defPos, lastUsePos]`. -/
def linearScanAlloc (fn : MachFunc) (numPhysGprs : Nat) (numPhysSimds : Nat := 12) : AllocPlan :=
  let (ivals, obsLive) := computeIntervals fn true
  let nr := fn.numRegs.toNat
  let isSimdTy (ty : ValTy) : Bool := ty == .f32 || ty == .f64 || ty == .v128
  -- Collect non-erased integer vs FP/SIMD registers sorted by ascending `defPos`
  let gprRegs : List (VReg × Nat × Nat) :=
    (List.range nr).filterMap fun ri =>
      let ty := if h : ri < fn.regTypes.size then fn.regTypes[ri] else .tok
      if ty == .tok || ty == .shapeGuard || isSimdTy ty then none else
      match ivals[ri]! with
      | some (lo, hi) => some (ri.toUInt16, lo, hi)
      | none          => none
  let simdRegs : List (VReg × Nat × Nat) :=
    (List.range nr).filterMap fun ri =>
      let ty := if h : ri < fn.regTypes.size then fn.regTypes[ri] else .tok
      if !isSimdTy ty then none else
      match ivals[ri]! with
      | some (lo, hi) => some (ri.toUInt16, lo, hi)
      | none          => none
  let rec insertByLo (item : VReg × Nat × Nat) : List (VReg × Nat × Nat) → List (VReg × Nat × Nat)
    | [] => [item]
    | x :: xs => if item.2.1 < x.2.1 then item :: x :: xs else x :: insertByLo item xs
  let sortedGpr  := gprRegs.foldr insertByLo []
  let sortedSimd := simdRegs.foldr insertByLo []
  let freeGprInit : List UInt8 := (List.range numPhysGprs).map Nat.toUInt8
  let (locs1, _, maxPhys, numSpills) := sortedGpr.foldl
    (init := (Array.replicate nr RegLoc.erased,
              ([] : List (VReg × UInt8 × Nat)),
              (0 : Nat), (0 : UInt16)))
    fun (locsAcc, livePhys, maxP, spills) (r, lo, hi) =>
      let stillLive := livePhys.filter fun (_, _, endPos) => lo ≤ endPos
      let freed : List UInt8 := (livePhys.filter fun (_, _, endPos) => endPos < lo).map (·.2.1)
      let usedSet := stillLive.map (·.2.1)
      let avail := (freed ++ freeGprInit).filter fun p => !usedSet.contains p
      match avail with
      | p :: _ =>
        let maxP' := max maxP (p.toNat + 1)
        (locsAcc.set! r.toNat (.physGpr p), (r, p, hi) :: stillLive, maxP', spills)
      | [] =>
        -- Poletto-Sarkar longest-future-end eviction: keep short-lived inner temporaries in GPRs!
        let maxActive := stillLive.foldl (fun best cur =>
          match best with
          | none => some cur
          | some b => if cur.2.2 > b.2.2 then some cur else some b) none
        match maxActive with
        | some (evR, evP, evEnd) =>
          if evEnd > hi then
            let still' := (r, evP, hi) :: (stillLive.filter fun (vr, _, _) => vr != evR)
            ((locsAcc.set! evR.toNat (.spill spills)).set! r.toNat (.physGpr evP), still', maxP, spills + 1)
          else
            (locsAcc.set! r.toNat (.spill spills), stillLive, maxP, spills + 1)
        | none =>
          (locsAcc.set! r.toNat (.spill spills), stillLive, maxP, spills + 1)
  let freeSimdInit : List UInt8 := (List.range numPhysSimds).map Nat.toUInt8
  let (locs, _, maxSimd, numSpill128) := sortedSimd.foldl
    (init := (locs1,
              ([] : List (VReg × UInt8 × Nat)),
              (0 : Nat), (0 : UInt16)))
    fun (locsAcc, livePhys, maxS, spills) (r, lo, hi) =>
      let stillLive := livePhys.filter fun (_, _, endPos) => lo ≤ endPos
      let freed : List UInt8 := (livePhys.filter fun (_, _, endPos) => endPos < lo).map (·.2.1)
      let usedSet := stillLive.map (·.2.1)
      let avail := (freed ++ freeSimdInit).filter fun p => !usedSet.contains p
      match avail with
      | p :: _ =>
        let maxS' := max maxS (p.toNat + 1)
        (locsAcc.set! r.toNat (.physSimd p), (r, p, hi) :: stillLive, maxS', spills)
      | [] =>
        let maxActive := stillLive.foldl (fun best cur =>
          match best with
          | none => some cur
          | some b => if cur.2.2 > b.2.2 then some cur else some b) none
        match maxActive with
        | some (evR, evP, evEnd) =>
          if evEnd > hi then
            let still' := (r, evP, hi) :: (stillLive.filter fun (vr, _, _) => vr != evR)
            ((locsAcc.set! evR.toNat (.spill128 spills)).set! r.toNat (.physSimd evP), still', maxS, spills + 1)
          else
            (locsAcc.set! r.toNat (.spill128 spills), stillLive, maxS, spills + 1)
        | none =>
          (locsAcc.set! r.toNat (.spill128 spills), stillLive, maxS, spills + 1)
  let liveAtObs := obsLive.map fun (obsId, blkId, pc, regs) =>
    (obsId, blkId, pc, regs.map fun r => (r, if h : r.toNat < locs.size then locs[r.toNat] else .erased))
  { numPhysUsed := maxPhys.toUInt8
    numSimdUsed := maxSimd.toUInt8
    numSpills
    numSpill128
    locs
    liveAtObs }

/-! ## Canonical State Recovery from Physical Registers & Stack Spills at `ObservePt` -/

/-- Read a `RegLoc` from a physical host state `(readPhysGpr, readSpillSlot)`. -/
def readRegLoc (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : RegLoc → UInt64
  | .physGpr p  => readGpr p
  | .physSimd p => readGpr (128 + p)
  | .spill s    => readSpill s
  | .spill128 s => readSpill (32768 + s)
  | .erased     => 0

/-- Reconstruct canonical `MachSSA` live register valuation at an `ObservePt` from its side-table
    (both as a direct lookup `recoverObserveReg?` and a dense `Array UInt64` `recoverObserveState`). -/
def recoverObserveReg? (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) (r : VReg) : Option UInt64 :=
  match liveMap.find? (fun p => p.1 == r) with
  | some (_, loc) => some (readRegLoc readGpr readSpill loc)
  | none          => none

def recoverObserveState (numRegs : Nat) (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64) : Array UInt64 :=
  (List.range numRegs).foldl (init := Array.empty) fun acc ri =>
    acc.push ((recoverObserveReg? liveMap readGpr readSpill ri.toUInt16).getD 0)

/-- **Observation Side-Table Recovery Theorem (`#trjitt_verify_axioms`)**:
    Whenever `(r, loc) ∈ liveMap` (with distinct register keys in `liveMap`) and the physical host
    state `(readGpr, readSpill)` holds `canonVal r` at `loc`, `recoverObserveReg?` recovers the
    exact canonical value `some (canonVal r)` for every live SSA variable `r`! -/
theorem recoverObserveReg?_eq (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64) (readSpill : UInt16 → UInt64)
    (canonVal : VReg → UInt64)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGpr readSpill loc = canonVal r) :
    ∀ r loc, (r, loc) ∈ liveMap →
      recoverObserveReg? liveMap readGpr readSpill r = some (canonVal r) := by
  induction liveMap with
  | nil =>
    intro _ _ hmem
    nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨rk, lk⟩
    rcases List.nodup_cons.mp hnodup with ⟨hnotIn, hndTl⟩
    intro r loc hmem
    unfold recoverObserveReg?
    simp only [List.find?_cons]
    by_cases heq : rk == r
    · simp only [heq]
      have hr : rk = r := beq_iff_eq.mp heq
      subst hr
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd
        exact congrArg some (hmatch rk lk (.head _))
      · exfalso
        have hmemFst : rk ∈ tl.map Prod.fst := by
          simpa using List.mem_map_of_mem (f := Prod.fst) htl
        exact hnotIn hmemFst
    · simp only [heq]
      rcases List.mem_cons.mp hmem with hhd | htl
      · injection hhd with hr _
        subst hr
        simp at heq
      · exact ih hndTl (fun r' l' hm' => hmatch r' l' (.tail _ hm')) r loc htl

#trjitt_verify_axioms recoverObserveReg?_eq

end Mach.Backend
