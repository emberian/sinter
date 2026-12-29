/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

/-!
# 2-Pass Backward Liveness & Linear-Scan Register Allocator (`Sinter.Backend.RegAlloc`)

Target-parameterized 2-pass linear-scan register allocator + `ObservePt` side-table recovery:
1. **Pass 1 (Backward Liveness)**: Computes live intervals `(defPos, lastUsePos)` across CFG
   blocks and loop back-edges so loop-carried dominating SSA values remain live throughout
   the loop body.
2. **Pass 2 (Linear-Scan Allocation)**: Assigns each non-token `VReg` either a physical GPR
   index `0 .. numPhysGprs - 1` or a 64-bit stack spill slot `0 .. numSpills - 1`, while
   linear `WireQty.one` tokens (`ValTy.tok`) and ghost `ValTy.shapeGuard` proofs erase to zero
   runtime registers (`0` physical register pressure!).
3. **`ObservePt` Side-Table**: Builds `ObserveEntry` descriptors at every `SinterSlot.observePt`
   with a proved state-recovery theorem `recoverObserveRegs_sound`.
-/

set_option autoImplicit false

namespace Sinter.Backend

open Sinter.Ir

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

/-- Complete register-allocation plan for one `SinterFunc`. -/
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

/-- Decidable predicate: `AluOp`s lowered by native `aluImm` emitters (zero wildcards). -/
def aluOpSupportsImm : AluOp → Bool
  | .add64 | .sub64 | .and64 | .or64 | .xor64 | .mul64 | .shl64 | .lshr64 | .ashr64
  | .add32 | .sub32 | .and32 | .or32 | .xor32 | .mul32 | .shl32 | .lshr32 | .ashr32 => true
  | .udiv64 | .urem64 | .sdiv64 | .srem64
  | .udiv32 | .urem32 | .sdiv32 | .srem32
  | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
  | .bswap64 | .bswap32 | .bswap16
  | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => false

/-- Decidable predicate: `SinterSlot`s that have total native machine-code lowering
    (rejecting unsupported `aluImm` opcodes, unknown `fpSimd` opcodes, and unlowered
    abstract-heap `shape*` ops so zero silent miscompilations can ever pass emission
    or native certificate checking). -/
def slotSupportedNative : SinterSlot → Bool
  | .const64 .. | .mov .. | .alu .. | .wide .. | .cmp .. | .select ..
  | .sliceLoad .. | .sliceStore .. | .viewLen .. | .observePt .. | .call ..
  | .br .. | .brCond .. | .tailCall .. | .ret .. | .trap .. => true
  | .atomicOr64 _ vid .. => vid < 1024  -- A64 scaled LDR of the view base
  | .aluImm op .. => aluOpSupportsImm op
  | .fpSimd opCode .. => (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isSome
  | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => false

/-- Extract value registers *used* (read) by a `SinterSlot` (excluding erased linear tokens/guards). -/
def slotUses (fn : SinterFunc) (s : SinterSlot) : List VReg :=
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
  | .atomicOr64 _ _ val _ => [val]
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

/-- Extract non-erased value registers *defined* by a `SinterSlot`. -/
def slotDefs (s : SinterSlot) : List VReg :=
  match s with
  | .const64 _ d _ | .mov _ d _ | .alu _ d _ _ | .aluImm _ d _ _
  | .cmp _ _ d _ _ | .select _ d _ _ _ | .sliceLoad _ _ d _ _ _ _
  | .viewLen d _ _ | .call _ d _ _ _ _ _ | .fpSimd _ d _ _ _ _
  | .shapeLoad d _ _ _ _ => [d]
  | .wide _ dLo dHi _ _ _ => [dLo, dHi]
  | .sliceStore .. | .atomicOr64 .. | .observePt .. | .shapeGuard .. | .shapeStore ..
  | .br .. | .brCond .. | .tailCall .. | .ret .. | .trap .. => []

/-- How the emitter represents a definition near a conditional branch. -/
inductive BranchValue where
  | ordinary
  | flags (cc : CmpCond) (imm : Option UInt64)
  | omit
  | result
  deriving Inhabited, DecidableEq

structure BranchInfo where
  values : Array BranchValue := #[]
  delayed : Option VReg := none
  deriving Inhabited

def BranchInfo.atReg (b : BranchInfo) (r : VReg) :=
  b.values[r.toNat]?.getD .ordinary

def entryFormals (fn : SinterFunc) : List VReg :=
  if fn.blocks.size > 0 then
    (fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []
  else []

def usesTable (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any fun
    | .sliceLoad .. | .sliceStore .. | .viewLen .. | .atomicOr64 .. | .call .. | .tailCall .. => true
    | _ => false

def hasCalls (fn : SinterFunc) : Bool :=
  (fn.decodeAllSlots.getD []).any fun | .call .. => true | _ => false

def savedGprs (plan : AllocPlan) (bank : List UInt8) : List UInt8 :=
  bank.filter fun i => i < plan.numPhysUsed && plan.locs.contains (.physGpr i)

/-- A guard on the incoming word followed by an immediate return. No
    alternate edges may enter the unframed blocks or repeat the frame setup.
    The slow successor must start with a value definition, before any
    observation or use of a spill. -/
private def earlyReturn? (fn : SinterFunc) (blocks : Array (List SinterSlot))
    (vs : BranchInfo) : Option (VReg × VReg) := do
  let [p] := entryFormals fn | none
  let entry ← blocks[0]?
  let [.aluImm .and64 d a 1, .brCond c 1 _ 0 2 _ 0 _] :=
    entry.dropWhile (fun | .observePt .. => true | _ => false) | none
  guard (p == a && d == c && vs.atReg c == .flags .ne none)
  let [.const64 .i64 v _, .ret .i64 r _] ← blocks[1]? | none
  guard (v == r)
  let some first := (← blocks[2]?).head? | none
  let [start] := slotDefs first | none
  guard ((blocks.toList.drop 1).all fun b =>
    match b.getLast? with
    | some (.br t ..) => t > 2
    | some (.brCond _ t _ _ f ..) => t > 2 && f > 2
    | _ => true)
  return (v, start)

/-- A fused definition must immediately precede its sole consumer in the
    same block. Count *all* uses, including edge arguments and dominated
    blocks. An adjacent one-use constant can become a compare immediate. -/
def branchInfo (fn : SinterFunc) (canDelay : Bool) : BranchInfo := Id.run do
  if fn.blocks.size == 1 then return {}
  let some blocks := fn.blockSlices | return {}
  let mut uses := Array.replicate fn.numRegs.toNat (0 : Nat)
  for block in blocks do
    for sl in block do
      for r in slotUses fn sl do
        uses := uses.modify r.toNat (· + 1)
  let once := fun (r : VReg) => uses[r.toNat]? == some 1
  let mut vs := Array.replicate fn.numRegs.toNat BranchValue.ordinary
  for block in blocks do
    let .brCond c .. :: sl :: rest := block.reverse | continue
    if !once c then continue
    match sl with
    | .cmp cc _ d _ b =>
      if d == c then
        let mut imm := none
        if let .const64 _ r n :: _ := rest then
          if b == r && once r && n < 4096 then
            imm := some n
            vs := vs.set! r.toNat .omit
        vs := vs.set! c.toNat (.flags cc imm)
    | .aluImm .and64 d _ 1 =>
      if d == c then vs := vs.set! c.toNat (.flags .ne none)
    | .aluImm .lshr64 d word 1 =>
      -- A scalar comparison can cross a lowering region as a tagged Bool.
      -- Only elide a complete, contiguous, single-use encode/decode pair.
      let .aluImm .or64 w sh 1 :: .aluImm .shl64 u raw 1 :: .cmp cc _ v _ _ :: _ := rest
        | continue
      if c == d && word == w && sh == u && raw == v && once w && once u && once v then
        vs := vs.set! v.toNat (.flags cc none)
        vs := vs.set! u.toNat .omit
        vs := vs.set! w.toNat .omit
        vs := vs.set! c.toNat (.flags cc none)
    | _ => pure ()
  let info : BranchInfo := { values := vs }
  if canDelay then
    if let some (r, start) := earlyReturn? fn blocks info then
      return { values := vs.set! r.toNat .result, delayed := some start }
  return info

private def unionRegs (a b : List VReg) : List VReg :=
  b.foldl (fun acc r => if acc.contains r then acc else r :: acc) a

private def diffRegs (a rem : List VReg) : List VReg :=
  a.filter fun r => !rem.contains r

private def nthD {α : Type} (xs : Array α) (i : Nat) (d : α) : α :=
  xs[i]?.getD d

private abbrev LiveSets := Array (List VReg)

private def liveFixLoop (nb : Nat) (blkInfo : Array (List VReg × List VReg × List Nat)) :
    Nat → LiveSets → LiveSets → LiveSets × LiveSets
  | 0, curIn, curOut => (curIn, curOut)
  | fuel + 1, curIn, _ =>
    let (nextIn, nextOut) := (List.range nb).reverse.foldl
      (init := (curIn, Array.replicate nb ([] : List VReg)))
      fun (lIn, lOut) bi =>
        let (uses, defs, succs) := nthD blkInfo bi ([], [], [])
        let outB := succs.foldl (fun acc s => unionRegs acc (nthD lIn s [])) []
        let inB  := unionRegs uses (diffRegs outB defs)
        (lIn.set! bi inB, lOut.set! bi outB)
    if nextIn == curIn then (nextIn, nextOut)
    else liveFixLoop nb blkInfo fuel nextIn nextOut

/-- Fast backward liveness returning only the per-`ObservePt` live register sets (without allocating
    a per-register interval `Array` — used by `checkAllocNonAliasing` in kernel WHNF!). -/
def computeObserveLiveSets (fn : SinterFunc) : List (UInt32 × UInt16 × UInt32 × List VReg) :=
  let blks := fn.blocks
  let nb := blks.size
  let slices := fn.blockSlices.getD #[]
  let blkInfo : List (List VReg × List VReg × List Nat) :=
    (List.range nb).map fun bi =>
      let blk := nthD blks bi default
      let bSlots := nthD slices bi []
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
  let initLive : LiveSets := Array.replicate nb []
  let (_, liveOut) := liveFixLoop nb blkInfo.toArray (nb + 1) initLive initLive
  (List.range nb).foldl
    (init := ([] : List (UInt32 × UInt16 × UInt32 × List VReg)))
    fun obsAcc0 bi =>
      let blk := nthD blks bi default
      let bSlots := nthD slices bi []
      let stop := blk.endOp.toNat
      let (_, _, blkObs) := bSlots.reverse.foldl
        (init := (stop, nthD liveOut bi [], ([] : List (UInt32 × UInt16 × UInt32 × List VReg))))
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

/-- Fast backward liveness returning the exact set of value registers live across each
    `.call` slot (indexed by the call's unique `tokOut` token). -/
def computeCallLiveSets (fn : SinterFunc) : List (VReg × List VReg) :=
  let blks := fn.blocks
  let nb := blks.size
  let slices := fn.blockSlices.getD #[]
  let blkInfo : List (List VReg × List VReg × List Nat) :=
    (List.range nb).map fun bi =>
      let blk := nthD blks bi default
      let bSlots := nthD slices bi []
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
  let initLive : LiveSets := Array.replicate nb []
  let (_, liveOut) := liveFixLoop nb blkInfo.toArray (nb + 1) initLive initLive
  (List.range nb).foldl
    (init := ([] : List (VReg × List VReg)))
    fun callAcc0 bi =>
      let bSlots := nthD slices bi []
      let (_, blkCalls) := bSlots.reverse.foldl
        (init := (nthD liveOut bi [], ([] : List (VReg × List VReg))))
        fun (liveHere, cAcc) sl =>
          let defs := slotDefs sl
          let uses := slotUses fn sl
          let liveBefore := unionRegs uses (diffRegs liveHere defs)
          let cAcc' :=
            match sl with
            | .call _ dst tokOut _ _ _ _ => (tokOut, diffRegs liveHere [dst]) :: cAcc
            | _ => cAcc
          (liveBefore, cAcc')
      callAcc0 ++ blkCalls

/-- Allocation metadata: live intervals, `ObservePt` live sets, call-crossing registers,
    whether `fn` contains any `.call`, and copy-affinity edges from `.mov`/`.br`/`.brCond`. -/
private structure AllocMeta where
  ivals        : Array (Option (Nat × Nat))
  obsLive      : List (UInt32 × UInt16 × UInt32 × List VReg)
  hasCall      : Bool
  callCrossing : List VReg
  affinities   : List (VReg × VReg)

/-- Allocation distinguishes reads at 2*pc from writes at 2*pc+1. A last-use
    operand can then supply the result register, including in the first slot of
    a block. Block parameters arrive together before the first read. -/
private def computeAllocMeta (fn : SinterFunc) (split : Bool) : AllocMeta :=
  let blks := fn.blocks
  let nb := blks.size
  let nr := fn.numRegs.toNat
  let slices := fn.blockSlices.getD #[]
  let blkParamsList : List (List VReg) :=
    (List.range nb).map fun bi =>
      let blk := nthD blks bi default
      (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
  let blkParams := blkParamsList.toArray
  let blkInfo : List (List VReg × List VReg × List Nat) :=
    (List.range nb).map fun bi =>
      let bSlots := nthD slices bi []
      let params := nthD blkParams bi []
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
  let initLive : LiveSets := Array.replicate nb []
  let (liveIn, liveOut) := liveFixLoop nb blkInfo.toArray (nb + 1) initLive initLive
  let readPos (pc : Nat) := if split then 2 * pc else pc
  let writePos (pc : Nat) := if split then 2 * pc + 1 else pc
  let initIvals : Array (Option (Nat × Nat)) := Array.replicate nr none
  let extendIval (iv : Array (Option (Nat × Nat))) (r : VReg) (pos : Nat) : Array (Option (Nat × Nat)) :=
    if h : r.toNat < iv.size then
      match iv[r.toNat] with
      | none => iv.set r.toNat (some (pos, pos))
      | some (lo, hi) => iv.set r.toNat (some (min lo pos, max hi pos))
    else iv
  let edgeAff (tgt : UInt16) (aOff : UInt16) (aCnt : UInt8) : List (VReg × VReg) :=
    if tgt.toNat < nb then
      let actuals := (fn.getArgs aOff aCnt).getD []
      let formals := nthD blkParams tgt.toNat []
      actuals.zip formals
    else []
  let (ivalsList, obsOut, hasCall, callCrossing, affinities) := (List.range nb).foldl
    (init := (initIvals, ([] : List (UInt32 × UInt16 × UInt32 × List VReg)),
              false, ([] : List VReg), ([] : List (VReg × VReg))))
    fun (ivals0, obsAcc0, hasC0, cross0, aff0) bi =>
      let blk := nthD blks bi default
      let bSlots := nthD slices bi []
      let start := blk.startOp.toNat
      let stop  := blk.endOp.toNat
      let params := nthD blkParams bi []
      let ivals1 := params.foldl (fun iv r => extendIval iv r (readPos start)) ivals0
      let ivals2 := (nthD liveIn bi []).foldl (fun iv r => extendIval iv r (readPos start)) ivals1
      let ivals3 := (nthD liveOut bi []).foldl (fun iv r => extendIval iv r (writePos (stop - 1))) ivals2
      let (_, _, ivals4, blkObs, hasC1, cross1, aff1) := bSlots.reverse.foldl
        (init := (stop, nthD liveOut bi [], ivals3,
                  ([] : List (UInt32 × UInt16 × UInt32 × List VReg)),
                  hasC0, cross0, aff0))
        fun (nextPc, liveHere, iv, oAcc, hasC, cross, aff) sl =>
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
          let (hasC', cross') :=
            match sl with
            | .call _ dst _ _ _ _ _ => (true, unionRegs cross (diffRegs liveHere [dst]))
            | _ => (hasC, cross)
          let aff' :=
            match sl with
            | .mov _ dst src => (src, dst) :: aff
            | .br tgt aOff aCnt _ => edgeAff tgt aOff aCnt ++ aff
            | .brCond _ tb tOff tCnt fb fOff fCnt _ =>
              edgeAff tb tOff tCnt ++ edgeAff fb fOff fCnt ++ aff
            | _ => aff
          (pc, liveBefore, iv, oAcc', hasC', cross', aff')
      (ivals4, obsAcc0 ++ blkObs, hasC1, cross1, aff1)
  { ivals := ivalsList, obsLive := obsOut, hasCall, callCrossing, affinities }

/-- Inclusive slot intervals. Dead definitions occupy just their defining slot.
    Observation and interval positions in this public view are always op indices. -/
def computeLiveIntervals (fn : SinterFunc) :
    Array (Option (Nat × Nat)) × List (UInt32 × UInt16 × UInt32 × List VReg) :=
  let am := computeAllocMeta fn false
  (am.ivals, am.obsLive)

/-- Default callee-saved physical GPR indices for standard targets
    (`0..3` = `rbx, r12..r14` on x86-64 `10`-GPR pool; `12..15` = `x20..x23` on ARM64 `16`-GPR pool). -/
def defaultCalleeSavedGprs (numPhysGprs : Nat) : List UInt8 :=
  if numPhysGprs == 16 then [12, 13, 14, 15]
  else if numPhysGprs == 10 then [0, 1, 2, 3]
  else []

/-- Pass 2: Coalescing & call-aware linear-scan physical GPR, 128-bit FP/SIMD, & stack-spill
    allocator over `[defPos, lastUsePos]`:
    - Prefers callee-saved GPRs for intervals live across any `.call`, and caller-saved GPRs
      for leaf/short intervals that do not cross a `.call`.
    - Coalesces `.mov` and `.br`/`.brCond` block-argument pairs into the same physical register
      whenever an affine partner's register is free, eliminating redundant `MOV` instructions. -/
def linearScanAlloc (fn : SinterFunc) (numPhysGprs : Nat) (numPhysSimds : Nat := 12)
    (calleeSavedGprs : List UInt8 := defaultCalleeSavedGprs numPhysGprs) : AllocPlan :=
  let am := computeAllocMeta fn true
  let ivals := am.ivals
  let obsLive := am.obsLive
  let hasCall := am.hasCall
  let callCrossing := am.callCrossing
  let affinities := am.affinities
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
  let calleeSaved := calleeSavedGprs.filter fun p => p.toNat < numPhysGprs
  let (locs1, _, maxPhys, numSpills) := sortedGpr.foldl
    (init := (Array.replicate nr RegLoc.erased,
              ([] : List (VReg × UInt8 × Nat)),
              (0 : Nat), (0 : UInt16)))
    fun (locsAcc, livePhys, maxP, spills) (r, lo, hi) =>
      let stillLive := livePhys.filter fun (_, _, endPos) => lo ≤ endPos
      let freed : List UInt8 := (livePhys.filter fun (_, _, endPos) => endPos < lo).map (·.2.1)
      let usedSet := stillLive.map (·.2.1)
      let availAll := (freed ++ freeGprInit).filter fun p => !usedSet.contains p
      let availCallee := availAll.filter fun p => calleeSaved.contains p
      let availCaller := availAll.filter fun p => !calleeSaved.contains p
      let findCoalesced (pool : List UInt8) : Option UInt8 :=
        affinities.findSome? fun (u, v) =>
          let partner? := if u == r then some v else if v == r then some u else none
          match partner? with
          | some partner =>
            if h : partner.toNat < locsAcc.size then
              match locsAcc[partner.toNat] with
              | .physGpr p => if pool.contains p then some p else none
              | _ => none
            else none
          | none => none
      let chosen? : Option UInt8 :=
        if hasCall && !calleeSaved.isEmpty then
          if callCrossing.contains r then
            match findCoalesced availCallee with
            | some p => some p
            | none =>
              match availCallee with
              | p :: _ => some p
              | [] =>
                match findCoalesced availCaller with
                | some p => some p
                | none => availCaller.head?
          else
            match findCoalesced availAll with
            | some p => some p
            | none => (availCaller ++ availCallee).head?
        else
          match findCoalesced availAll with
          | some p => some p
          | none => (availCaller ++ availCallee).head?
      match chosen? with
      | some p =>
        let maxP' := max maxP (p.toNat + 1)
        (locsAcc.set! r.toNat (.physGpr p), (r, p, hi) :: stillLive, maxP', spills)
      | none =>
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
      let findCoalescedSimd : Option UInt8 :=
        affinities.findSome? fun (u, v) =>
          let partner? := if u == r then some v else if v == r then some u else none
          match partner? with
          | some partner =>
            if h : partner.toNat < locsAcc.size then
              match locsAcc[partner.toNat] with
              | .physSimd p => if avail.contains p then some p else none
              | _ => none
            else none
          | none => none
      let chosenSimd? : Option UInt8 :=
        match findCoalescedSimd with
        | some p => some p
        | none => avail.head?
      match chosenSimd? with
      | some p =>
        let maxS' := max maxS (p.toNat + 1)
        (locsAcc.set! r.toNat (.physSimd p), (r, p, hi) :: stillLive, maxS', spills)
      | none =>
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

/-- Reconstruct canonical `SinterSSA` live register valuation at an `ObservePt` from its side-table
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

/-! ## Coalescing & Call-Crossing Allocation Witnesses -/

/-- Sample function with a short leaf value (`r0`, dies at `.call`) and a call-crossing
    value (`r1`, live across `.call`), plus a dying `.mov` (`r3 → r4`) that coalesces. -/
def sampleCallAndMovFunc : SinterFunc :=
  SinterFunc.ofSlots "call_and_mov" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.aluImm .add64 3 0 7,
      .mov .i64 4 3,
      .call .i64 5 6 0 2 1 2,
      .alu .add64 7 5 1,
      .ret .i64 7 6]
    #[0, 1, 4]

/-- Two-parameter countdown loop where exit block precedes loop body so both loop-carried
    parameters `(i, acc)` coalesce across the back-edge with zero parallel moves. -/
def sampleCoalesceLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "coalesce_loop" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64, .tok, .i64, .tok, .tok, .i64, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 2, endOp := 5, paramsOff := 3, paramsCnt := 2, tokParam := 5 },
      { startOp := 5, endOp := 6, paramsOff := 5, paramsCnt := 0, tokParam := 7 },
      { startOp := 6, endOp := 9, paramsOff := 5, paramsCnt := 0, tokParam := 8 }]
    #[.const64 .i64 2 0,
      .br 1 1 2 1,
      .observePt 1 5,
      .cmp .eq false 6 3 2,
      .brCond 6 2 5 0 3 5 0 5,
      .ret .i64 4 7,
      .alu .add64 9 4 3,
      .aluImm .sub64 10 3 1,
      .br 1 5 2 8]
    #[0, 0, 2, 3, 4, 10, 9]

set_option maxRecDepth 32768 in
/-- Coalescing witness:
    1. In `sampleLoopFunc`, entry param `3 → 5` and back-edge index `13 → 4` coalesce.
    2. In `sampleCoalesceLoopFunc`, BOTH loop back-edge arguments `(10 → 3, 9 → 4)` coalesce
       to `scheduleParallelMoves = []` (`0`-byte back-edge parallel moves on both x64 & ARM64!).
    3. In `sampleCallAndMovFunc`, dying `.mov` (`3 → 4`) coalesces to the same GPR (`0` bytes!). -/
theorem regalloc_coalesces_mov_and_loop_backedge :
    let pLoopX := linearScanAlloc sampleLoopFunc 10
    let pLoopA := linearScanAlloc sampleLoopFunc 16 16
    let pCoalX := linearScanAlloc sampleCoalesceLoopFunc 10
    let pCoalA := linearScanAlloc sampleCoalesceLoopFunc 16 16
    let pCallX := linearScanAlloc sampleCallAndMovFunc 10
    pLoopX.locOf 13 == pLoopX.locOf 4 &&
    pLoopX.locOf 3 == pLoopX.locOf 5 &&
    pLoopA.locOf 13 == pLoopA.locOf 4 &&
    pLoopA.locOf 3 == pLoopA.locOf 5 &&
    scheduleParallelMoves pCoalX pCoalX [10, 9] [3, 4] false == [] &&
    scheduleParallelMoves pCoalA pCoalA [10, 9] [3, 4] false == [] &&
    pCallX.locOf 4 == pCallX.locOf 3 := by decide +kernel

set_option maxRecDepth 32768 in
/-- Call-crossing witness: on both x86-64 (`0..3` callee-saved, `4..9` caller-saved) and ARM64
    (`12..15` callee-saved, `0..11` caller-saved), call-crossing `r1` gets a callee-saved GPR
    while non-call-crossing `r0` gets a caller-saved GPR! -/
theorem regalloc_prefers_callee_saved_across_call :
    let pX := linearScanAlloc sampleCallAndMovFunc 10
    let pA := linearScanAlloc sampleCallAndMovFunc 16 16
    (match pX.locOf 1, pX.locOf 0 with
     | .physGpr c, .physGpr l => c < 4 && 4 ≤ l
     | _, _ => false) &&
    (match pA.locOf 1, pA.locOf 0 with
     | .physGpr c, .physGpr l => 12 ≤ c && l < 12
     | _, _ => false) := by decide +kernel

#trjitt_verify_axioms regalloc_coalesces_mov_and_loop_backedge
#trjitt_verify_axioms regalloc_prefers_callee_saved_across_call

end Sinter.Backend
