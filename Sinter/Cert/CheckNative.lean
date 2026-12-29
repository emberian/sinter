/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64
import Sinter.Backend.Arm64

/-!
# Structural certificates for native code

Recheck IR well-formedness and storage, reconstruct every prologue, slot and
terminator at its certified offset, then match the complete code and observation
table. The arena preservation conclusion concerns IR execution. Machine-level
execution for the scalar fragment is proved in `Sinter.Cert.NativeIsaSim`.
-/

set_option autoImplicit false

namespace Sinter.Cert

open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Backend.Arm64

/-! ## 1. Head-Consuming Linear `List UInt8` Byte Stream Matcher -/

/-- Consume `expected` from the head of `rem` in $O(|expected|)$ structural `List` steps. -/
def stripPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | [], rem => some rem
  | e :: es, b :: bs => if e == b then stripPrefix es bs else none
  | _ :: _, [] => none

/-- Exact decomposition theorem: `stripPrefix expected rem = some rem'` iff `rem = expected ++ rem'`. -/
theorem stripPrefix_eq_some {expected rem rem' : List UInt8}
    (h : stripPrefix expected rem = some rem') :
    rem = expected ++ rem' := by
  induction expected generalizing rem with
  | nil =>
    injection h with hEq
  | cons e es ih =>
    cases rem with
    | nil => nomatch h
    | cons b bs =>
      unfold stripPrefix at h
      by_cases heb : e == b
      · simp only [heb, ↓reduceIte] at h
        have heq : e = b := beq_iff_eq.mp heb
        subst heq
        rw [List.cons_append, ih h]
      · simp [heb] at h

theorem stripPrefix_self_append (expected rem : List UInt8) :
    stripPrefix expected (expected ++ rem) = some rem := by
  induction expected with
  | nil => rfl
  | cons e es ih =>
    unfold stripPrefix
    simp [ih]

#trjitt_verify_axioms stripPrefix_eq_some
#trjitt_verify_axioms stripPrefix_self_append

/-! ## 2. Live-Set Register/Spill Non-Aliasing Validator (`checkAllocNonAliasing`) -/

private def noDupLocs : List RegLoc → Bool
  | [] => true
  | .erased :: ls => noDupLocs ls
  | l :: ls => !ls.contains l && noDupLocs ls

private abbrev RegSet := List VReg

-- Insert each member once, including when a slot reads an operand twice.
private def joinRegs (xs ys : RegSet) : RegSet :=
  ys.foldl (fun acc r => if acc.contains r then acc else r :: acc) xs

private structure Flow where
  params : RegSet
  slots : List SinterSlot
  uses : RegSet
  defs : RegSet
  succs : List Nat

private def flowOf (fn : SinterFunc) (blk : SinterBlock) (slots : List SinterSlot) : Flow :=
  let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
  let (uses, defs) := slots.foldl (init := (([] : RegSet), params)) fun (u,d) sl =>
    (joinRegs u ((slotUses fn sl).filter fun r => !d.contains r), joinRegs d (slotDefs sl))
  let succs := match slots.getLast? with
    | some (.br b ..) => [b.toNat]
    | some (.brCond _ t _ _ f ..) => [t.toNat, f.toNat]
    | _ => []
  ⟨params, slots, uses, defs, succs⟩

private def liveOut (ins : List RegSet) (b : Flow) : RegSet :=
  b.succs.foldl (fun acc i => joinRegs acc (ins[i]?.getD [])) []

-- Each round propagates along one more CFG edge. A shortest path has fewer
-- edges than blocks. Fail closed if the sets have not stabilized by then.
private def solveLive (blocks : List Flow) : Nat → List RegSet → Option (List RegSet)
  | 0, _ => none
  | fuel + 1, ins =>
    let next := blocks.map fun b =>
      joinRegs b.uses ((liveOut ins b).filter fun r => !b.defs.contains r)
    if (next.zip ins).all (fun (n, old) => n.length == old.length && n.all old.contains)
    then some ins else solveLive blocks fuel next

/-- The read and write phases are distinct. A result may reuse a dying input,
    but even an unused result with storage must not overwrite a live value. -/
def checkAllocNonAliasing (fn : SinterFunc) (plan : AllocPlan) (maxPhys : Nat)
    (maxSimd : Nat := 12) : Bool := Id.run do
  if plan.locs.size != fn.numRegs.toNat || plan.numPhysUsed.toNat > maxPhys ||
      plan.numSimdUsed.toNat > maxSimd then return false
  let locs := plan.locs.toList
  let loc (r : VReg) := locs[r.toNat]?.getD .erased
  let boundsOk := locs.all fun
    | .physGpr p => p < plan.numPhysUsed && p.toNat < maxPhys
    | .physSimd p => p < plan.numSimdUsed && p.toNat < maxSimd
    | .spill s => s < plan.numSpills
    | .spill128 s => s < plan.numSpill128
    | .erased => true
  if !boundsOk then return false
  let some slices := fn.blockSlices | return false
  let blocks := (fn.blocks.toList.zip slices.toList).map fun (b, sls) => flowOf fn b sls
  let some ins := solveLive blocks (blocks.length + 1) (List.replicate blocks.length [])
    | return false
  let types := fn.regTypes.toList
  let readable (r : VReg) := match types[r.toNat]? with
    | none => false
    | some ty => ty == .tok || ty == .shapeGuard ||
        (loc r != .erased && (loc r).isSimd == (ty == .f32 || ty == .f64 || ty == .v128))
  let distinct (rs : RegSet) := noDupLocs (rs.map loc)
  let some slots := fn.decodeAllSlots | return false
  if !slots.all (fun sl => (slotUses fn sl).all readable) then return false
  let obs := (computeObserveLiveSets fn).map fun (id, bi, pc, rs) =>
    (id, bi, pc, rs.map fun r => (r, loc r))
  if plan.liveAtObs != obs then return false
  return blocks.all fun b =>
    let (entry, ok) := b.slots.reverse.foldl (init := (liveOut ins b, true)) fun (after, ok) sl =>
      let defs := slotDefs sl
      let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
      (before, ok && distinct (joinRegs after defs) && distinct before)
    ok && distinct (joinRegs entry b.params)

/-! ## 3. Total x86-64 Binary Certificate Verifier (`checkNativeModuleX64`) -/

private def shortValidX64 (fn : SinterFunc) (fw : X64FuncWitness) (afterBodyOff : Nat)
    (s1 s2 : Bool) (term : SinterSlot) : Bool :=
  match term with
  | .br tgt aOff aCnt _ =>
    if !s1 then true else
    let actuals := (fn.getArgs aOff aCnt).getD []
    let formals := if h : tgt.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[tgt.toNat].paramsOff fn.blocks[tgt.toNat].paramsCnt).getD [] else []
    let movesLen := (X64.emitParallelMoves fw.alloc fw.alloc actuals formals).length
    let tOff : Int := if h : tgt.toNat < fw.blkOffs.size then (fw.blkOffs[tgt.toNat] : Int) else 0
    X64.fitsDisp8 (tOff - ((afterBodyOff + movesLen + 2 : Nat) : Int))
  | .brCond _ tb tOff tCnt fb fOff fCnt _ =>
    let tActuals := (fn.getArgs tOff tCnt).getD []
    let tFormals := if h : tb.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[tb.toNat].paramsOff fn.blocks[tb.toNat].paramsCnt).getD [] else []
    let fActuals := (fn.getArgs fOff fCnt).getD []
    let fFormals := if h : fb.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[fb.toNat].paramsOff fn.blocks[fb.toNat].paramsCnt).getD [] else []
    let tLen := (X64.emitParallelMoves fw.alloc fw.alloc tActuals tFormals).length
    let fLen := (X64.emitParallelMoves fw.alloc fw.alloc fActuals fFormals).length
    let jT := if s1 then 2 else 5
    let jF := if s2 then 2 else 5
    let headLen := (X64.loadVRegInto fw.alloc (match term with | .brCond c .. => c | _ => 0) X64.rcx).length + 3
    let skipShort := X64.fitsDisp8 ((tLen + jT : Nat) : Int)
    let skipLen := if skipShort then 2 else 6
    let jmpTOff := afterBodyOff + headLen + skipLen + tLen
    let tbOff : Int := if h : tb.toNat < fw.blkOffs.size then (fw.blkOffs[tb.toNat] : Int) else 0
    let ok1 := !s1 || X64.fitsDisp8 (tbOff - ((jmpTOff + 2 : Nat) : Int))
    let jmpFOff := jmpTOff + jT + fLen
    let fbOff : Int := if h : fb.toNat < fw.blkOffs.size then (fw.blkOffs[fb.toNat] : Int) else 0
    let ok2 := !s2 || X64.fitsDisp8 (fbOff - ((jmpFOff + 2 : Nat) : Int))
    ok1 && ok2
  | _ => !s1 && !s2

/-! ## Reconstruct the complete byte and observation partition -/

/-- One piece per prologue and per slot, in reverse order while building.
    The cursor is absolute, so identical local observation IDs in different
    functions cannot be exchanged. -/
structure NativeLayout where
  cursor : Nat := 0
  piecesRev : List (List UInt8) := []
  obsRev : List ObserveEntry := []

def NativeLayout.bytes (l : NativeLayout) := l.piecesRev.reverse.flatten

private def NativeLayout.push (l : NativeLayout) (bytes : List UInt8) : NativeLayout :=
  { l with cursor := l.cursor + bytes.length, piecesRev := bytes :: l.piecesRev }

private structure Templates where
  plan : AllocPlan
  entry : Nat
  offsets : Array Nat
  alignment : Nat
  prologue : List UInt8
  body : Nat → SinterSlot → List UInt8
  term : Nat → Nat → SinterSlot → Option (List UInt8)
  physical : RegLoc → PhysLoc

private def layoutFunc (fn : SinterFunc) (t : Templates) (start : NativeLayout) :
    Option NativeLayout := do
  guard (start.cursor == t.entry && t.entry % t.alignment == 0 &&
    t.prologue.length % t.alignment == 0 && t.offsets.size == fn.blocks.size)
  let slices ← fn.blockSlices
  let (out, stop) ← (List.range fn.blocks.size).foldlM
      (init := (start.push t.prologue, 0)) fun (cur, first) bi => do
    let blk ← fn.blocks[bi]?
    let offset ← t.offsets[bi]?
    guard (offset == cur.cursor && blk.startOp.toNat == first)
    let slots ← slices[bi]?
    let term ← slots.getLast?
    let (body, _) ← (slots.take (slots.length - 1)).foldlM
        (init := (cur, first)) fun (l, pc) sl => do
      let bytes := t.body l.cursor sl
      guard (bytes.length % t.alignment == 0)
      let next := l.push bytes
      match sl with
      | .observePt id _ =>
        guard (bi < 65536 && l.cursor < 4294967296)
        -- The allocation check ties liveAtObs to the recomputed CFG live sets.
        let (_, _, _, live) ← t.plan.liveAtObs.find? fun (i, b, p, _) =>
          i == id && b.toNat == bi && p.toNat == pc
        let row : ObserveEntry :=
          ⟨id, bi.toUInt16, pc.toUInt32, l.cursor.toUInt32,
            (live.map fun (r, loc) => (r, t.physical loc)).toArray⟩
        pure ({ next with obsRev := row :: l.obsRev }, pc + 1)
      | _ => pure (next, pc + 1)
    let endBytes ← t.term bi body.cursor term
    guard (endBytes.length % t.alignment == 0)
    pure (body.push endBytes, blk.endOp.toNat)
  guard (stop == fn.numOps.toNat)
  pure out

def layoutX64 (ir : SinterModule) (w : X64ModWitness) : Option NativeLayout :=
  let offsets := (w.funcs.toList.map (·.entryOff)).toArray
  (List.range ir.funcs.size).foldlM (init := {}) fun l fi => do
    let fn ← ir.funcs[fi]?
    let fw ← w.funcs[fi]?
    let a := fw.alloc
    guard (fw.shortFlags.size == fn.blocks.size)
    layoutFunc fn {
      plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 1
      prologue := X64.emitPrologue fn a, body := X64.emitBodySlot fn a offsets
      term := fun bi off sl => do
        let (s1, s2) ← fw.shortFlags[bi]?
        guard (shortValidX64 fn fw off s1 s2 sl)
        pure (X64.emitTermSlot fn a offsets fw.blkOffs off s1 s2 sl)
      physical := fun
        | .physGpr p => .gpr (X64.physGprOf p)
        | .physSimd p => .simd (X64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (X64.spillDisp s))
        | .spill128 s => .stackSlot (Int32.ofInt (X64.spill128Disp a.numSpills s))
        | .erased => .constVal 0 } l

def layoutArm64 (ir : SinterModule) (w : Arm64ModWitness) : Option NativeLayout :=
  let offsets := (w.funcs.toList.map (·.entryOff)).toArray
  (List.range ir.funcs.size).foldlM (init := {}) fun l fi => do
    let fn ← ir.funcs[fi]?
    let fw ← w.funcs[fi]?
    let a := fw.alloc
    layoutFunc fn {
      plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 4
      prologue := Arm64.emitPrologue fn a, body := Arm64.emitBodySlot fn a offsets
      term := fun _ off sl => some (Arm64.emitTermSlot fn a offsets fw.blkOffs off sl)
      physical := fun
        | .physGpr p => .gpr (Arm64.physGprOf p)
        | .physSimd p => .simd (Arm64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (Arm64.spillByteOff s : Int))
        | .spill128 s => .stackSlot (Int32.ofInt (Arm64.spill128ByteOff a.numSpills s : Int))
        | .erased => .constVal 0 } l

/-- The table has one complete row per observation, in function, block and
    instruction order. Each row includes the exact native byte offset. -/
def NativePartition (layout : Option NativeLayout) (code : ByteArray)
    (table : Array ObserveEntry) : Prop :=
  ∃ l, layout = some l ∧ code.data.toList = l.bytes ∧
    l.cursor = code.size ∧ table.toList = l.obsRev.reverse

private def checkLayout (layout : Option NativeLayout) (code : ByteArray)
    (table : Array ObserveEntry) : Bool :=
  match layout with
  | none => false
  | some l =>
    l.cursor == code.size && decide (table.toList = l.obsRev.reverse) &&
      stripPrefix l.bytes code.data.toList == some []

private theorem checkLayout_sound {layout code table} (h : checkLayout layout code table = true) :
    NativePartition layout code table := by
  cases layout with
  | none => contradiction
  | some l =>
    simp only [checkLayout, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨l, rfl, by simpa using stripPrefix_eq_some h.2, h.1.1, h.1.2⟩

private def checkFuncsX64 (ir : SinterModule) (w : X64ModWitness) (code : ByteArray) : Bool :=
  (List.range ir.funcs.size).all (fun i =>
    checkAllocNonAliasing ir.funcs[i]! w.funcs[i]!.alloc 10 12) &&
    checkLayout (layoutX64 ir w) code w.observeTable

private def checkFuncsArm64 (ir : SinterModule) (w : Arm64ModWitness) (code : ByteArray) : Bool :=
  (List.range ir.funcs.size).all (fun i =>
    checkAllocNonAliasing ir.funcs[i]! w.funcs[i]!.alloc 16 16) &&
    checkLayout (layoutArm64 ir w) code w.observeTable

def checkNativeModuleX64 (ir : SinterModule) (codeBytes : ByteArray) (w : X64ModWitness) : Bool :=
  checkModuleWf ir && w.funcs.size == ir.funcs.size &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ codeBytes.size) &&
    checkFuncsX64 ir w codeBytes

def checkNativeModuleArm64 (ir : SinterModule) (codeBytes : ByteArray) (w : Arm64ModWitness) : Bool :=
  checkModuleWf ir && w.funcs.size == ir.funcs.size && codeBytes.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe =>
      oe.nativeOff.toNat ≤ codeBytes.size && oe.nativeOff.toNat % 4 == 0) &&
    checkFuncsArm64 ir w codeBytes

/-! ## Structural soundness -/

private theorem checkFuncsX64_decomp {ir w code} (h : checkFuncsX64 ir w code = true) :
    (∀ i, i < ir.funcs.size →
      checkAllocNonAliasing ir.funcs[i]! w.funcs[i]!.alloc 10 12 = true) ∧
    NativePartition (layoutX64 ir w) code w.observeTable := by
  simp only [checkFuncsX64, Bool.and_eq_true] at h
  obtain ⟨ha, hp⟩ := h
  exact ⟨fun i hi => List.all_eq_true.mp ha i (List.mem_range.mpr hi), checkLayout_sound hp⟩

private theorem checkFuncsArm64_decomp {ir w code} (h : checkFuncsArm64 ir w code = true) :
    (∀ i, i < ir.funcs.size →
      checkAllocNonAliasing ir.funcs[i]! w.funcs[i]!.alloc 16 16 = true) ∧
    NativePartition (layoutArm64 ir w) code w.observeTable := by
  simp only [checkFuncsArm64, Bool.and_eq_true] at h
  obtain ⟨ha, hp⟩ := h
  exact ⟨fun i hi => List.all_eq_true.mp ha i (List.mem_range.mpr hi), checkLayout_sound hp⟩

theorem checkNativeModuleX64_partition {ir code w} (h : checkNativeModuleX64 ir code w = true) :
    NativePartition (layoutX64 ir w) code w.observeTable := by
  simp only [checkNativeModuleX64, Bool.and_eq_true] at h
  exact (checkFuncsX64_decomp h.2).2

#trjitt_verify_axioms checkNativeModuleX64_partition

theorem checkNativeModuleX64_sound (ir : SinterModule) (codeBytes : ByteArray) (w : X64ModWitness)
    (hcert : checkNativeModuleX64 ir codeBytes w = true) :
    checkModuleWf ir = true ∧
    w.funcs.size = ir.funcs.size ∧
    (∀ fi, fi < ir.funcs.size →
      checkAllocNonAliasing ir.funcs[fi]! w.funcs[fi]!.alloc 10 = true) ∧
    (∀ oe ∈ w.observeTable.toList, oe.nativeOff.toNat ≤ codeBytes.size) ∧
    (∀ st st', (∀ i (hi : i < st.arenas.size), st.arenas[i].wf = true) →
      stepState ir st = some (.next st') →
      ∀ i (hi : i < st'.arenas.size), st'.arenas[i].wf = true) := by
  simp only [checkNativeModuleX64, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨wf, size⟩, obs⟩, funcs⟩ := hcert
  exact ⟨wf, size, (checkFuncsX64_decomp funcs).1, obs,
    stepState_preserves_arenas_wf ir⟩

#trjitt_verify_axioms checkNativeModuleX64_sound

theorem checkNativeModuleArm64_sound (ir : SinterModule) (codeBytes : ByteArray) (w : Arm64ModWitness)
    (hcert : checkNativeModuleArm64 ir codeBytes w = true) :
    checkModuleWf ir = true ∧
    w.funcs.size = ir.funcs.size ∧
    codeBytes.size % 4 = 0 ∧
    (∀ idx : UInt8, Arm64.physGprOf idx ≠ 18) ∧
    (∀ oe ∈ w.observeTable.toList, oe.nativeOff.toNat ≤ codeBytes.size ∧ oe.nativeOff.toNat % 4 = 0) ∧
    (∀ i, i < ir.funcs.size →
      checkAllocNonAliasing ir.funcs[i]! w.funcs[i]!.alloc 16 16 = true) ∧
    NativePartition (layoutArm64 ir w) codeBytes w.observeTable ∧
    (∀ st st', (∀ i (hi : i < st.arenas.size), st.arenas[i].wf = true) →
      stepState ir st = some (.next st') →
      ∀ i (hi : i < st'.arenas.size), st'.arenas[i].wf = true) := by
  simp only [checkNativeModuleArm64, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨⟨wf, size⟩, align⟩, obs⟩, funcs⟩ := hcert
  obtain ⟨alloc, partition⟩ := checkFuncsArm64_decomp funcs
  exact ⟨wf, size, align, Arm64.physGprOf_ne_x18, obs, alloc, partition,
    stepState_preserves_arenas_wf ir⟩

#trjitt_verify_axioms checkNativeModuleArm64_sound

/-! ## 6. Concrete Kernel-Evaluated Binary Certificates & `#tooth` Refusal Witnesses -/

set_option maxRecDepth 65536 in
/-- Pure-kernel certificate verification of `sampleTailLoopModule` compiled to x86-64 machine bytes! -/
theorem sampleTailLoop_x64_certified :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleX64 sampleTailLoopModule code wit && code.size > 40 && wit.observeTable.size == 1
     | none => false) = true := rfl

set_option maxRecDepth 65536 in
/-- Pure-kernel certificate verification of `sampleTailLoopModule` compiled to AArch64 machine bytes! -/
theorem sampleTailLoop_arm64_certified :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleArm64 sampleTailLoopModule code wit && code.size > 40 && wit.observeTable.size == 1
     | none => false) = true := rfl

set_option maxRecDepth 65536 in
/-- `#tooth` witness (x86-64): flipping 1 byte inside the emitted x86-64 code stream is refused! -/
theorem tooth_x64_mutated_code_refused :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) =>
       let badCode := ByteArray.mk { toList := code.data.toList.set 24 (code.get! 24 ^^^ 0xFF) }
       checkNativeModuleX64 sampleTailLoopModule badCode wit
     | none => true) = false := rfl

set_option maxRecDepth 65536 in
/-- `#tooth` witness (ARM64): flipping 1 byte inside the emitted ARM64 code stream is refused! -/
theorem tooth_arm64_mutated_code_refused :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) =>
       let badCode := ByteArray.mk { toList := code.data.toList.set 24 (code.get! 24 ^^^ 0xFF) }
       checkNativeModuleArm64 sampleTailLoopModule badCode wit
     | none => true) = false := rfl

#trjitt_verify_axioms sampleTailLoop_x64_certified
#trjitt_verify_axioms sampleTailLoop_arm64_certified
#trjitt_verify_axioms tooth_x64_mutated_code_refused
#trjitt_verify_axioms tooth_arm64_mutated_code_refused


/-! ## Allocation and observation refusal tests -/
namespace NativeTests

def finalizeMod : SinterModule := { funcs := #[sampleFinalizeFunc], entryFunc := 0 }

def forgedErasedPlan : AllocPlan :=
  { numPhysUsed := 0, numSimdUsed := 0, numSpills := 0, numSpill128 := 0,
    locs := #[.erased, .erased, .erased], liveAtObs := [] }

def forgedErasedBytes : ByteArray :=
  let fn := sampleFinalizeFunc
  let pro := X64.emitPrologue fn forgedErasedPlan
  let s0  := X64.emitBodySlot fn forgedErasedPlan #[0] pro.length (.aluImm .add64 2 0 1000)
  let s1  := X64.emitTermSlot fn forgedErasedPlan #[0] #[pro.length] (pro.length + s0.length) false false (.ret .i64 2 1)
  ByteArray.mk { toList := pro ++ s0 ++ s1 }

def forgedErasedWit : X64.X64ModWitness :=
  let proLen := (X64.emitPrologue sampleFinalizeFunc forgedErasedPlan).length
  { funcs := #[{ alloc := forgedErasedPlan, entryOff := 0, blkOffs := #[proLen], shortFlags := #[(false, false)] }],
    observeTable := #[] }

def twoLiveFunc : SinterFunc :=
  SinterFunc.ofSlots "two_live" 1 .i64
    #[.i64, .tok, .i64, .i64]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.const64 .i64 2 10, .alu .add64 3 0 2, .ret .i64 3 1]
    #[0]

def forgedAliasedPlan : AllocPlan :=
  { numPhysUsed := 1, numSimdUsed := 0, numSpills := 0, numSpill128 := 0,
    locs := #[.physGpr 0, .erased, .physGpr 0, .physGpr 0], liveAtObs := [] }

def forgedScratchSimdPlan : AllocPlan :=
  { numPhysUsed := 0, numSimdUsed := 16, numSpills := 0, numSpill128 := 0,
    locs := #[.physSimd 15, .erased, .physSimd 14], liveAtObs := [] }

set_option maxRecDepth 65536

theorem tooth_erased_refused :
    checkNativeModuleX64 finalizeMod forgedErasedBytes forgedErasedWit = false := rfl

theorem tooth_aliased_refused :
    checkModuleWf { funcs := #[twoLiveFunc], entryFunc := 0 } = true ∧
    checkAllocNonAliasing twoLiveFunc forgedAliasedPlan 10 = false := ⟨rfl, rfl⟩

theorem tooth_scratch_refused :
    checkAllocNonAliasing sampleFinalizeFunc forgedScratchSimdPlan 10 = false := rfl

theorem tooth_missing_observation_refused :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleX64 sampleTailLoopModule code { wit with observeTable := #[] }
     | none => true) = false := rfl

theorem tooth_arm_observation_map_refused :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) =>
       let bad := wit.observeTable.toList.map fun row => { row with liveMap := #[] }
       checkNativeModuleArm64 sampleTailLoopModule code { wit with observeTable := bad.toArray }
     | none => true) = false := rfl

theorem tooth_wrong_bank_refused :
    checkAllocNonAliasing sampleFinalizeFunc
      { forgedScratchSimdPlan with numSimdUsed := 1, locs := #[.physSimd 0, .erased, .physSimd 0] }
      10 = false := rfl

theorem tooth_spill_refused :
    checkAllocNonAliasing sampleFinalizeFunc
      { forgedErasedPlan with locs := #[.spill 0, .erased, .spill 0] } 10 = false := rfl

#trjitt_verify_axioms tooth_erased_refused
#trjitt_verify_axioms tooth_aliased_refused
#trjitt_verify_axioms tooth_scratch_refused
#trjitt_verify_axioms tooth_missing_observation_refused
#trjitt_verify_axioms tooth_arm_observation_map_refused
#trjitt_verify_axioms tooth_wrong_bank_refused
#trjitt_verify_axioms tooth_spill_refused

end NativeTests
end Sinter.Cert
