/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Data.HashSet.Lemmas
import Sinter.Core.ParallelMap
import Sinter.Cert.ReplayLayout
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

namespace Sinter.Core
open Sinter.Backend

def preservesPin (arm : Bool) (plan : AllocPlan) : Bool :=
  plan.locs.toList.all fun loc => match loc with
    | .physGpr i => if arm then i < 16 && Arm64.physGprOf i != Arm64.heapBase
                      else i < 9 && X64.physGprOf i != X64.r11
    | _ => true

theorem pin_not_allocated {arm : Bool} {plan : AllocPlan} {i : UInt8}
    (safe : preservesPin arm plan = true) (mem : RegLoc.physGpr i ∈ plan.locs.toList) :
    if arm then Arm64.physGprOf i ≠ Arm64.heapBase else X64.physGprOf i ≠ X64.r11 := by
  have h := List.all_eq_true.mp safe _ mem
  cases arm <;> simp at h ⊢ <;> exact h.2

end Sinter.Core

namespace Sinter.Cert

open Sinter.Ir Sinter.Backend Sinter.Backend.X64 Sinter.Backend.Arm64

open Sinter.Ir.Liveness

private theorem replaySlices (fn : SinterFunc) : (replayData fn).slices = fn.blockSlices := rfl

attribute [local simp] Encoding.view_length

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

/-! ## 2. Live-Set Register/Spill Non-Aliasing Validator (`checkAllocNonAliasing`) -/

def noDupLocs : List RegLoc → Bool
  | [] => true
  | .erased :: ls => noDupLocs ls
  | l :: ls => !ls.contains l && noDupLocs ls

-- A register bank fits in 256 bits. Spill indices use all 16 bits, so
-- allocate only the slots touched in this particular read or write phase.
private structure SeenLocs where
  gpr : Nat := 0
  simd : Nat := 0
  spill : Std.HashSet UInt16 := ∅
  spill128 : Std.HashSet UInt16 := ∅

private def SeenLocs.has (s : SeenLocs) : RegLoc → Bool
  | .physGpr i => s.gpr.testBit i.toNat
  | .physSimd i => s.simd.testBit i.toNat
  | .spill i => s.spill.contains i
  | .spill128 i => s.spill128.contains i
  | .erased => false

private def SeenLocs.mark (s : SeenLocs) : RegLoc → SeenLocs
  | .physGpr i => { s with gpr := s.gpr ||| (1 <<< i.toNat) }
  | .physSimd i => { s with simd := s.simd ||| (1 <<< i.toNat) }
  | .spill i => { s with spill := s.spill.insert i }
  | .spill128 i => { s with spill128 := s.spill128.insert i }
  | .erased => s

private theorem SeenLocs.has_mark (s : SeenLocs) (x y : RegLoc) :
    (s.mark x).has y = false ↔ s.has y = false ∧ (x ≠ .erased → x ≠ y) := by
  cases x <;> cases y <;>
    simp [mark, has, Nat.shiftLeft_eq, Nat.testBit_two_pow, UInt8.toNat_inj, and_comm]

private def SeenLocs.scan : SeenLocs → List RegLoc → Bool
  | _, [] => true
  | s, x :: xs => if s.has x then false else scan (s.mark x) xs

def noDupLocsFast (xs : List RegLoc) : Bool := SeenLocs.scan {} xs

private theorem SeenLocs.scan_ok (s : SeenLocs) (xs : List RegLoc) :
    s.scan xs = true ↔ noDupLocs xs = true ∧ ∀ x ∈ xs, s.has x = false := by
  induction xs generalizing s with
  | nil => simp [scan, noDupLocs]
  | cons x xs ih =>
    have step : noDupLocs (x :: xs) = true ↔
        noDupLocs xs = true ∧ (x ≠ .erased → x ∉ xs) := by
      cases x <;> simp [noDupLocs, List.contains_eq_mem, and_comm]
    rw [scan, step]
    simp only [ih, has_mark, List.forall_mem_cons, Bool.ite_eq_true_distrib]
    grind

theorem noDupLocs_eq_fast : @noDupLocs = @noDupLocsFast := by
  funext xs
  rw [Bool.eq_iff_iff, noDupLocsFast, SeenLocs.scan_ok]
  exact ⟨fun ok => ⟨ok, fun x _ => by cases x <;> simp [SeenLocs.has]⟩, And.left⟩

theorem noDupLocs_map_ne {α : Type} {f : α → RegLoc} :
    ∀ {xs : List α}, noDupLocs (xs.map f) = true →
      ∀ {a b : α}, a ∈ xs → b ∈ xs → a ≠ b → f a ≠ .erased → f a ≠ f b
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | x :: xs, hnd, a, b, ha, hb, hab, hne => by
    simp only [List.map_cons] at hnd
    cases hx : f x with
    | erased =>
      rw [hx] at hnd
      simp only [noDupLocs] at hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact absurd hx hne
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rw [hx]; exact hne
        · exact noDupLocs_map_ne hnd ha' hb' hab hne
    | physGpr _ | physSimd _ | spill _ | spill128 _ =>
      rw [hx] at hnd
      simp only [noDupLocs, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
                 decide_eq_false_iff_not] at hnd
      obtain ⟨hnotIn, hndTl⟩ := hnd
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd rfl hab
        · intro heq
          apply hnotIn
          rw [← hx, heq]
          exact List.mem_map_of_mem (f := f) hb'
      · rcases List.mem_cons.mp hb with rfl | hb'
        · intro heq
          apply hnotIn
          rw [← hx, ← heq]
          exact List.mem_map_of_mem (f := f) ha'
        · exact noDupLocs_map_ne hndTl ha' hb' hab hne

theorem mem_joinRegs {xs ys : List VReg} {r : VReg} :
    r ∈ joinRegs xs ys ↔ r ∈ xs ∨ r ∈ ys := by
  induction ys generalizing xs with
  | nil => simp [joinRegs]
  | cons y ys ih =>
    simp only [joinRegs, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases hc : xs.contains y
    · simp only [hc, ↓reduceIte, List.mem_cons]
      have hy : y ∈ xs := List.contains_iff_mem.mp hc
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      exact ⟨fun h => by rcases h with (rfl | h) | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h),
             fun h => by rcases h with h | rfl | h; exact Or.inl (Or.inr h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩

theorem locList_eq_locOf (plan : AllocPlan) (r : VReg) :
    (plan.locs.toList[r.toNat]?.getD .erased) = plan.locOf r := by
  unfold AllocPlan.locOf
  by_cases h : r.toNat < plan.locs.size
  · have hl : r.toNat < plan.locs.toList.length := by simpa using h
    rw [dite_eq_left h, List.getElem?_eq_getElem hl, Option.getD_some]; rfl
  · have hl : plan.locs.toList.length ≤ r.toNat := by simp; omega
    rw [dite_eq_right h, List.getElem?_eq_none hl, Option.getD_none]

/-- Keep the verifier's concrete reductions over lists but compile a
    constant-time read. The equivalence holds for out-of-bounds reads too. -/
private def regRead {α : Type} (a : Array α) (i : Nat) := a.toList[i]?
private def regReadFast {α : Type} (a : Array α) (i : Nat) := a[i]?

private theorem regRead_eq : @regRead = @regReadFast := by
  funext α a i
  simp [regRead, regReadFast]

/-- The read and write phases are distinct. A result may reuse a dying input,
    but even an unused result with storage must not overwrite a live value. -/
def checkStorage (fn : SinterFunc) (plan : AllocPlan) (maxPhys maxSimd : Nat)
    (data : ReplayData) : Bool := Id.run do
  if plan.locs.size != fn.numRegs.toNat || plan.numPhysUsed.toNat > maxPhys ||
      plan.numSimdUsed.toNat > maxSimd then return false
  let locs := plan.locs.toList
  let loc (r : VReg) := (regReadFast plan.locs r.toNat).getD .erased
  let boundsOk := locs.all fun
    | .physGpr p => p < plan.numPhysUsed && p.toNat < maxPhys
    | .physSimd p => p < plan.numSimdUsed && p.toNat < maxSimd
    | .spill s => s < plan.numSpills
    | .spill128 s => s < plan.numSpill128
    | .erased => true
  if !boundsOk then return false
  let some slices := data.slices | return false
  let blocks := (fn.blocks.toList.zip slices.toList).map fun (b, sls) => flowOf fn b sls
  let some ins := solveLive blocks (blocks.length + 1) (List.replicate blocks.length [])
    | return false
  let readable (r : VReg) := match regReadFast fn.regTypes r.toNat with
    | none => false
    | some ty => ty == .tok || ty == .shapeGuard ||
        (loc r != .erased && (loc r).isSimd == (ty == .f32 || ty == .f64 || ty == .v128))
  let writable (r : VReg) := match regReadFast fn.regTypes r.toNat with
    | none => false
    | some ty =>
      let l := loc r
      if l == .erased then true
      else ty != .tok && ty != .shapeGuard &&
        l.isSimd == (ty == .f32 || ty == .f64 || ty == .v128)
  let distinct (rs : RegSet) := noDupLocs (rs.map loc)
  let some slots := data.slots | return false
  if !(List.range fn.numRegs.toNat).all (fun i => writable i.toUInt16) then return false
  if !slots.all (fun sl => (slotUses fn sl).all readable && (slotDefs sl).all writable) then return false
  let obs := data.points.obs.map fun (id, bi, pc, rs) =>
    (id, bi, pc, rs.map fun r => (r, loc r))
  if plan.liveAtObs != obs then return false
  if data.calls && !checkCallRows fn blocks ins (indexCallLive fn.numRegs.toNat data.points.calls) then
    return false
  return blocks.all fun b =>
    let (entry, ok) := b.slots.reverse.foldl (init := (liveOut ins b, true)) fun (after, ok) sl =>
      let defs := slotDefs sl
      let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
      (before, ok && distinct (joinRegs after defs) && distinct before)
    ok && distinct (joinRegs entry b.params)

def checkAllocNonAliasing (fn : SinterFunc) (plan : AllocPlan) (maxPhys : Nat)
    (maxSimd : Nat := 12) : Bool :=
  checkStorage fn plan maxPhys maxSimd (replayData fn)

/-! ## 3. Total x86-64 Binary Certificate Verifier (`checkNativeModuleX64`) -/

/-- The table has one complete row per observation, in function, block and
    instruction order. Each row includes the exact native byte offset. -/
def NativePartition (layout : Option NativeLayout) (code : ByteArray)
    (table : Array ObserveEntry) : Prop :=
  ∃ l, layout = some l ∧ code.data.toList = l.bytes ∧
    l.cursor = code.size ∧ table.toList = l.obsRev.reverse

def checkLayout (layout : Option NativeLayout) (code : ByteArray)
    (table : Array ObserveEntry) : Bool :=
  match layout with
  | none => false
  | some l =>
    l.cursor == code.size && decide (table.toList = l.obsRev.reverse) &&
      code == l.text

/-- Replay one procedure from the exact previous cursor, bytes and
    observation table. This lets the kernel release intermediate reductions. -/
theorem layoutPrefixStep {step : NativeLayout → Nat → Option NativeLayout}
    {i : Nat} {before after : NativeLayout}
    (prefixOk : (List.range i).foldlM step {} = some before)
    (one : step before i = some after) :
    (List.range (i+1)).foldlM step {} = some after := by
  rw [List.range_succ, List.foldlM_append, prefixOk]
  change (step before i >>= fun x => some x) = _
  rw [one]
  rfl

private theorem checkLayout_sound {layout code table} (h : checkLayout layout code table = true) :
    NativePartition layout code table := by
  cases layout with
  | none => contradiction
  | some l =>
    simp only [checkLayout, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨l, rfl, congrArg (fun b : ByteArray => b.data.toList) h.2, h.1.1, h.1.2⟩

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

/-- Reuse the same successful module check for both targets. -/
def checkNativeModuleX64OfWf (ir : SinterModule) (codeBytes : ByteArray) (w : X64ModWitness)
    (_wf : checkModuleWf ir = true) : Bool :=
  w.funcs.size == ir.funcs.size &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ codeBytes.size) &&
    checkFuncsX64 ir w codeBytes

theorem checkNativeModuleX64OfWf_eq (ir : SinterModule) (code : ByteArray) (w : X64ModWitness)
    (wf : checkModuleWf ir = true) :
    checkNativeModuleX64OfWf ir code w wf = checkNativeModuleX64 ir code w := by
  simp [checkNativeModuleX64OfWf, checkNativeModuleX64, wf]

def checkNativeModuleArm64 (ir : SinterModule) (codeBytes : ByteArray) (w : Arm64ModWitness) : Bool :=
  checkModuleWf ir && w.funcs.size == ir.funcs.size && codeBytes.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe =>
      oe.nativeOff.toNat ≤ codeBytes.size && oe.nativeOff.toNat % 4 == 0) &&
    checkFuncsArm64 ir w codeBytes

/-- Reuse the same successful module check for both targets. -/
def checkNativeModuleArm64OfWf (ir : SinterModule) (codeBytes : ByteArray) (w : Arm64ModWitness)
    (_wf : checkModuleWf ir = true) : Bool :=
  w.funcs.size == ir.funcs.size && codeBytes.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe =>
      oe.nativeOff.toNat ≤ codeBytes.size && oe.nativeOff.toNat % 4 == 0) &&
    checkFuncsArm64 ir w codeBytes

theorem checkNativeModuleArm64OfWf_eq (ir : SinterModule) (code : ByteArray) (w : Arm64ModWitness)
    (wf : checkModuleWf ir = true) :
    checkNativeModuleArm64OfWf ir code w wf = checkNativeModuleArm64 ir code w := by
  simp [checkNativeModuleArm64OfWf, checkNativeModuleArm64, wf]

/-! ## Closed Perceus images

The proof belongs to the compiler input. Neither the register plan nor the
byte witness selects the ABI. Check the narrower x86 register bank throughout
the module and bound the image so every internal call reaches its direct
target without a linker veneer. -/

def checkHeapX64 (p : Perceus.HeapProgram) (code : ByteArray) (w : X64ModWitness) : Bool :=
  checkModuleWf p.ir && w.funcs.size == p.ir.funcs.size && code.size < 2147483648 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin false fw.alloc) &&
     (List.range p.ir.funcs.size).all (fun i =>
      checkAllocNonAliasing p.ir.funcs[i]! w.funcs[i]!.alloc 9 12) &&
      checkLayout (layoutHeapX64 p w) code w.observeTable)

def checkHeapArm64 (p : Perceus.HeapProgram) (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  checkModuleWf p.ir && w.funcs.size == p.ir.funcs.size && code.size < 134217728 &&
    code.size % 4 == 0 && w.observeTable.toList.all (fun oe =>
      oe.nativeOff.toNat ≤ code.size && oe.nativeOff.toNat % 4 == 0) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin true fw.alloc) &&
     (List.range p.ir.funcs.size).all (fun i =>
      checkAllocNonAliasing p.ir.funcs[i]! w.funcs[i]!.alloc 16 16) &&
      checkLayout (layoutHeapArm64 p w) code w.observeTable)

theorem checkHeapX64_sound {p code w} (h : checkHeapX64 p code w = true) :
    checkModuleWf p.ir = true ∧ w.funcs.size = p.ir.funcs.size ∧
    (∀ i, i < p.ir.funcs.size →
      checkAllocNonAliasing p.ir.funcs[i]! w.funcs[i]!.alloc 9 12 = true) ∧
    NativePartition (layoutHeapX64 p w) code w.observeTable := by
  simp only [checkHeapX64, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, fun i hi => List.all_eq_true.mp h.2.1.2 i (List.mem_range.mpr hi),
    checkLayout_sound h.2.2⟩

theorem checkHeapArm64_sound {p code w} (h : checkHeapArm64 p code w = true) :
    checkModuleWf p.ir = true ∧ w.funcs.size = p.ir.funcs.size ∧
    code.size % 4 = 0 ∧
    (∀ i, i < p.ir.funcs.size →
      checkAllocNonAliasing p.ir.funcs[i]! w.funcs[i]!.alloc 16 16 = true) ∧
    NativePartition (layoutHeapArm64 p w) code w.observeTable := by
  simp only [checkHeapArm64, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.2,
    fun i hi => List.all_eq_true.mp h.2.1.2 i (List.mem_range.mpr hi), checkLayout_sound h.2.2⟩

theorem checked_pins_x64 {p code w} (h : checkHeapX64 p code w = true) :
    ∀ fw ∈ w.funcs.toList, Core.preservesPin false fw.alloc = true := by
  simp only [checkHeapX64, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2.1.1

theorem checked_pins_arm64 {p code w} (h : checkHeapArm64 p code w = true) :
    ∀ fw ∈ w.funcs.toList, Core.preservesPin true fw.alloc = true := by
  simp only [checkHeapArm64, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2.1.1

/-! ## Shared native replay -/

private def checkPlans (ir : SinterModule) (cache : ModuleReplay ir)
    (plan : Nat → AllocPlan) (ng nv : Nat) : Bool :=
  (List.range ir.funcs.size).all fun i =>
    let fn := ir.funcs[i]!
    checkStorage fn (plan i) ng nv (cache.fetch i fn)

private theorem checkPlans_eq (ir : SinterModule) (cache : ModuleReplay ir)
    (plan : Nat → AllocPlan) (ng nv : Nat) :
    checkPlans ir cache plan ng nv = (List.range ir.funcs.size).all fun i =>
      checkAllocNonAliasing ir.funcs[i]! (plan i) ng nv := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkPlans, List.all_eq_true, List.mem_range, checkAllocNonAliasing]
  have h (i : Nat) (hi : i < ir.funcs.size) :
      cache.fetch i ir.funcs[i]! = replayData ir.funcs[i]! :=
    cache.fetch_eq (by rw [getElem?_pos ir.funcs i hi, getElem!_pos ir.funcs i hi])
  constructor <;> intro ok i hi <;> simpa only [h i hi] using ok i hi

private theorem cachedX64_eq (ir : SinterModule) (cache : ModuleReplay ir)
    (heap : Bool) (w : X64ModWitness) :
    stepX64Cached (offsetsX64 heap ir w) cache.fetch heap ir w = stepX64With heap ir w := by
  unfold stepX64With stepX64Cached
  simp only [withReplay_eq]

def checkNativeModuleX64Prepared (ir : SinterModule) (c : ModuleReplay ir) (_wf : checkModuleWf ir = true)
    (code : ByteArray) (w : X64ModWitness) : Bool :=
  w.funcs.size == ir.funcs.size &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
    (checkPlans ir c (fun i => w.funcs[i]!.alloc) 10 12 &&
      checkLayout ((List.range ir.funcs.size).foldlM
        (stepX64Cached (offsetsX64 false ir w) c.fetch false ir w) {}) code w.observeTable)

theorem checkNativeModuleX64Prepared_eq (ir : SinterModule) (c : ModuleReplay ir) (wf : checkModuleWf ir = true)
    (code : ByteArray) (w : X64ModWitness) :
    checkNativeModuleX64Prepared ir c wf code w = checkNativeModuleX64 ir code w := by
  unfold checkNativeModuleX64Prepared checkNativeModuleX64
  rw [checkPlans_eq, cachedX64_eq, wf, Bool.true_and]
  rfl

private def checkNativeModuleX64Fast (ir : SinterModule) (code : ByteArray) (w : X64ModWitness) : Bool :=
  let c := prepareReplay ir
  if h : c.wf then checkNativeModuleX64Prepared ir c (c.wf_eq.symm.trans h) code w else false

private theorem checkNativeModuleX64_fast : @checkNativeModuleX64 = @checkNativeModuleX64Fast := by
  funext ir code w
  unfold checkNativeModuleX64Fast
  dsimp only
  split
  · exact (checkNativeModuleX64Prepared_eq ..).symm
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf ir = false := by simpa using h
    simp [checkNativeModuleX64, hw]

def checkHeapX64Prepared (p : Perceus.HeapProgram) (c : ModuleReplay p.ir) (_wf : checkModuleWf p.ir = true)
    (code : ByteArray) (w : X64ModWitness) : Bool :=
  w.funcs.size == p.ir.funcs.size && code.size < 2147483648 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin false fw.alloc) &&
     checkPlans p.ir c (fun i => w.funcs[i]!.alloc) 9 12 &&
      checkLayout ((List.range p.ir.funcs.size).foldlM
        (stepX64Cached (offsetsX64 true p.ir w) c.fetch true p.ir w) {}) code w.observeTable)

theorem checkHeapX64Prepared_eq (p : Perceus.HeapProgram) (c : ModuleReplay p.ir) (wf : checkModuleWf p.ir = true)
    (code : ByteArray) (w : X64ModWitness) :
    checkHeapX64Prepared p c wf code w = checkHeapX64 p code w := by
  unfold checkHeapX64Prepared checkHeapX64
  rw [checkPlans_eq, cachedX64_eq, wf, Bool.true_and]
  rfl

private def checkHeapX64Fast (p : Perceus.HeapProgram) (code : ByteArray) (w : X64ModWitness) : Bool :=
  let c := prepareReplay p.ir
  if h : c.wf then checkHeapX64Prepared p c (c.wf_eq.symm.trans h) code w else false

private theorem checkHeapX64_fast : @checkHeapX64 = @checkHeapX64Fast := by
  funext p code w
  unfold checkHeapX64Fast
  dsimp only
  split
  · exact (checkHeapX64Prepared_eq ..).symm
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf p.ir = false := by simpa using h
    simp [checkHeapX64, hw]

private theorem cachedArm64_eq (ir : SinterModule) (cache : ModuleReplay ir)
    (heap : Bool) (w : Arm64ModWitness) :
    stepArm64Cached (offsetsArm64 heap ir w) cache.fetch heap ir w = stepArm64With heap ir w := by
  unfold stepArm64With stepArm64Cached
  simp only [withReplay_eq]

def checkNativeModuleArm64Prepared (ir : SinterModule) (c : ModuleReplay ir) (_wf : checkModuleWf ir = true)
    (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  w.funcs.size == ir.funcs.size && code.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size && oe.nativeOff.toNat % 4 == 0) &&
    (checkPlans ir c (fun i => w.funcs[i]!.alloc) 16 16 &&
      checkLayout ((List.range ir.funcs.size).foldlM
        (stepArm64Cached (offsetsArm64 false ir w) c.fetch false ir w) {}) code w.observeTable)

theorem checkNativeModuleArm64Prepared_eq (ir : SinterModule) (c : ModuleReplay ir) (wf : checkModuleWf ir = true)
    (code : ByteArray) (w : Arm64ModWitness) :
    checkNativeModuleArm64Prepared ir c wf code w = checkNativeModuleArm64 ir code w := by
  unfold checkNativeModuleArm64Prepared checkNativeModuleArm64
  rw [checkPlans_eq, cachedArm64_eq, wf, Bool.true_and]
  rfl

private def checkNativeModuleArm64Fast (ir : SinterModule) (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  let c := prepareReplay ir
  if h : c.wf then checkNativeModuleArm64Prepared ir c (c.wf_eq.symm.trans h) code w else false

private theorem checkNativeModuleArm64_fast : @checkNativeModuleArm64 = @checkNativeModuleArm64Fast := by
  funext ir code w
  unfold checkNativeModuleArm64Fast
  dsimp only
  split
  · exact (checkNativeModuleArm64Prepared_eq ..).symm
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf ir = false := by simpa using h
    simp [checkNativeModuleArm64, hw]

def checkHeapArm64Prepared (p : Perceus.HeapProgram) (c : ModuleReplay p.ir) (_wf : checkModuleWf p.ir = true)
    (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  w.funcs.size == p.ir.funcs.size && code.size < 134217728 && code.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size && oe.nativeOff.toNat % 4 == 0) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin true fw.alloc) &&
     checkPlans p.ir c (fun i => w.funcs[i]!.alloc) 16 16 &&
      checkLayout ((List.range p.ir.funcs.size).foldlM
        (stepArm64Cached (offsetsArm64 true p.ir w) c.fetch true p.ir w) {}) code w.observeTable)

theorem checkHeapArm64Prepared_eq (p : Perceus.HeapProgram) (c : ModuleReplay p.ir) (wf : checkModuleWf p.ir = true)
    (code : ByteArray) (w : Arm64ModWitness) :
    checkHeapArm64Prepared p c wf code w = checkHeapArm64 p code w := by
  unfold checkHeapArm64Prepared checkHeapArm64
  rw [checkPlans_eq, cachedArm64_eq, wf, Bool.true_and]
  rfl

private def checkHeapArm64Fast (p : Perceus.HeapProgram) (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  let c := prepareReplay p.ir
  if h : c.wf then checkHeapArm64Prepared p c (c.wf_eq.symm.trans h) code w else false

private theorem checkHeapArm64_fast : @checkHeapArm64 = @checkHeapArm64Fast := by
  funext p code w
  unfold checkHeapArm64Fast
  dsimp only
  split
  · exact (checkHeapArm64Prepared_eq ..).symm
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf p.ir = false := by simpa using h
    simp [checkHeapArm64, hw]

/-! ## Independent native replay and ordered publication -/

namespace Replay
open Sinter.Core.ParallelScc

abbrev Row := Nat → Option Piece

abbrev Rows (n : Nat) (row : Row) :=
  {xs : List (Option Piece) // xs = (List.range n).map row}

def collect (workers n : Nat) (row : Row) : Rows n row :=
  ⟨taskMap workers row (List.range n),taskMap_eq ..⟩

def guarded (ok : Nat → Bool) (render : Row) : Row :=
  fun i => if ok i then render i else none

private theorem joined (heap : Bool) (ok : Nat → Bool) (render : Row)
    (step : NativeLayout → Nat → Option NativeLayout)
    (same : ∀ l i, publish heap l (render i) = step l i)
    (xs : List Nat) (l : NativeLayout) :
    ((xs.map (guarded ok render)).foldlM (publish heap) l) =
      if xs.all ok then xs.foldlM step l else none := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldlM_cons,List.all_cons,List.foldlM_cons]
    unfold guarded at *
    cases h : ok x with
    | false => rfl
    | true =>
      simp only [ite_true,Bool.true_and,same]
      cases step l x with
      | none => simp
      | some t => exact ih t

def verify (heap : Bool) (n : Nat) (code : ByteArray) (table : Array ObserveEntry)
    (row : Row) (eval : Rows n row) : Bool :=
  checkLayout (assemble heap eval.val) code table

private theorem verify_eq (heap : Bool) (n : Nat) (code : ByteArray)
    (table : Array ObserveEntry) (ok : Nat → Bool) (render : Row)
    (step : NativeLayout → Nat → Option NativeLayout)
    (same : ∀ l i, publish heap l (render i) = step l i)
    (eval : Rows n (guarded ok render)) :
    verify heap n code table (guarded ok render) eval =
      ((List.range n).all ok && checkLayout ((List.range n).foldlM step {}) code table) := by
  rw [verify,eval.property,assemble_eq,joined heap ok render step same]
  cases (List.range n).all ok <;> rfl


def renderX64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (os : Array Nat) (w : X64ModWitness) (i : Nat) : Option Piece := do
  let fn ← m.funcs[i]?
  let fw ← w.funcs[i]?
  let part ← stepX64Cached os c.fetch heap m w {cursor := fw.entryOff} i
  return ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩

private theorem renderX64_eq (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (os : Array Nat) (w : X64ModWitness) (l : NativeLayout) (i : Nat) :
    publish heap l (renderX64 m c heap os w i) = stepX64Cached os c.fetch heap m w l i := by
  unfold publish renderX64
  cases hf : m.funcs[i]? with
  | none => simp only [stepX64Cached,withReplay,hf,Option.bind_eq_bind,Option.bind_none]
  | some fn =>
    cases hw : w.funcs[i]? with
    | none => simp only [stepX64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some,
        Option.bind_none]
    | some fw =>
      simp only [stepX64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some]
      cases (guard (fw.shortFlags.size == fn.blocks.size) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some,Option.bind_assoc,Option.pure_def]
        exact place_eq heap fn _ l _

def rowsX64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool) (w : X64ModWitness) : Row :=
  guarded (fun i =>
    let fn := m.funcs[i]!
    checkStorage fn w.funcs[i]!.alloc (if heap then 9 else 10) 12 (c.fetch i fn))
    (renderX64 m c heap (offsetsX64 heap m w) w)

theorem rowsX64_eq (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (code : ByteArray) (w : X64ModWitness)
    (xs : Rows m.funcs.size (rowsX64 m c heap w)) :
    verify heap m.funcs.size code w.observeTable (rowsX64 m c heap w) xs =
      (checkPlans m c (fun i => w.funcs[i]!.alloc) (if heap then 9 else 10) 12 &&
       checkLayout ((List.range m.funcs.size).foldlM
         (stepX64Cached (offsetsX64 heap m w) c.fetch heap m w) {}) code w.observeTable) :=
  verify_eq _ _ _ _ _ _ _ (renderX64_eq m c heap _ w) xs

def renderArm64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (os : Array Nat) (w : Arm64ModWitness) (i : Nat) : Option Piece := do
  let fn ← m.funcs[i]?
  let fw ← w.funcs[i]?
  let part ← stepArm64Cached os c.fetch heap m w {cursor := fw.entryOff} i
  return ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩

private theorem renderArm64_eq (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (os : Array Nat) (w : Arm64ModWitness) (l : NativeLayout) (i : Nat) :
    publish heap l (renderArm64 m c heap os w i) = stepArm64Cached os c.fetch heap m w l i := by
  unfold publish renderArm64
  cases hf : m.funcs[i]? with
  | none => simp only [stepArm64Cached,withReplay,hf,Option.bind_eq_bind,Option.bind_none]
  | some fn =>
    cases hw : w.funcs[i]? with
    | none => simp only [stepArm64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some,
        Option.bind_none]
    | some fw =>
      simp only [stepArm64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some]
      cases (guard (Arm64.entryValid fw.alloc (entryFormals fn)) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some,Option.bind_assoc,Option.pure_def]
        exact place_eq heap fn _ l _

def rowsArm64 (m : SinterModule) (c : ModuleReplay m) (heap : Bool) (w : Arm64ModWitness) : Row :=
  guarded (fun i =>
    let fn := m.funcs[i]!
    checkStorage fn w.funcs[i]!.alloc 16 16 (c.fetch i fn))
    (renderArm64 m c heap (offsetsArm64 heap m w) w)

theorem rowsArm64_eq (m : SinterModule) (c : ModuleReplay m) (heap : Bool)
    (code : ByteArray) (w : Arm64ModWitness)
    (xs : Rows m.funcs.size (rowsArm64 m c heap w)) :
    verify heap m.funcs.size code w.observeTable (rowsArm64 m c heap w) xs =
      (checkPlans m c (fun i => w.funcs[i]!.alloc) 16 16 &&
       checkLayout ((List.range m.funcs.size).foldlM
         (stepArm64Cached (offsetsArm64 heap m w) c.fetch heap m w) {}) code w.observeTable) :=
  verify_eq _ _ _ _ _ _ _ (renderArm64_eq m c heap _ w) xs

end Replay

def checkNativeModuleX64Rows (m : SinterModule) (c : ModuleReplay m)
    (_wf : checkModuleWf m = true) (code : ByteArray) (w : X64ModWitness)
    (rows : Unit → Replay.Rows m.funcs.size (Replay.rowsX64 m c false w)) : Bool :=
  w.funcs.size == m.funcs.size &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
    Replay.verify false m.funcs.size code w.observeTable (Replay.rowsX64 m c false w) (rows ())

theorem checkNativeModuleX64Rows_eq (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : X64ModWitness)
    (rows : Unit → Replay.Rows m.funcs.size (Replay.rowsX64 m c false w)) :
    checkNativeModuleX64Rows m c wf code w rows = checkNativeModuleX64 m code w := by
  rw [← checkNativeModuleX64Prepared_eq m c wf,checkNativeModuleX64Rows,Replay.rowsX64_eq]
  rfl

def checkNativeModuleX64PreparedParallel (workers : Nat) (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : X64ModWitness) : Bool :=
  checkNativeModuleX64Rows m c wf code w fun _ => Replay.collect workers _ _

theorem checkNativeModuleX64PreparedParallel_eq (workers : Nat) (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : X64ModWitness) :
    checkNativeModuleX64PreparedParallel workers m c wf code w = checkNativeModuleX64 m code w :=
  checkNativeModuleX64Rows_eq ..

def checkNativeModuleX64Parallel (workers : Nat) (m : SinterModule)
    (code : ByteArray) (w : X64ModWitness) : Bool :=
  let c := prepareReplay m
  if h : c.wf then checkNativeModuleX64PreparedParallel workers m c (c.wf_eq.symm.trans h) code w
  else false

theorem checkNativeModuleX64Parallel_eq (workers : Nat) (m : SinterModule)
    (code : ByteArray) (w : X64ModWitness) :
    checkNativeModuleX64Parallel workers m code w = checkNativeModuleX64 m code w := by
  unfold checkNativeModuleX64Parallel
  dsimp only
  split
  · exact checkNativeModuleX64PreparedParallel_eq ..
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf m = false := by simpa using h
    simp [checkNativeModuleX64, hw]

def checkHeapX64Rows (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (_wf : checkModuleWf p.ir = true) (code : ByteArray) (w : X64ModWitness)
    (rows : Unit → Replay.Rows p.ir.funcs.size (Replay.rowsX64 p.ir c true w)) : Bool :=
  w.funcs.size == p.ir.funcs.size && code.size < 2147483648 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin false fw.alloc) &&
     Replay.verify true p.ir.funcs.size code w.observeTable (Replay.rowsX64 p.ir c true w) (rows ()))

theorem checkHeapX64Rows_eq (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : X64ModWitness)
    (rows : Unit → Replay.Rows p.ir.funcs.size (Replay.rowsX64 p.ir c true w)) :
    checkHeapX64Rows p c wf code w rows = checkHeapX64 p code w := by
  rw [← checkHeapX64Prepared_eq p c wf,checkHeapX64Rows,Replay.rowsX64_eq]
  simp only [checkHeapX64Prepared,Bool.and_assoc,ite_true]

def checkHeapX64PreparedParallel (workers : Nat) (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : X64ModWitness) : Bool :=
  checkHeapX64Rows p c wf code w fun _ => Replay.collect workers _ _

theorem checkHeapX64PreparedParallel_eq (workers : Nat) (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : X64ModWitness) :
    checkHeapX64PreparedParallel workers p c wf code w = checkHeapX64 p code w :=
  checkHeapX64Rows_eq ..

def checkNativeModuleArm64Rows (m : SinterModule) (c : ModuleReplay m)
    (_wf : checkModuleWf m = true) (code : ByteArray) (w : Arm64ModWitness)
    (rows : Unit → Replay.Rows m.funcs.size (Replay.rowsArm64 m c false w)) : Bool :=
  w.funcs.size == m.funcs.size && code.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size && oe.nativeOff.toNat % 4 == 0) &&
    Replay.verify false m.funcs.size code w.observeTable (Replay.rowsArm64 m c false w) (rows ())

theorem checkNativeModuleArm64Rows_eq (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : Arm64ModWitness)
    (rows : Unit → Replay.Rows m.funcs.size (Replay.rowsArm64 m c false w)) :
    checkNativeModuleArm64Rows m c wf code w rows = checkNativeModuleArm64 m code w := by
  rw [← checkNativeModuleArm64Prepared_eq m c wf,checkNativeModuleArm64Rows,Replay.rowsArm64_eq]
  rfl

def checkNativeModuleArm64PreparedParallel (workers : Nat) (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  checkNativeModuleArm64Rows m c wf code w fun _ => Replay.collect workers _ _

theorem checkNativeModuleArm64PreparedParallel_eq (workers : Nat) (m : SinterModule) (c : ModuleReplay m)
    (wf : checkModuleWf m = true) (code : ByteArray) (w : Arm64ModWitness) :
    checkNativeModuleArm64PreparedParallel workers m c wf code w = checkNativeModuleArm64 m code w :=
  checkNativeModuleArm64Rows_eq ..

def checkNativeModuleArm64Parallel (workers : Nat) (m : SinterModule)
    (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  let c := prepareReplay m
  if h : c.wf then checkNativeModuleArm64PreparedParallel workers m c (c.wf_eq.symm.trans h) code w
  else false

theorem checkNativeModuleArm64Parallel_eq (workers : Nat) (m : SinterModule)
    (code : ByteArray) (w : Arm64ModWitness) :
    checkNativeModuleArm64Parallel workers m code w = checkNativeModuleArm64 m code w := by
  unfold checkNativeModuleArm64Parallel
  dsimp only
  split
  · exact checkNativeModuleArm64PreparedParallel_eq ..
  · rename_i h
    rw [ModuleReplay.wf_eq] at h
    have hw : checkModuleWf m = false := by simpa using h
    simp [checkNativeModuleArm64, hw]

def checkHeapArm64Rows (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (_wf : checkModuleWf p.ir = true) (code : ByteArray) (w : Arm64ModWitness)
    (rows : Unit → Replay.Rows p.ir.funcs.size (Replay.rowsArm64 p.ir c true w)) : Bool :=
  w.funcs.size == p.ir.funcs.size && code.size < 134217728 && code.size % 4 == 0 &&
    w.observeTable.toList.all (fun oe => oe.nativeOff.toNat ≤ code.size && oe.nativeOff.toNat % 4 == 0) &&
    (w.funcs.toList.all (fun fw => Core.preservesPin true fw.alloc) &&
     Replay.verify true p.ir.funcs.size code w.observeTable (Replay.rowsArm64 p.ir c true w) (rows ()))

theorem checkHeapArm64Rows_eq (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : Arm64ModWitness)
    (rows : Unit → Replay.Rows p.ir.funcs.size (Replay.rowsArm64 p.ir c true w)) :
    checkHeapArm64Rows p c wf code w rows = checkHeapArm64 p code w := by
  rw [← checkHeapArm64Prepared_eq p c wf,checkHeapArm64Rows,Replay.rowsArm64_eq]
  simp only [checkHeapArm64Prepared,Bool.and_assoc]

def checkHeapArm64PreparedParallel (workers : Nat) (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : Arm64ModWitness) : Bool :=
  checkHeapArm64Rows p c wf code w fun _ => Replay.collect workers _ _

theorem checkHeapArm64PreparedParallel_eq (workers : Nat) (p : Perceus.HeapProgram) (c : ModuleReplay p.ir)
    (wf : checkModuleWf p.ir = true) (code : ByteArray) (w : Arm64ModWitness) :
    checkHeapArm64PreparedParallel workers p c wf code w = checkHeapArm64 p code w :=
  checkHeapArm64Rows_eq ..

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

/-! ## 5b. Compositional Decomposition Lemmas for `checkAllocNonAliasing` & `layout*` -/

/-- Exact backward-liveness non-aliasing fold matching `checkAllocNonAliasing` on a single
    basic block with no outgoing CFG successors (e.g. ending in `.ret`). -/
def singleBlockLiveCheck (fn : SinterFunc) (plan : AllocPlan) (slots : List SinterSlot) :
    List VReg × Bool :=
  slots.reverse.foldl (init := ([], true)) fun (after, ok) sl =>
    let defs := slotDefs sl
    let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
    (before, ok && noDupLocs ((joinRegs after defs).map plan.locOf) && noDupLocs (before.map plan.locOf))

theorem singleBlockLiveCheck_cons (fn : SinterFunc) (plan : AllocPlan) (sl : SinterSlot)
    (rest : List SinterSlot) :
    let (after, okRest) := singleBlockLiveCheck fn plan rest
    let defs := slotDefs sl
    let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
    singleBlockLiveCheck fn plan (sl :: rest) =
      (before, okRest && noDupLocs ((joinRegs after defs).map plan.locOf) && noDupLocs (before.map plan.locOf)) := by
  simp [singleBlockLiveCheck, List.reverse_cons, List.foldl_append]

/-- Unpack `checkAllocNonAliasing` on any single-block function ending in `.ret`. -/
theorem checkAllocNonAliasing_singleBlock {fn : SinterFunc} {plan : AllocPlan}
    {maxPhys maxSimd : Nat} {slots : List SinterSlot} {ty : ValTy} {vr tok : VReg}
    (hAlloc : checkAllocNonAliasing fn plan maxPhys maxSimd = true)
    (hBlks : fn.blocks.size = 1)
    (hDec : fn.decodeAllSlots = some slots)
    (hStart : fn.blocks[0]!.startOp = 0)
    (hEnd : fn.blocks[0]!.endOp = fn.numOps)
    (hLen : slots.length = fn.numOps.toNat)
    (hPos : 0 < slots.length)
    (hTerm : slots.getLast? = some (.ret ty vr tok)) :
    plan.locs.size = fn.numRegs.toNat ∧
    plan.numPhysUsed.toNat ≤ maxPhys ∧
    plan.numSimdUsed.toNat ≤ maxSimd ∧
    (∀ r : VReg, match plan.locOf r with
      | .physGpr p => p < plan.numPhysUsed ∧ p.toNat < maxPhys
      | .physSimd p => p < plan.numSimdUsed ∧ p.toNat < maxSimd
      | .spill s => s < plan.numSpills
      | .spill128 s => s < plan.numSpill128
      | .erased => True) ∧
    (∀ r : VReg, r.toNat < fn.numRegs.toNat → plan.locOf r ≠ .erased →
      ∃ rty, regTy? fn r = some rty ∧ rty ≠ .tok ∧ rty ≠ .shapeGuard ∧
        (plan.locOf r).isSimd = (rty == .f32 || rty == .f64 || rty == .v128)) ∧
    (∀ sl ∈ slots, ∀ r ∈ slotUses fn sl,
      ∃ rty, regTy? fn r = some rty ∧
        (rty = .tok ∨ rty = .shapeGuard ∨
          (plan.locOf r ≠ .erased ∧
           (plan.locOf r).isSimd = (rty == .f32 || rty == .f64 || rty == .v128)))) ∧
    (singleBlockLiveCheck fn plan slots).2 = true ∧
    noDupLocs ((joinRegs (singleBlockLiveCheck fn plan slots).1
      ((fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD [])).map plan.locOf) = true := by
  have hSlices : fn.blockSlices = some #[slots] := by
    rw [← SinterFunc.blockSlices_eq_windows]
    unfold SinterFunc.blockSlicesList SinterFunc.slicesList
    rw [hDec]
    simp only [hBlks, List.range_succ, List.range_zero, List.nil_append,
               List.foldlM_cons, List.foldlM_nil]
    have h0 : fn.blocks[0]!.startOp.toNat = 0 := by rw [hStart]; rfl
    have h1 : fn.blocks[0]!.endOp.toNat = slots.length := by rw [hEnd, hLen]
    have h2 : slots.length ≤ fn.numOps.toNat := by omega
    simp [h0, h1, hPos, h2, Nat.sub_zero, List.take_of_length_le]
    rfl
  have hBlkList : fn.blocks.toList = [fn.blocks[0]!] := by
    have hsz : fn.blocks.toList.length = 1 := by simpa using hBlks
    cases hl : fn.blocks.toList with
    | nil => rw [hl] at hsz; cases hsz
    | cons b bs =>
      rw [hl] at hsz
      cases bs with
      | cons _ _ => cases hsz
      | nil =>
        have hb0 : fn.blocks[0]! = b := by
          have hlt : 0 < fn.blocks.size := by omega
          rw [getElem!_pos fn.blocks 0 hlt, ← Array.getElem_toList]
          simp [hl]
        rw [hb0]
  unfold checkAllocNonAliasing checkStorage at hAlloc
  simp only [← regRead_eq, regRead] at hAlloc
  have slices := replaySlices fn
  have slotsEq : (replayData fn).slots = fn.decodeAllSlots := rfl
  simp only [slices, slotsEq] at hAlloc
  simp only [Id.run, pure, Pure.pure] at hAlloc
  by_cases hHeader : (plan.locs.size != fn.numRegs.toNat || plan.numPhysUsed.toNat > maxPhys ||
      plan.numSimdUsed.toNat > maxSimd) = true
  · simp [hHeader] at hAlloc
  simp only [hHeader, Bool.false_eq_true, ↓reduceIte] at hAlloc
  have hSz : plan.locs.size = fn.numRegs.toNat := by
    apply Decidable.byContradiction
    intro hne
    apply hHeader
    simp [bne_iff_ne, hne]
  have hMaxP : plan.numPhysUsed.toNat ≤ maxPhys := by
    apply Decidable.byContradiction
    intro hgt
    apply hHeader
    simp [Nat.lt_of_not_ge hgt]
  have hMaxS : plan.numSimdUsed.toNat ≤ maxSimd := by
    apply Decidable.byContradiction
    intro hgt
    apply hHeader
    simp [Nat.lt_of_not_ge hgt]
  split at hAlloc
  · contradiction
  rename_i hNotBounds
  have hBounds : plan.locs.toList.all (fun
      | .physGpr p => p < plan.numPhysUsed && p.toNat < maxPhys
      | .physSimd p => p < plan.numSimdUsed && p.toNat < maxSimd
      | .spill s => s < plan.numSpills
      | .spill128 s => s < plan.numSpill128
      | .erased => true) = true := by
    cases hb : plan.locs.toList.all _
    · exfalso; exact hNotBounds (by simp [hb])
    · rfl
  rw [hSlices] at hAlloc
  dsimp only at hAlloc
  cases hIns : solveLive
      ((fn.blocks.toList.zip (#[slots] : Array (List SinterSlot)).toList).map fun (b, sls) => flowOf fn b sls)
      (((fn.blocks.toList.zip (#[slots] : Array (List SinterSlot)).toList).map fun (b, sls) => flowOf fn b sls).length + 1)
      (List.replicate ((fn.blocks.toList.zip (#[slots] : Array (List SinterSlot)).toList).map fun (b, sls) => flowOf fn b sls).length []) with
  | none => rw [hIns] at hAlloc; contradiction
  | some ins =>
    rw [hIns] at hAlloc
    dsimp only at hAlloc
    rw [hDec] at hAlloc
    dsimp only at hAlloc
    split at hAlloc
    · contradiction
    rename_i hNotWr
    have hWr : (List.range fn.numRegs.toNat).all (fun i =>
        match fn.regTypes.toList[i.toUInt16.toNat]? with
        | none => false
        | some ty =>
          let l := plan.locs.toList[i.toUInt16.toNat]?.getD .erased
          if l == .erased then true
          else ty != .tok && ty != .shapeGuard &&
            l.isSimd == (ty == .f32 || ty == .f64 || ty == .v128)) = true := by
      cases hw : (List.range fn.numRegs.toNat).all _
      · exfalso; exact hNotWr (by change (!_) = true; rw [hw]; rfl)
      · rfl
    split at hAlloc
    · contradiction
    rename_i hNotSlots
    have hSlotsOk : slots.all (fun sl =>
        (slotUses fn sl).all (fun r =>
          match fn.regTypes.toList[r.toNat]? with
          | none => false
          | some ty => ty == .tok || ty == .shapeGuard ||
              (plan.locs.toList[r.toNat]?.getD .erased != .erased &&
               (plan.locs.toList[r.toNat]?.getD .erased).isSimd ==
                 (ty == .f32 || ty == .f64 || ty == .v128))) &&
        (slotDefs sl).all (fun r =>
          match fn.regTypes.toList[r.toNat]? with
          | none => false
          | some ty =>
            let l := plan.locs.toList[r.toNat]?.getD .erased
            if l == .erased then true
            else ty != .tok && ty != .shapeGuard &&
              l.isSimd == (ty == .f32 || ty == .f64 || ty == .v128))) = true := by
      cases hs : slots.all _
      · exfalso; exact hNotSlots (by change (!_) = true; rw [hs]; rfl)
      · rfl
    split at hAlloc
    · contradiction
    split at hAlloc
    · contradiction
    have hLocFn : (fun r : VReg => plan.locs.toList[r.toNat]?.getD .erased) = plan.locOf := by
      funext r; exact locList_eq_locOf plan r
    have hRegTy : ∀ r : VReg, fn.regTypes.toList[r.toNat]? = regTy? fn r := by
      intro r
      unfold regTy?
      by_cases hr : r.toNat < fn.regTypes.size
      · have hrl : r.toNat < fn.regTypes.toList.length := by simpa using hr
        rw [dite_eq_left hr, List.getElem?_eq_getElem hrl]; rfl
      · have hrl : fn.regTypes.toList.length ≤ r.toNat := by simp; omega
        rw [dite_eq_right hr, List.getElem?_eq_none hrl]
    refine ⟨hSz, hMaxP, hMaxS, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      unfold AllocPlan.locOf
      by_cases hr : r.toNat < plan.locs.size
      · rw [dite_eq_left hr]
        have hmem : plan.locs[r.toNat] ∈ plan.locs.toList := by
          rw [← Array.getElem_toList]
          exact List.getElem_mem (by simpa using hr)
        have hb := List.all_eq_true.mp hBounds _ hmem
        cases hloc : plan.locs[r.toNat] with
        | erased => trivial
        | physGpr p =>
          rw [hloc] at hb; simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
        | physSimd p =>
          rw [hloc] at hb; simpa [Bool.and_eq_true, decide_eq_true_eq] using hb
        | spill s =>
          rw [hloc] at hb; simpa [decide_eq_true_eq] using hb
        | spill128 s =>
          rw [hloc] at hb; simpa [decide_eq_true_eq] using hb
      · rw [dite_eq_right hr]; trivial
    · intro r hr hne
      have h16 : r.toNat.toUInt16 = r := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change r.toNat.toUInt16.toNat = r.toNat
        rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt r.toNat_lt]
      have hw := List.all_eq_true.mp hWr r.toNat (List.mem_range.mpr hr)
      rw [h16, hRegTy, locList_eq_locOf] at hw
      cases hrt : regTy? fn r with
      | none => rw [hrt] at hw; cases hw
      | some rty =>
        rw [hrt] at hw
        have hneB : (plan.locOf r == .erased) = false := beq_eq_false_iff_ne.mpr hne
        simp only [hneB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne,
                   beq_iff_eq] at hw
        exact ⟨rty, rfl, hw.1.1, hw.1.2, hw.2⟩
    · intro sl hsl r hr
      have hs := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hSlotsOk sl hsl)).1
      have hru := List.all_eq_true.mp hs r hr
      rw [hRegTy, locList_eq_locOf] at hru
      cases hrt : regTy? fn r with
      | none => rw [hrt] at hru; cases hru
      | some rty =>
        rw [hrt] at hru
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hru
        rcases hru with (h1 | h2) | h3
        · exact ⟨rty, rfl, Or.inl h1⟩
        · exact ⟨rty, rfl, Or.inr (Or.inl h2)⟩
        · exact ⟨rty, rfl, Or.inr (Or.inr h3)⟩
    · rw [hBlkList] at hAlloc
      simp only [List.zip_cons_cons, List.zip_nil_right,
                 List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true] at hAlloc
      have hSucc : (flowOf fn fn.blocks[0]! slots).succs = [] := by
        simp [flowOf, hTerm]
      have hLO : liveOut ins (flowOf fn fn.blocks[0]! slots) = [] := by
        simp [liveOut, hSucc]
      rw [hLO] at hAlloc
      simp only [flowOf, hLocFn] at hAlloc
      have hFold :
          slots.reverse.foldl (init := ([], true)) (fun (after, ok) sl =>
            let defs := slotDefs sl
            let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
            (before, ok && noDupLocs ((joinRegs after defs).map plan.locOf) && noDupLocs (before.map plan.locOf))) =
          singleBlockLiveCheck fn plan slots := rfl
      rw [hFold] at hAlloc
      exact (Bool.and_eq_true _ _ |>.mp hAlloc).1
    · rw [hBlkList] at hAlloc
      simp only [List.zip_cons_cons, List.zip_nil_right,
                 List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true] at hAlloc
      have hSucc : (flowOf fn fn.blocks[0]! slots).succs = [] := by
        simp [flowOf, hTerm]
      have hLO : liveOut ins (flowOf fn fn.blocks[0]! slots) = [] := by
        simp [liveOut, hSucc]
      rw [hLO] at hAlloc
      simp only [flowOf, hLocFn] at hAlloc
      have hFold :
          slots.reverse.foldl (init := ([], true)) (fun (after, ok) sl =>
            let defs := slotDefs sl
            let before := joinRegs (after.filter fun r => !defs.contains r) (slotUses fn sl)
            (before, ok && noDupLocs ((joinRegs after defs).map plan.locOf) && noDupLocs (before.map plan.locOf))) =
          singleBlockLiveCheck fn plan slots := rfl
      rw [hFold] at hAlloc
      exact (Bool.and_eq_true _ _ |>.mp hAlloc).2

/-- Recursive byte concatenation of body slots under `body` template and alignment `align`,
    matching `layoutFunc`'s inner fold exactly. -/
def emitBodySlotsBytes (body : Nat → SinterSlot → Option (List UInt8)) (align : Nat) :
    Nat → List SinterSlot → Option (List UInt8)
  | _, [] => some []
  | cur, sl :: rest => do
    guard (slotSupportedNative sl)
    let bs ← body cur sl
    guard (bs.length % align == 0)
    let tail ← emitBodySlotsBytes body align (cur + bs.length) rest
    pure (bs ++ tail)

private theorem NativeLayout.bytes_push (l : NativeLayout) (bs : Encoding) :
    (l.push bs).bytes = l.bytes ++ bs.view := by
  exact bs.writes {bytes := l.text}

def bodyView (body : Nat → SinterSlot → Option Encoding) (pc : Nat) (sl : SinterSlot) :=
  (body pc sl).map Encoding.view

private theorem opt_guard_eq_some {p : Bool} {u : Unit}
    (h : (guard (p = true) : Option Unit) = some u) : p = true := by
  cases p
  · simp [guard] at h
  · rfl

private theorem opt_guard_true (p : Bool) (hp : p = true) :
    (guard (p = true) : Option Unit) = some () := by
  rw [hp]; rfl

private theorem layoutFunc_body_step (t : Templates) (bi : Nat) :
    ∀ (sls : List SinterSlot) (cur : NativeLayout) (pc0 : Nat) (out : NativeLayout) (pcEnd : Nat),
      sls.foldlM (init := (cur, pc0)) (fun (l, pc) sl => do
        guard (slotSupportedNative sl)
        let bytes ← t.body l.cursor sl
        guard (bytes.length % t.alignment == 0)
        let next := l.push bytes
        match sl with
        | .observePt id _ =>
          guard (bi < 65536 && l.cursor < 4294967296)
          let (_, _, _, live) ← t.plan.liveAtObs.find? fun (i, b, p, _) =>
            i == id && b.toNat == bi && p.toNat == pc
          let row : ObserveEntry :=
            ⟨id, bi.toUInt16, pc.toUInt32, l.cursor.toUInt32,
              (live.map fun (r, loc) => (r, t.physical loc)).toArray⟩
          pure ({ next with obsRev := row :: l.obsRev }, pc + 1)
        | _ => pure (next, pc + 1)) = some (out, pcEnd) →
      ∃ bodyBytes,
        emitBodySlotsBytes (bodyView t.body) t.alignment cur.cursor sls = some bodyBytes ∧
        out.bytes = cur.bytes ++ bodyBytes ∧
        out.cursor = cur.cursor + bodyBytes.length
  | [], cur, pc0, out, pcEnd, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, by simp, by simp⟩
  | sl :: rest, cur, pc0, out, pcEnd, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨mid, pcMid⟩, ⟨_, hSupG, bs, hB, _, hAlG, hMid⟩, hRest⟩ := h
    have hSup := opt_guard_eq_some hSupG
    have hAl := opt_guard_eq_some hAlG
    have hMidEq : mid.bytes = cur.bytes ++ bs.view ∧ mid.cursor = cur.cursor + bs.length := by
      cases sl with
      | observePt id tok =>
        simp only [Option.bind_eq_some_iff, Option.pure_def,
                   Option.some.injEq, Prod.mk.injEq] at hMid
        obtain ⟨_, _, _, _, rfl, _⟩ := hMid
        exact ⟨NativeLayout.bytes_push cur bs, rfl⟩
      | _ =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hMid
        rcases hMid with ⟨rfl, _⟩
        exact ⟨NativeLayout.bytes_push cur bs, rfl⟩
    obtain ⟨tailBytes, hTailEmit, hOutBytes, hOutCur⟩ :=
      layoutFunc_body_step t bi rest mid pcMid out pcEnd hRest
    refine ⟨bs.view ++ tailBytes, ?_, ?_, ?_⟩
    · unfold emitBodySlotsBytes
      simp only [Option.bind_eq_bind, Option.pure_def, opt_guard_true _ hSup, opt_guard_true _ hAl,
                 bodyView, hB, Option.map_some, Encoding.view_length, ← hMidEq.2, hTailEmit, Option.bind_some]
    · rw [hOutBytes, hMidEq.1, List.append_assoc]
    · rw [hOutCur, hMidEq.2, List.length_append, Encoding.view_length, Nat.add_assoc]

private theorem layoutFunc_blocks_append (fn : SinterFunc) (t : Templates)
    (slices : Array (List SinterSlot)) :
    ∀ (bis : List Nat) (cur : NativeLayout) (first : Nat) (out : NativeLayout) (stop : Nat),
      bis.foldlM (init := (cur, first)) (fun (cur, first) bi => do
        let blk ← fn.blocks[bi]?
        let offset ← t.offsets[bi]?
        guard (offset == cur.cursor && blk.startOp.toNat == sourceStart fn bi)
        let slots ← slices[bi]?
        let term ← slots.getLast?
        let (body, _) ← (slots.take (slots.length - 1)).foldlM
            (init := (cur, blk.startOp.toNat)) fun (l, pc) sl => do
          guard (slotSupportedNative sl)
          let bytes ← t.body l.cursor sl
          guard (bytes.length % t.alignment == 0)
          let next := l.push bytes
          match sl with
          | .observePt id _ =>
            guard (bi < 65536 && l.cursor < 4294967296)
            let (_, _, _, live) ← t.plan.liveAtObs.find? fun (i, b, p, _) =>
              i == id && b.toNat == bi && p.toNat == pc
            let row : ObserveEntry :=
              ⟨id, bi.toUInt16, pc.toUInt32, l.cursor.toUInt32,
                (live.map fun (r, loc) => (r, t.physical loc)).toArray⟩
            pure ({ next with obsRev := row :: l.obsRev }, pc + 1)
          | _ => pure (next, pc + 1)
        guard (slotSupportedNative term)
        let endBytes ← t.term bi body.cursor term
        guard (endBytes.length % t.alignment == 0)
        pure (body.push endBytes, if bi+1 == fn.blocks.size then blk.endOp.toNat else first)) = some (out, stop) →
      ∃ bs, out.bytes = cur.bytes ++ bs ∧ out.cursor = cur.cursor + bs.length
  | [], cur, _, out, _, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    exact ⟨[], by simp, by simp⟩
  | bi :: rest, cur, first, out, stop, h => by
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨mid, nextFirst⟩, ⟨blk, _, off, _, _, _, sls, _, term, _, ⟨bodyLay, pcEnd⟩, hBody, _, _, endBytes, _, _, _, hPush⟩, hRest⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hPush
    rcases hPush with ⟨rfl, _⟩
    obtain ⟨bsRest, hOutBytes, hOutCur⟩ :=
      layoutFunc_blocks_append fn t slices rest (bodyLay.push endBytes) nextFirst out stop hRest
    obtain ⟨bodyBytes, _, hBodyBytes, hBodyCur⟩ :=
      layoutFunc_body_step t bi (sls.take (sls.length - 1)) cur blk.startOp.toNat bodyLay pcEnd hBody
    refine ⟨bodyBytes ++ endBytes.view ++ bsRest, ?_, ?_⟩
    · rw [hOutBytes, NativeLayout.bytes_push, hBodyBytes]
      simp [List.append_assoc]
    · rw [hOutCur]; dsimp [NativeLayout.push]; rw [hBodyCur]
      simp [List.length_append]; omega

private theorem layoutFunc_append (fn : SinterFunc) (t : Templates) (start out : NativeLayout)
    (h : layoutFunc fn t start = some out) :
    start.cursor = t.entry ∧
    ∃ bs, out.bytes = start.bytes ++ bs ∧ out.cursor = start.cursor + bs.length := by
  unfold layoutFunc at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hG, slices, _, ⟨mid, stop⟩, hFold, _, _, hOut⟩ := h
  simp only [Option.pure_def, Option.some.injEq] at hOut
  subst hOut
  have hG' := opt_guard_eq_some hG
  simp only [Bool.and_eq_true, beq_iff_eq] at hG'
  obtain ⟨bsBlk, hMidBytes, hMidCur⟩ :=
    layoutFunc_blocks_append fn t slices (t.order.visit fn.blocks.size) (start.push t.prologue) 0 mid stop hFold
  refine ⟨hG'.1.1.1, t.prologue.view ++ bsBlk, ?_, ?_⟩
  · rw [hMidBytes, NativeLayout.bytes_push, List.append_assoc]
  · rw [hMidCur]; dsimp [NativeLayout.push]; rw [List.length_append, Encoding.view_length, Nat.add_assoc]

private theorem layoutFunc_singleBlock (fn : SinterFunc) (t : Templates) (start out : NativeLayout)
    (bodySlots : List SinterSlot) (term : SinterSlot)
    (h : layoutFunc fn t start = some out)
    (hBlks : fn.blocks.size = 1)
    (hDec : fn.decodeAllSlots = some (bodySlots ++ [term]))
    (hStart : fn.blocks[0]!.startOp = 0)
    (hEnd : fn.blocks[0]!.endOp = fn.numOps)
    (hLen : bodySlots.length + 1 = fn.numOps.toNat) :
    start.cursor = t.entry ∧
    t.entry % t.alignment = 0 ∧
    t.prologue.length % t.alignment = 0 ∧
    ∃ bodyBytes termBytes,
      emitBodySlotsBytes (bodyView t.body) t.alignment (t.entry + t.prologue.length) bodySlots = some bodyBytes ∧
      slotSupportedNative term = true ∧
      t.term 0 (t.entry + t.prologue.length + bodyBytes.length) term = some termBytes ∧
      termBytes.length % t.alignment = 0 ∧
      out.bytes = start.bytes ++ t.prologue.view ++ bodyBytes ++ termBytes.view ∧
      out.cursor = start.cursor + t.prologue.length + bodyBytes.length + termBytes.length := by
  have hSlices : fn.blockSlices = some #[bodySlots ++ [term]] := by
    rw [← SinterFunc.blockSlices_eq_windows]
    unfold SinterFunc.blockSlicesList SinterFunc.slicesList
    rw [hDec]
    simp only [hBlks, List.range_succ, List.range_zero, List.nil_append,
               List.foldlM_cons, List.foldlM_nil]
    have h0 : fn.blocks[0]!.startOp.toNat = 0 := by rw [hStart]; rfl
    have h1 : fn.blocks[0]!.endOp.toNat = bodySlots.length + 1 := by rw [hEnd, hLen]
    have hPos : 0 < bodySlots.length + 1 := by omega
    have h2 : bodySlots.length + 1 ≤ fn.numOps.toNat := by omega
    have hLenAll : (bodySlots ++ [term]).length = bodySlots.length + 1 := by simp
    simp [h0, h1, hPos, h2, Nat.sub_zero, List.take_of_length_le (by rw [hLenAll]; exact Nat.le_refl _)]
    rfl
  unfold layoutFunc at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hG, slices, hSl, ⟨mid, stop⟩, hFold, _, _, hOut⟩ := h
  simp only [Option.pure_def, Option.some.injEq] at hOut
  subst hOut
  have hG' := opt_guard_eq_some hG
  simp only [Bool.and_eq_true, beq_iff_eq] at hG'
  obtain ⟨⟨⟨hCurEq, hEntAl⟩, hProAl⟩, _⟩ := hG'
  rw [hSlices] at hSl
  cases hSl
  rw [hBlks, Opt.CodeLayout.Plan.visit, ite_eq_left (Or.inl (Nat.le_refl 1))] at hFold
  simp only [List.range_succ, List.range_zero, List.nil_append,
             List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind,
             Option.bind_eq_some_iff, Option.pure_def] at hFold
  obtain ⟨⟨mid', stop'⟩, ⟨blk, hBlk, _, _, _, _, sls, hSls, term', hLast, ⟨bodyLay, pcEnd⟩, hBody, _, hSupG, termBytes, hTerm, _, hTermAlG, hPush⟩, hEq⟩ := hFold
  simp only [Option.some.injEq, Prod.mk.injEq] at hPush hEq
  rcases hEq with ⟨rfl, rfl⟩
  rcases hPush with ⟨rfl, _⟩
  have hSlsEq : sls = bodySlots ++ [term] := by simpa using hSls.symm
  subst sls
  have hTermEq : term' = term := by simpa using hLast.symm
  subst term'
  have hTake : (bodySlots ++ [term]).take ((bodySlots ++ [term]).length - 1) = bodySlots := by simp
  rw [hTake] at hBody
  obtain ⟨bodyBytes, hEmitBody, hBodyBytes, hBodyCur⟩ :=
    layoutFunc_body_step t 0 bodySlots (start.push t.prologue) blk.startOp.toNat bodyLay pcEnd hBody
  have hStartProCur : (start.push t.prologue).cursor = t.entry + t.prologue.length := by
    dsimp [NativeLayout.push]; rw [hCurEq]
  rw [hStartProCur] at hEmitBody hBodyCur
  rw [hBodyCur] at hTerm
  refine ⟨hCurEq, hEntAl, hProAl, bodyBytes, termBytes, hEmitBody, opt_guard_eq_some hSupG,
    hTerm, beq_iff_eq.mp (opt_guard_eq_some hTermAlG), ?_, ?_⟩
  · rw [NativeLayout.bytes_push, hBodyBytes, NativeLayout.bytes_push, List.append_assoc]
  · dsimp [NativeLayout.push]; rw [hBodyCur, hCurEq]

private theorem foldlM_layout_split (step : NativeLayout → Nat → Option NativeLayout)
    (hStep : ∀ l i l', step l i = some l' → ∃ bs, l'.bytes = l.bytes ++ bs ∧ l'.cursor = l.cursor + bs.length) :
    ∀ (xs : List Nat) (l0 out : NativeLayout),
      l0.bytes.length = l0.cursor →
      xs.foldlM step l0 = some out →
      (∃ bs, out.bytes = l0.bytes ++ bs ∧ out.cursor = l0.cursor + bs.length) ∧
      (∀ i ∈ xs, ∃ lPre lPost post,
        lPre.bytes.length = lPre.cursor ∧
        step lPre i = some lPost ∧
        out.bytes = lPre.bytes ++ (lPost.bytes.drop lPre.bytes.length) ++ post) := by
  intro xs
  induction xs with
  | nil =>
    intro l0 out _ h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨⟨[], by simp, by simp⟩, fun _ hi => nomatch hi⟩
  | cons x rest ih =>
    intro l0 out hEq0 h
    rw [List.foldlM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨l1, hx, hrest⟩ := h
    obtain ⟨bs1, hL1Bytes, hL1Cur⟩ := hStep l0 x l1 hx
    have hEq1 : l1.bytes.length = l1.cursor := by
      rw [hL1Bytes, hL1Cur, List.length_append, hEq0]
    obtain ⟨⟨bsRest, hOutBytes, hOutCur⟩, hMem⟩ := ih l1 out hEq1 hrest
    refine ⟨⟨bs1 ++ bsRest, by rw [hOutBytes, hL1Bytes, List.append_assoc],
             by rw [hOutCur, hL1Cur, List.length_append, Nat.add_assoc]⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hiRest
    · refine ⟨l0, l1, bsRest, hEq0, hx, ?_⟩
      rw [hOutBytes, hL1Bytes, List.drop_left]
    · exact hMem i hiRest

/-- Extract the exact byte slice of a single-block entry function from `checkNativeModuleX64`. -/
theorem layoutX64_singleBlock_slice {ir : SinterModule} {code : ByteArray} {w : X64ModWitness}
    {fi : Nat} (hfi : fi < ir.funcs.size)
    {bodySlots : List SinterSlot} {term : SinterSlot}
    (hcert : checkNativeModuleX64 ir code w = true)
    (hBlks : ir.funcs[fi].blocks.size = 1)
    (hDec : ir.funcs[fi].decodeAllSlots = some (bodySlots ++ [term]))
    (hStart : ir.funcs[fi].blocks[0]!.startOp = 0)
    (hEnd : ir.funcs[fi].blocks[0]!.endOp = ir.funcs[fi].numOps)
    (hLen : bodySlots.length + 1 = ir.funcs[fi].numOps.toNat) :
    let fn := ir.funcs[fi]
    let fw := w.funcs[fi]!
    let offsets := (w.funcs.toList.map (·.entryOff)).toArray
    ∃ pre bodyBytes termBytes post s1 s2,
      pre.length = fw.entryOff ∧
      emitBodySlotsBytes (bodyView (X64.emitBodySlot? fn fw.alloc offsets)) 1
        (fw.entryOff + (X64.emitPrologue fn fw.alloc).length) bodySlots = some bodyBytes ∧
      slotSupportedNative term = true ∧
      (X64.emitTermSlot? fn fw.alloc offsets fw.blkOffs
        (fw.entryOff + (X64.emitPrologue fn fw.alloc).length + bodyBytes.length) s1 s2 term).map Encoding.view = some termBytes ∧
      code.data.toList = pre ++ (X64.emitPrologue fn fw.alloc).view ++ bodyBytes ++ termBytes ++ post := by
  obtain ⟨_, hSz, _, _, _⟩ := checkNativeModuleX64_sound ir code w hcert
  obtain ⟨l, hLay, hCodeBytes, _, _⟩ := checkNativeModuleX64_partition hcert
  unfold layoutX64 layoutX64Step stepX64With stepX64Cached offsetsX64 withReplay at hLay
  simp only [replaySlices,replayTermX64_eq] at hLay
  simp only [Bool.false_eq_true, ↓reduceIte] at hLay
  let offsets := (w.funcs.toList.map (·.entryOff)).toArray
  let step : NativeLayout → Nat → Option NativeLayout := fun l i => do
    let fn ← ir.funcs[i]?
    let fw ← w.funcs[i]?
    let a := fw.alloc
    let data := replayData fn
    let order := Opt.CodeLayout.placement fn data.flow data.points
      (Opt.CodeLayout.slowCalls ir (Opt.CodeLayout.deps fn.blockSlices))
    let info := placedInfo fn order (X64.flow fn a false)
    guard (fw.shortFlags.size == fn.blocks.size)
    layoutFunc fn {
      order, plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 1
      prologue := X64.emitPrologue fn a, body := X64.bodyTemplate false (callLiveTable fn) fn a offsets info
      term := fun bi off sl => do
        let (s1, s2) ← fw.shortFlags[bi]?
        guard (shortValidX64 fn fw info bi off s1 s2 sl)
        X64.emitTermSlot? fn a offsets fw.blkOffs off s1 s2 sl bi info false
      physical := fun
        | .physGpr p => .gpr (X64.physGprOf p)
        | .physSimd p => .simd (X64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (X64.spillDisp s))
        | .spill128 s => .stackSlot (Int32.ofInt (X64.spill128Disp a.numSpills s))
        | .erased => .constVal 0 } l
  have hStepApp : ∀ l0 i l1, step l0 i = some l1 →
      ∃ bs, l1.bytes = l0.bytes ++ bs ∧ l1.cursor = l0.cursor + bs.length := by
    intro l0 i l1 hs
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨fni, _, fwi, _, _, _, hLf⟩ := hs
    exact (layoutFunc_append fni _ l0 l1 hLf).2
  have hSplit := (foldlM_layout_split step hStepApp (List.range ir.funcs.size) {} l rfl hLay).2
    fi (List.mem_range.mpr hfi)
  obtain ⟨lPre, lPost, post, hPreLen0, hStepFi, hOutBytes⟩ := hSplit
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStepFi
  obtain ⟨fn', hFn', fw', hFw', _, _, hLf⟩ := hStepFi
  have hFnEq : fn' = ir.funcs[fi] := Option.some.inj (hFn'.symm.trans (getElem?_pos ir.funcs fi hfi))
  subst hFnEq
  have hFwLt : fi < w.funcs.size := by omega
  have hFwEq : fw' = w.funcs[fi]! := Option.some.inj
    (hFw'.symm.trans ((getElem?_pos w.funcs fi hFwLt).trans (congrArg some (getElem!_pos w.funcs fi hFwLt).symm)))
  subst hFwEq
  obtain ⟨hCurEq, _, _, bodyBytes, termBytes, hEmitBody, hSupTerm, hTermOpt, _, hPostBytes, _⟩ :=
    layoutFunc_singleBlock ir.funcs[fi] _ lPre lPost bodySlots term hLf hBlks hDec hStart hEnd hLen
  dsimp only at hCurEq hEmitBody hTermOpt hPostBytes
  simp only [X64.bodyTemplate, X64.bodyWithFrame, X64.flow, branchInfo, placedInfo, hBlks, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hEmitBody hTermOpt
  simp only [Option.bind_eq_some_iff] at hTermOpt
  obtain ⟨⟨s1, s2⟩, _, _, _, hTermSome⟩ := hTermOpt
  refine ⟨lPre.bytes, bodyBytes, termBytes.view, post, s1, s2, ?_, hEmitBody, hSupTerm, congrArg (Option.map Encoding.view) hTermSome, ?_⟩
  · rw [hPreLen0, hCurEq]
  · rw [hCodeBytes, hOutBytes, hPostBytes]
    have hDrop : (lPre.bytes ++ (X64.emitPrologue ir.funcs[fi] w.funcs[fi]!.alloc).view ++ bodyBytes ++ termBytes.view).drop lPre.bytes.length =
        (X64.emitPrologue ir.funcs[fi] w.funcs[fi]!.alloc).view ++ bodyBytes ++ termBytes.view := by
      simp only [List.append_assoc, List.drop_left]
    rw [hDrop]
    simp [List.append_assoc]

/-- Extract the exact 4-byte-aligned byte slice of a single-block entry function from `checkNativeModuleArm64`. -/
theorem layoutArm64_singleBlock_slice {ir : SinterModule} {code : ByteArray} {w : Arm64ModWitness}
    {fi : Nat} (hfi : fi < ir.funcs.size)
    {bodySlots : List SinterSlot} {term : SinterSlot}
    (hcert : checkNativeModuleArm64 ir code w = true)
    (hBlks : ir.funcs[fi].blocks.size = 1)
    (hDec : ir.funcs[fi].decodeAllSlots = some (bodySlots ++ [term]))
    (hStart : ir.funcs[fi].blocks[0]!.startOp = 0)
    (hEnd : ir.funcs[fi].blocks[0]!.endOp = ir.funcs[fi].numOps)
    (hLen : bodySlots.length + 1 = ir.funcs[fi].numOps.toNat) :
    let fn := ir.funcs[fi]
    let fw := w.funcs[fi]!
    let offsets := (w.funcs.toList.map (·.entryOff)).toArray
    ∃ pre bodyBytes termBytes post,
      pre.length = fw.entryOff ∧
      fw.entryOff % 4 = 0 ∧
      (Arm64.emitPrologue fn fw.alloc).length % 4 = 0 ∧
      emitBodySlotsBytes (bodyView (Arm64.emitBodySlot? fn fw.alloc offsets)) 4
        (fw.entryOff + (Arm64.emitPrologue fn fw.alloc).length) bodySlots = some bodyBytes ∧
      slotSupportedNative term = true ∧
      (Arm64.emitTermSlot? fn fw.alloc offsets fw.blkOffs
        (fw.entryOff + (Arm64.emitPrologue fn fw.alloc).length + bodyBytes.length) term).map Encoding.view = some termBytes ∧
      termBytes.length % 4 = 0 ∧
      code.data.toList = pre ++ (Arm64.emitPrologue fn fw.alloc).view ++ bodyBytes ++ termBytes ++ post := by
  obtain ⟨_, hSz, _, _, _, _, ⟨l, hLay, hCodeBytes, _, _⟩, _⟩ :=
    checkNativeModuleArm64_sound ir code w hcert
  unfold layoutArm64 layoutArm64Step stepArm64With stepArm64Cached offsetsArm64 withReplay at hLay
  simp only [replaySlices] at hLay
  simp only [Bool.false_eq_true, ↓reduceIte] at hLay
  let offsets := (w.funcs.toList.map (·.entryOff)).toArray
  let step : NativeLayout → Nat → Option NativeLayout := fun l i => do
    let fn ← ir.funcs[i]?
    let fw ← w.funcs[i]?
    let a := fw.alloc
    let data := replayData fn
    let order := Opt.CodeLayout.placement fn data.flow data.points
      (Opt.CodeLayout.slowCalls ir (Opt.CodeLayout.deps fn.blockSlices))
    let info := placedInfo fn order (Arm64.flow fn a false)
    guard (Arm64.entryValid a (entryFormals fn))
    layoutFunc fn {
      order, plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 4
      prologue := Arm64.emitPrologue fn a, body := Arm64.bodyTemplate false (callLiveTable fn) fn a offsets info
      term := fun bi off sl => Arm64.emitTermSlot? fn a offsets fw.blkOffs off sl bi info false
      physical := fun
        | .physGpr p => .gpr (Arm64.physGprOf p)
        | .physSimd p => .simd (Arm64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (Arm64.spillByteOff s : Int))
        | .spill128 s => .stackSlot (Int32.ofInt (Arm64.spill128ByteOff a.numSpills s : Int))
        | .erased => .constVal 0 } l
  have hStepApp : ∀ l0 i l1, step l0 i = some l1 →
      ∃ bs, l1.bytes = l0.bytes ++ bs ∧ l1.cursor = l0.cursor + bs.length := by
    intro l0 i l1 hs
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨fni, _, fwi, _, _, _, hLf⟩ := hs
    exact (layoutFunc_append fni _ l0 l1 hLf).2
  have hSplit := (foldlM_layout_split step hStepApp (List.range ir.funcs.size) {} l rfl hLay).2
    fi (List.mem_range.mpr hfi)
  obtain ⟨lPre, lPost, post, hPreLen0, hStepFi, hOutBytes⟩ := hSplit
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hStepFi
  obtain ⟨fn', hFn', fw', hFw', _, _, hLf⟩ := hStepFi
  have hFnEq : fn' = ir.funcs[fi] := Option.some.inj (hFn'.symm.trans (getElem?_pos ir.funcs fi hfi))
  subst hFnEq
  have hFwLt : fi < w.funcs.size := by omega
  have hFwEq : fw' = w.funcs[fi]! := Option.some.inj
    (hFw'.symm.trans ((getElem?_pos w.funcs fi hFwLt).trans (congrArg some (getElem!_pos w.funcs fi hFwLt).symm)))
  subst hFwEq
  obtain ⟨hCurEq, hEntAl, hProAl, bodyBytes, termBytes, hEmitBody, hSupTerm, hTermOpt, hTermAl, hPostBytes, _⟩ :=
    layoutFunc_singleBlock ir.funcs[fi] _ lPre lPost bodySlots term hLf hBlks hDec hStart hEnd hLen
  dsimp only at hCurEq hEntAl hProAl hEmitBody hTermOpt hTermAl hPostBytes
  simp only [Arm64.bodyTemplate, Arm64.bodyWithFrame, Arm64.flow, branchInfo, placedInfo, hBlks, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hEmitBody hTermOpt
  refine ⟨lPre.bytes, bodyBytes, termBytes.view, post, ?_, hEntAl, hProAl, hEmitBody, hSupTerm, congrArg (Option.map Encoding.view) hTermOpt, by simpa using hTermAl, ?_⟩
  · rw [hPreLen0, hCurEq]
  · rw [hCodeBytes, hOutBytes, hPostBytes]
    have hDrop : (lPre.bytes ++ (Arm64.emitPrologue ir.funcs[fi] w.funcs[fi]!.alloc).view ++ bodyBytes ++ termBytes.view).drop lPre.bytes.length =
        (Arm64.emitPrologue ir.funcs[fi] w.funcs[fi]!.alloc).view ++ bodyBytes ++ termBytes.view := by
      simp only [List.append_assoc, List.drop_left]
    rw [hDrop]
    simp [List.append_assoc]

/-- Single-function exact byte decomposition for `checkNativeModuleX64` (`entryOff = 0`, no pre/post padding). -/
theorem layoutX64_singleFunc_exact {ir : SinterModule} {code : ByteArray} {w : X64ModWitness}
    {bodySlots : List SinterSlot} {term : SinterSlot}
    (hcert : checkNativeModuleX64 ir code w = true)
    (hSz1 : ir.funcs.size = 1)
    (hBlks : ir.funcs[0]!.blocks.size = 1)
    (hDec : ir.funcs[0]!.decodeAllSlots = some (bodySlots ++ [term]))
    (hStart : ir.funcs[0]!.blocks[0]!.startOp = 0)
    (hEnd : ir.funcs[0]!.blocks[0]!.endOp = ir.funcs[0]!.numOps)
    (hLen : bodySlots.length + 1 = ir.funcs[0]!.numOps.toNat) :
    let fn := ir.funcs[0]!
    let fw := w.funcs[0]!
    ∃ bodyBytes termBytes s1 s2,
      fw.entryOff = 0 ∧
      emitBodySlotsBytes (bodyView (X64.emitBodySlot? fn fw.alloc #[0])) 1
        (X64.emitPrologue fn fw.alloc).length bodySlots = some bodyBytes ∧
      slotSupportedNative term = true ∧
      (X64.emitTermSlot? fn fw.alloc #[0] fw.blkOffs
        ((X64.emitPrologue fn fw.alloc).length + bodyBytes.length) s1 s2 term).map Encoding.view = some termBytes ∧
      code.data.toList = (X64.emitPrologue fn fw.alloc).view ++ bodyBytes ++ termBytes := by
  obtain ⟨_, hWSz, _, _, _⟩ := checkNativeModuleX64_sound ir code w hcert
  obtain ⟨l, hLay, hCodeBytes, _, _⟩ := checkNativeModuleX64_partition hcert
  have h0Lt : 0 < ir.funcs.size := by omega
  have hW0Lt : 0 < w.funcs.size := by omega
  unfold layoutX64 layoutX64Step stepX64With stepX64Cached offsetsX64 withReplay at hLay
  simp only [replaySlices,replayTermX64_eq] at hLay
  simp only [Bool.false_eq_true, ↓reduceIte] at hLay
  rw [hSz1] at hLay
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldlM_cons, List.foldlM_nil,
             Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hLay
  obtain ⟨l1, ⟨fn', hFn', fw', hFw', _, _, hLf⟩, hEqL⟩ := hLay
  cases hEqL
  have hFnEq : fn' = ir.funcs[0]! := Option.some.inj
    (hFn'.symm.trans ((getElem?_pos ir.funcs 0 h0Lt).trans (congrArg some (getElem!_pos ir.funcs 0 h0Lt).symm)))
  have hFwEq : fw' = w.funcs[0]! := Option.some.inj
    (hFw'.symm.trans ((getElem?_pos w.funcs 0 hW0Lt).trans (congrArg some (getElem!_pos w.funcs 0 hW0Lt).symm)))
  subst hFnEq; subst hFwEq
  obtain ⟨hCur0, _, _, bodyBytes, termBytes, hEmitBody, hSupTerm, hTermOpt, _, hOutBytes, _⟩ :=
    layoutFunc_singleBlock ir.funcs[0]! _ {} l bodySlots term hLf hBlks hDec hStart hEnd hLen
  dsimp only at hCur0 hEmitBody hTermOpt hOutBytes
  simp only [X64.bodyWithFrame, X64.flow, branchInfo, placedInfo, hBlks, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hEmitBody hTermOpt
  have hEnt0 : w.funcs[0]!.entryOff = 0 := hCur0.symm
  have hOffsEq : (w.funcs.toList.map (·.entryOff)).toArray = #[0] := by
    have hwl : w.funcs.toList.length = 1 := by simpa [hSz1] using hWSz
    cases hwL : w.funcs.toList with
    | nil => rw [hwL] at hwl; cases hwl
    | cons x tl =>
      rw [hwL] at hwl; cases tl with
      | cons _ _ => cases hwl
      | nil =>
        have hx : x = w.funcs[0]! := by rw [getElem!_pos w.funcs 0 hW0Lt, ← Array.getElem_toList]; simp [hwL]
        simp [hx, hEnt0]
  rw [hOffsEq, hEnt0, Nat.zero_add] at hEmitBody hTermOpt
  simp only [Option.bind_eq_some_iff] at hTermOpt
  obtain ⟨⟨s1, s2⟩, _, _, _, hTermSome⟩ := hTermOpt
  refine ⟨bodyBytes, termBytes.view, s1, s2, hEnt0, hEmitBody, hSupTerm, congrArg (Option.map Encoding.view) hTermSome, ?_⟩
  rw [hCodeBytes, hOutBytes]
  simp [NativeLayout.bytes, CodeBuf.empty]
  rfl

/-- Single-function exact 4-byte-aligned byte decomposition for `checkNativeModuleArm64` (`entryOff = 0`, no pre/post padding). -/
theorem layoutArm64_singleFunc_exact {ir : SinterModule} {code : ByteArray} {w : Arm64ModWitness}
    {bodySlots : List SinterSlot} {term : SinterSlot}
    (hcert : checkNativeModuleArm64 ir code w = true)
    (hSz1 : ir.funcs.size = 1)
    (hBlks : ir.funcs[0]!.blocks.size = 1)
    (hDec : ir.funcs[0]!.decodeAllSlots = some (bodySlots ++ [term]))
    (hStart : ir.funcs[0]!.blocks[0]!.startOp = 0)
    (hEnd : ir.funcs[0]!.blocks[0]!.endOp = ir.funcs[0]!.numOps)
    (hLen : bodySlots.length + 1 = ir.funcs[0]!.numOps.toNat) :
    let fn := ir.funcs[0]!
    let fw := w.funcs[0]!
    ∃ bodyBytes termBytes,
      Arm64.entryValid fw.alloc (entryFormals fn) = true ∧
      fw.entryOff = 0 ∧
      (Arm64.emitPrologue fn fw.alloc).length % 4 = 0 ∧
      emitBodySlotsBytes (bodyView (Arm64.emitBodySlot? fn fw.alloc #[0])) 4
        (Arm64.emitPrologue fn fw.alloc).length bodySlots = some bodyBytes ∧
      slotSupportedNative term = true ∧
      (Arm64.emitTermSlot? fn fw.alloc #[0] fw.blkOffs
        ((Arm64.emitPrologue fn fw.alloc).length + bodyBytes.length) term).map Encoding.view = some termBytes ∧
      termBytes.length % 4 = 0 ∧
      code.data.toList = (Arm64.emitPrologue fn fw.alloc).view ++ bodyBytes ++ termBytes := by
  obtain ⟨_, hWSz, _, _, _, _, ⟨l, hLay, hCodeBytes, _, _⟩, _⟩ :=
    checkNativeModuleArm64_sound ir code w hcert
  have h0Lt : 0 < ir.funcs.size := by omega
  have hW0Lt : 0 < w.funcs.size := by omega
  unfold layoutArm64 layoutArm64Step stepArm64With stepArm64Cached offsetsArm64 withReplay at hLay
  simp only [replaySlices] at hLay
  simp only [Bool.false_eq_true, ↓reduceIte] at hLay
  rw [hSz1] at hLay
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldlM_cons, List.foldlM_nil,
             Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hLay
  obtain ⟨l1, ⟨fn', hFn', fw', hFw', _, hValid, hLf⟩, hEqL⟩ := hLay
  cases hEqL
  have hFnEq : fn' = ir.funcs[0]! := Option.some.inj
    (hFn'.symm.trans ((getElem?_pos ir.funcs 0 h0Lt).trans (congrArg some (getElem!_pos ir.funcs 0 h0Lt).symm)))
  have hFwEq : fw' = w.funcs[0]! := Option.some.inj
    (hFw'.symm.trans ((getElem?_pos w.funcs 0 hW0Lt).trans (congrArg some (getElem!_pos w.funcs 0 hW0Lt).symm)))
  subst hFnEq; subst hFwEq
  obtain ⟨hCur0, _, hProAl, bodyBytes, termBytes, hEmitBody, hSupTerm, hTermOpt, hTermAl, hOutBytes, _⟩ :=
    layoutFunc_singleBlock ir.funcs[0]! _ {} l bodySlots term hLf hBlks hDec hStart hEnd hLen
  dsimp only at hCur0 hProAl hEmitBody hTermOpt hTermAl hOutBytes
  simp only [Arm64.bodyWithFrame, Arm64.flow, branchInfo, placedInfo, hBlks, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte] at hEmitBody hTermOpt
  have hEnt0 : w.funcs[0]!.entryOff = 0 := hCur0.symm
  have hOffsEq : (w.funcs.toList.map (·.entryOff)).toArray = #[0] := by
    have hwl : w.funcs.toList.length = 1 := by simpa [hSz1] using hWSz
    cases hwL : w.funcs.toList with
    | nil => rw [hwL] at hwl; cases hwl
    | cons x tl =>
      rw [hwL] at hwl; cases tl with
      | cons _ _ => cases hwl
      | nil =>
        have hx : x = w.funcs[0]! := by rw [getElem!_pos w.funcs 0 hW0Lt, ← Array.getElem_toList]; simp [hwL]
        simp [hx, hEnt0]
  rw [hOffsEq, hEnt0, Nat.zero_add] at hEmitBody hTermOpt
  refine ⟨bodyBytes, termBytes.view, opt_guard_eq_some hValid, hEnt0, hProAl, hEmitBody, hSupTerm, congrArg (Option.map Encoding.view) hTermOpt, by simpa using hTermAl, ?_⟩
  rw [hCodeBytes, hOutBytes]
  simp [NativeLayout.bytes, CodeBuf.empty, Arm64.emitPrologue] <;> rfl

/-! ## 6. Concrete Kernel-Evaluated Binary Certificates & `#tooth` Refusal Witnesses -/

set_option maxRecDepth 65536 in
/-- Pure-kernel certificate verification of `sampleTailLoopModule` compiled to x86-64 machine bytes! -/
theorem sampleTailLoop_x64_certified :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleX64 sampleTailLoopModule code wit && code.size > 40 && wit.observeTable.size == 1
     | none => false) = true := by decide +kernel

set_option maxRecDepth 65536 in
/-- Pure-kernel certificate verification of `sampleTailLoopModule` compiled to AArch64 machine bytes! -/
theorem sampleTailLoop_arm64_certified :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleArm64 sampleTailLoopModule code wit && code.size > 40 && wit.observeTable.size == 1
     | none => false) = true := by decide +kernel

set_option maxRecDepth 65536 in
/-- `#tooth` witness (x86-64): flipping 1 byte inside the emitted x86-64 code stream is refused! -/
theorem tooth_x64_mutated_code_refused :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) =>
       let badCode := ByteArray.mk { toList := code.data.toList.set 24 (code.get! 24 ^^^ 0xFF) }
       checkNativeModuleX64 sampleTailLoopModule badCode wit
     | none => true) = false := by decide +kernel

set_option maxRecDepth 65536 in
/-- `#tooth` witness (ARM64): flipping 1 byte inside the emitted ARM64 code stream is refused! -/
theorem tooth_arm64_mutated_code_refused :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) =>
       let badCode := ByteArray.mk { toList := code.data.toList.set 24 (code.get! 24 ^^^ 0xFF) }
       checkNativeModuleArm64 sampleTailLoopModule badCode wit
     | none => true) = false := by decide +kernel

private def tableModule (t d : UInt16) : SinterModule :=
  { funcs := #[tableExample t d 1], entryFunc := 0 }

/-- Overwrite the low byte of the last table word immediately before block one. -/
private def corruptTable (bytes : ByteArray) (offsets : Array Nat) : ByteArray :=
  let i := offsets[1]! - 4
  ByteArray.mk { toList := bytes.data.toList.set i (bytes.get! i ^^^ 1) }

set_option maxRecDepth 65536 in
/-- #tooth. Reconstruct both inline tables, then reject a corrupted displacement,
    a swapped valid default and a target just past the function. -/
theorem tooth_native_table :
    (let m := tableModule 1 2
     match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
     | some (x,wx), some (a,wa) =>
       checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa &&
       !checkNativeModuleX64 m (corruptTable x wx.funcs[0]!.blkOffs) wx &&
       !checkNativeModuleArm64 m (corruptTable a wa.funcs[0]!.blkOffs) wa &&
       !checkNativeModuleX64 (tableModule 2 1) x wx &&
       !checkNativeModuleArm64 (tableModule 2 1) a wa &&
       !checkNativeModuleX64 (tableModule 3 2) x wx &&
       !checkNativeModuleArm64 (tableModule 3 2) a wa
     | _, _ => false) = true := by decide +kernel

private def splitGuard : SinterModule :=
  ⟨#[SinterFunc.ofSlots "splitGuard" 1 .i64 #[.i64,.tok,.tok,.tok]
    #[⟨0,1,0,1,1⟩, ⟨1,3,0,0,2⟩, ⟨3,5,0,0,3⟩]
    #[.brCond 0 2 0 0 1 0 0 1, .observePt 8 2, .trap 17,
      .observePt 9 3, .ret .i64 0 3] #[0]],0,.empty⟩

private def splitRows (bs : Array Nat) (obs : Array ObserveEntry) (guardBytes : Nat) :=
  bs[2]! == bs[0]! + guardBytes && bs[2]! < bs[1]! &&
  (obs.toList.map fun e => (e.blockId.toNat,e.opIdx.toNat,e.nativeOff.toNat)) ==
    [(2,3,bs[2]!),(1,1,bs[1]!)]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 2500000 in
/-- True falls through after just TEST/JZ or CBZ. The two observation
rows move with the code but retain the source labels and source PCs.
Substituting source-order offsets for the physical ones is rejected. -/
theorem tooth_split_guard :
    (match X64.emitModuleX64 splitGuard, Arm64.emitModuleArm64 splitGuard with
     | some (x,wx), some (a,wa) =>
       let fx := wx.funcs[0]!
       let fa := wa.funcs[0]!
       let swap := fun (b : Array Nat) => #[b[0]!,b[2]!,b[1]!]
       splitRows fx.blkOffs wx.observeTable 9 && splitRows fa.blkOffs wa.observeTable 4 &&
       checkNativeModuleX64 splitGuard x wx && checkNativeModuleArm64 splitGuard a wa &&
       !checkNativeModuleX64 splitGuard x {wx with funcs := #[{fx with blkOffs := swap fx.blkOffs}]} &&
       !checkNativeModuleArm64 splitGuard a {wa with funcs := #[{fa with blkOffs := swap fa.blkOffs}]}
     | _, _ => false) = true := by decide +kernel

set_option maxRecDepth 131072 in
/-- A zero counter moves case 1 after the default. Both jump-table
encoders relocate the entry through the logical label row. -/
theorem profiled_table :
    (let m := Opt.CodeLayout.layoutModule (tableModule 1 2) fun _ => some {hits := #[4,0,4]}
     match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
     | some (x,wx), some (a,wa) =>
       let xb := wx.funcs[0]!.blkOffs
       let ab := wa.funcs[0]!.blkOffs
       xb[2]! < xb[1]! && ab[2]! < ab[1]! &&
       checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
     | _, _ => false) = true := by decide +kernel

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
  ByteArray.mk { toList := (pro ++ s0 ++ s1).view }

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

set_option maxRecDepth 65536 in
theorem tooth_missing_observation_refused :
    (match X64.emitModuleX64 sampleTailLoopModule with
     | some (code, wit) => checkNativeModuleX64 sampleTailLoopModule code { wit with observeTable := #[] }
     | none => true) = false := by decide +kernel

set_option maxRecDepth 65536 in
theorem tooth_arm_observation_map_refused :
    (match Arm64.emitModuleArm64 sampleTailLoopModule with
     | some (code, wit) =>
       let bad := wit.observeTable.toList.map fun row => { row with liveMap := #[] }
       checkNativeModuleArm64 sampleTailLoopModule code { wit with observeTable := bad.toArray }
     | none => true) = false := by decide +kernel

theorem tooth_wrong_bank_refused :
    checkAllocNonAliasing sampleFinalizeFunc
      { forgedScratchSimdPlan with numSimdUsed := 1, locs := #[.physSimd 0, .erased, .physSimd 0] }
      10 = false := rfl

theorem tooth_spill_refused :
    checkAllocNonAliasing sampleFinalizeFunc
      { forgedErasedPlan with locs := #[.spill 0, .erased, .spill 0] } 10 = false := rfl

/-- `#tooth` (Probe 2b): `.aluImm .udiv64` / `.zext8` / `.ctz64` are refused by both native
    emitters and both native certificate checkers (no silent fallback to `ADD64`). -/
def unsupportedAluImmFunc (op : AluOp) : SinterFunc :=
  SinterFunc.ofSlots "bad_alu_imm" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.aluImm op 2 0 7, .ret .i64 2 1]
    #[0]

/-- A result may reuse its dying input, but a dead write cannot clobber
    the still-live return register. Equal slot numbers in different banks
    and repeated erased entries are independent. -/
theorem tooth_storage_phases :
    let dead := SinterFunc.ofSlots "dead" 1 .i64 #[.i64,.tok,.i64] #[⟨0,2,0,1,1⟩]
      #[.const64 .i64 2 42,.ret .i64 0 1] #[0]
    let shared := { forgedErasedPlan with numPhysUsed := 1, locs := #[.physGpr 0,.erased,.physGpr 0] }
    checkAllocNonAliasing (unsupportedAluImmFunc .add64) shared 10 = true ∧
    checkAllocNonAliasing dead shared 10 = false ∧
    noDupLocs [.physGpr 0,.physSimd 0,.spill 0,.spill128 0,.erased,.erased] = true ∧
    noDupLocs [.spill 65535,.spill128 65535,.spill 65535] = false := by decide +kernel

def forgedUdivImmPlan : AllocPlan :=
  { numPhysUsed := 2, numSimdUsed := 0, numSpills := 0, numSpill128 := 0,
    locs := #[.physGpr 0, .erased, .physGpr 1], liveAtObs := [] }

theorem tooth_aluImm_udiv64_refused :
    let fn := unsupportedAluImmFunc .udiv64
    let mod : SinterModule := { funcs := #[fn], entryFunc := 0 }
    let proX := X64.emitPrologue fn forgedUdivImmPlan
    let retX := X64.emitTermSlot fn forgedUdivImmPlan #[0] #[proX.length] proX.length false false (.ret .i64 2 1)
    let witX : X64.X64ModWitness :=
      { funcs := #[{ alloc := forgedUdivImmPlan, entryOff := 0, blkOffs := #[proX.length], shortFlags := #[(false, false)] }],
        observeTable := #[] }
    let proA := Arm64.emitPrologue fn forgedUdivImmPlan
    let retA := Arm64.emitTermSlot fn forgedUdivImmPlan #[0] #[proA.length] proA.length (.ret .i64 2 1)
    let witA : Arm64.Arm64ModWitness :=
      { funcs := #[{ alloc := forgedUdivImmPlan, entryOff := 0, blkOffs := #[proA.length] }],
        observeTable := #[] }
    checkModuleWf mod = true ∧
    X64.emitModuleX64 mod = none ∧
    Arm64.emitModuleArm64 mod = none ∧
    checkNativeModuleX64 mod (ByteArray.mk { toList := (proX ++ retX).view }) witX = false ∧
    checkNativeModuleArm64 mod (ByteArray.mk { toList := (proA ++ retA).view }) witA = false ∧
    X64.emitModuleX64 { funcs := #[unsupportedAluImmFunc .zext8], entryFunc := 0 } = none ∧
    Arm64.emitModuleArm64 { funcs := #[unsupportedAluImmFunc .ctz64], entryFunc := 0 } = none := by
  decide +kernel

/-- `#tooth` (Probe 2a): unlowered abstract-heap `.shapeGuard`/`.shapeLoad`/`.shapeStore`
    slots are refused by both emitters and both checkers (no silent 0-byte acceptance). -/
def unloweredShapeFunc : SinterFunc :=
  SinterFunc.ofSlots "unlowered_shape" 1 .i64
    #[.i64, .tok, .shapeGuard, .i64, .tok]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.shapeGuard 2 0 1 7, .shapeLoad 3 0 2 1 0, .shapeStore 4 0 3 2 1 0, .ret .i64 3 4]
    #[0]

theorem tooth_unlowered_shape_slots_refused :
    let mod : SinterModule := { funcs := #[unloweredShapeFunc], entryFunc := 0 }
    let plan := linearScanAlloc unloweredShapeFunc 10
    let proX := X64.emitPrologue unloweredShapeFunc plan
    let retX := X64.emitTermSlot unloweredShapeFunc plan #[0] #[proX.length] proX.length false false (.ret .i64 3 4)
    let witX : X64.X64ModWitness :=
      { funcs := #[{ alloc := plan, entryOff := 0, blkOffs := #[proX.length], shortFlags := #[(false, false)] }],
        observeTable := #[] }
    let planA := linearScanAlloc unloweredShapeFunc 16 16
    let proA := Arm64.emitPrologue unloweredShapeFunc planA
    let retA := Arm64.emitTermSlot unloweredShapeFunc planA #[0] #[proA.length] proA.length (.ret .i64 3 4)
    let witA : Arm64.Arm64ModWitness :=
      { funcs := #[{ alloc := planA, entryOff := 0, blkOffs := #[proA.length] }],
        observeTable := #[] }
    checkModuleWf mod = true ∧
    X64.emitModuleX64 mod = none ∧
    Arm64.emitModuleArm64 mod = none ∧
    checkNativeModuleX64 mod (ByteArray.mk { toList := (proX ++ retX).view }) witX = false ∧
    checkNativeModuleArm64 mod (ByteArray.mk { toList := (proA ++ retA).view }) witA = false := by
  decide +kernel

/-- `#tooth` (Round 3 B.3): a dead `i64` `slotDefs` register assigned to a SIMD register bank
    (`.physSimd 0`) is rejected by `checkAllocNonAliasing`. -/
def deadDefFunc : SinterFunc :=
  SinterFunc.ofSlots "dead_def" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.const64 .i64 2 99, .ret .i64 0 1]
    #[0]

theorem tooth_dead_def_wrong_bank_refused :
    let badPlan : AllocPlan :=
      { numPhysUsed := 1, numSimdUsed := 1, numSpills := 0, numSpill128 := 0,
        locs := #[.physGpr 0, .erased, .physSimd 0], liveAtObs := [] }
    checkModuleWf { funcs := #[deadDefFunc], entryFunc := 0 } = true ∧
    checkAllocNonAliasing deadDefFunc badPlan 10 = false := by
  decide +kernel

/-- `#tooth`: `viewId = 1024` overflows ARM64's 12-bit scaled offset (`32 * 1024 / 8 = 4096`)
    and would silently wrap to view `0` without bounds rejection. Both emitters and both checkers
    must refuse `vid ≥ 1024` on `.sliceLoad`, `.sliceStore`, and `.viewLen`. -/
private def oobViewLoadFunc : SinterFunc :=
  SinterFunc.ofSlots "oob_view_load" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 1024 0 1 0, .ret .i64 2 1]
    #[0]

private def oobViewStoreFunc : SinterFunc :=
  SinterFunc.ofSlots "oob_view_store" 1 .i64
    #[.i64, .tok, .tok]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceStore .w64 2 1024 0 0 1 0, .ret .i64 0 2]
    #[0]

private def oobViewLenFunc : SinterFunc :=
  SinterFunc.ofSlots "oob_view_len" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.viewLen 2 1024 1, .ret .i64 2 1]
    #[0]

theorem tooth_view_id_1024_refused :
    let mLoad  : SinterModule := { funcs := #[oobViewLoadFunc],  entryFunc := 0 }
    let mStore : SinterModule := { funcs := #[oobViewStoreFunc], entryFunc := 0 }
    let mLen   : SinterModule := { funcs := #[oobViewLenFunc],   entryFunc := 0 }
    checkModuleWf mLoad && checkModuleWf mStore && checkModuleWf mLen &&
    (X64.emitModuleX64 mLoad).isNone && (Arm64.emitModuleArm64 mLoad).isNone &&
    (X64.emitModuleX64 mStore).isNone && (Arm64.emitModuleArm64 mStore).isNone &&
    (X64.emitModuleX64 mLen).isNone && (Arm64.emitModuleArm64 mLen).isNone &&
    (Arm64.emitBodySlot? oobViewLoadFunc forgedUdivImmPlan #[0] 0 (.sliceLoad .w64 true 2 1024 0 1 0)).isNone &&
    (Arm64.emitBodySlot? oobViewStoreFunc forgedUdivImmPlan #[0] 0 (.sliceStore .w64 2 1024 0 0 1 0)).isNone &&
    (Arm64.emitBodySlot? oobViewLenFunc forgedUdivImmPlan #[0] 0 (.viewLen 2 1024 1)).isNone := by
  decide +kernel

/-- Multi-function SIMD/FP call-crossing & `v128`-return witness:
    - `proc 1` (`mk_vec`): packs `(a, b)` into a `v128` via `v128FromPair64` and returns `.v128`.
    - `proc 0` (`simd_live_across_call`): holds a live `v128` (`r3`) across a `.call .v128` to
      `proc 1` (`r4`), adds both 128-bit vectors with `i64x2Add`, and extracts the upper 64-bit
      lane (`imm32 = 1`) — proving BOTH live caller-saved SIMD preservation AND full 128-bit
      `v128` return preservation across `.call` on both x86-64 and ARM64! -/
private def mkVecFunc : SinterFunc :=
  SinterFunc.ofSlots "mk_vec" 2 .v128
    #[.i64, .i64, .tok, .v128]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.fpSimd (Sinter.Isa.FloatSimd.FpSimdOp.v128FromPair64.code) 3 0 1 noReg 0,
      .ret .v128 3 2]
    #[0, 1]

private def simdCallFunc : SinterFunc :=
  SinterFunc.ofSlots "simd_live_across_call" 2 .i64
    #[.i64, .i64, .tok, .v128, .v128, .tok, .v128, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.fpSimd (Sinter.Isa.FloatSimd.FpSimdOp.v128FromPair64.code) 3 0 1 noReg 0,
      .call .v128 4 5 1 0 2 2,
      .fpSimd (Sinter.Isa.FloatSimd.FpSimdOp.i64x2Add.code) 6 3 4 noReg 0,
      .fpSimd (Sinter.Isa.FloatSimd.FpSimdOp.v128Extract64.code) 7 6 noReg noReg 1,
      .ret .i64 7 5]
    #[0, 1]

private def simdCallMod : SinterModule :=
  { funcs := #[simdCallFunc, mkVecFunc], entryFunc := 0 }

set_option maxRecDepth 131072 in
theorem simd_live_across_call_certified :
    let live := callLiveTable simdCallFunc
    let pX := linearScanAlloc simdCallFunc 10 12
    let pA := linearScanAlloc simdCallFunc 16 16
    checkModuleWf simdCallMod &&
    !(X64.callerSimdSavesForCall live pX 5).isEmpty &&
    !(Arm64.emitCallerSimdSavesForCall live pA 5).1.isEmpty &&
    (match X64.emitModuleX64 simdCallMod, Arm64.emitModuleArm64 simdCallMod with
     | some (x, wx), some (a, wa) =>
       checkNativeModuleX64 simdCallMod x wx && checkNativeModuleArm64 simdCallMod a wa
     | _, _ => false) &&
    match evalModule 16 simdCallMod [10, 21] #[] with
    | some (.returned v _ _) => v == 42
    | _ => false := by decide +kernel

private def atomicMod (v : UInt16) (disp : UInt32) : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "cas" 3 .i64
      #[.i64,.i64,.i64,.tok,.i64,.tok,.tok] #[⟨0,3,0,3,3⟩]
      #[.atomicCas64 4 5 .acqRel v 0 1 2 3 disp,.atomicFence 6 .seqCst 5,.ret .i64 4 6]
      #[0,1,2]], entryFunc := 0 }

set_option maxRecDepth 131072 in
set_option maxHeartbeats 3000000 in
/-- #tooth Changing a masked CAS displacement must invalidate both certificates. -/
theorem tooth_atomic_replay :
    let m := atomicMod 0 24
    let bad := atomicMod 0 32
    let oob := atomicMod 1024 24
    checkModuleWf bad && checkModuleWf oob &&
    (X64.emitModuleX64 oob).isNone && (Arm64.emitModuleArm64 oob).isNone &&
    match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
    | some (x,wx), some (a,wa) =>
      checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa &&
      !checkNativeModuleX64 bad x wx && !checkNativeModuleArm64 bad a wa
    | _, _ => false := by decide +kernel

end NativeTests
end Sinter.Cert
