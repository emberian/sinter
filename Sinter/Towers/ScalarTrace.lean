/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.NativeIsaSim

/-! Concrete ABI trace used by the migration and compiler-stack theorems. -/
set_option autoImplicit false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend ZellicX86

-- Defer conversion of instruction traces to the kernel. The term is Eq.refl.
local elab "machine_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

namespace Scalar

/-- The extra use of the source keeps the first move from being coalesced. -/
def aluFn : SinterFunc :=
  SinterFunc.ofSlots "maskedSum" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    #[⟨0, 8, 0, 2, 2⟩]
    #[.mov .i64 3 0, .alu .and64 4 0 3, .const64 .i64 5 27, .alu .add64 6 4 5,
      .alu .and64 7 6 1, .const64 .i64 8 5, .alu .sub64 9 7 8, .ret .i64 9 2]
    #[0, 1]

def aluModule : SinterModule := { funcs := #[aluFn], entryFunc := 0 }

def result (x y : UInt64) := ((x + 27) &&& y) - 5

set_option maxRecDepth 32768 in
theorem eval_alu (x y : UInt64) :
    evalModule 8 aluModule [x,y] #[] = some (.returned (result x y) #[] []) := by
  refine Eq.trans (b := some (.returned ((((x &&& x) + 27) &&& y) - 5) #[] [])) ?_ ?_
  · machine_rfl
  · unfold result
    rw [UInt64.and_self]

/-- The link register contains the same return sentinel. The program
    starts at zero, with SP aligned and the view table pointer in X0. -/
def armEntry (code : ByteArray) (x y : UInt64) : ArmState :=
  write_gpr 64 1 x.toBitVec <| write_gpr 64 2 y.toBitVec <|
  write_gpr 64 0 0x12000 <| write_gpr 64 31 0x12000 <| write_gpr 64 30 0x100 <|
  set_program { ArmState.default with mem := fun a => (viewByte (a - 0x12000).toNat).toBitVec } (armImage code)

def xCode := ((X64.emitModuleX64 aluModule).map Prod.fst).getD ByteArray.empty
def aCode := ((Arm64.emitModuleArm64 aluModule).map Prod.fst).getD ByteArray.empty

def xs (o : Oracle) (x y : UInt64) (n : Nat) :=
  runX64Steps baseProfile o n (x64Entry xCode x y) 0

def ars (x y : UInt64) (n : Nat) := runArm64Steps n (armEntry aCode x y)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
def amov (v : BitVec 64) := (0#64 ||| (v <<< 0))

def ag (x y : UInt64) (n : Nat) (i : BitVec 5) := read_gpr 64 i (ars x y n)

private def rawArm (word : BitVec 32) (s : ArmState) : ArmState :=
  match decode_raw_inst word with
  | some op => exec_inst op s
  | none => write_err (.Unimplemented s!"Could not decode instruction {word} at PC {read_pc s}!") s

private theorem armStep (s : ArmState) (word : BitVec 32) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some word) :
    stepi s = rawArm word s := by
  unfold stepi rawArm
  simp only [ok, hf]
  cases decode_raw_inst word <;> rfl

private def amove (d i : BitVec 5) (s : ArmState) :=
  write_gpr 64 d (amov (read_gpr 64 i s)) (write_pc (read_pc s + 4) s)
private def aconst (d : BitVec 5) (v : BitVec 64) (s : ArmState) :=
  write_pc (read_pc s + 4) (write_gpr 64 d v s)
private def abinary (op : BitVec 64 → BitVec 64 → BitVec 64) (s : ArmState) :=
  write_gpr 64 0 (op (read_gpr 64 13 s) (read_gpr 64 14 s)) (write_pc (read_pc s + 4) s)

private theorem step_0xaa0203e3 (s : ArmState) :
    rawArm 0xaa0203e3 s = amove 3 2 s := by machine_rfl

private theorem step_0xaa0203ed (s : ArmState) :
    rawArm 0xaa0203ed s = amove 13 2 s := by machine_rfl

private theorem step_0xaa0303ee (s : ArmState) :
    rawArm 0xaa0303ee s = amove 14 3 s := by machine_rfl

private theorem step_0x8a0e01a0 (s : ArmState) :
    rawArm 0x8a0e01a0 s = abinary (fun a b => a &&& (b <<< 0)) s := by machine_rfl

private theorem step_0xaa0003e3 (s : ArmState) :
    rawArm 0xaa0003e3 s = amove 3 0 s := by machine_rfl

private theorem step_0xd2800362 (s : ArmState) :
    rawArm 0xd2800362 s = aconst 2 27 s := by machine_rfl

private theorem step_0xaa0303ed (s : ArmState) :
    rawArm 0xaa0303ed s = amove 13 3 s := by machine_rfl

private theorem step_0xaa0203ee (s : ArmState) :
    rawArm 0xaa0203ee s = amove 14 2 s := by machine_rfl

private theorem step_0x8b0e01a0 (s : ArmState) :
    rawArm 0x8b0e01a0 s = abinary (fun a b => (AddWithCarry a (b <<< 0) 0#1).1) s := by machine_rfl

private theorem step_0xaa0003e2 (s : ArmState) :
    rawArm 0xaa0003e2 s = amove 2 0 s := by machine_rfl

private theorem step_0xaa0103ee (s : ArmState) :
    rawArm 0xaa0103ee s = amove 14 1 s := by machine_rfl

private theorem step_0xd28000a1 (s : ArmState) :
    rawArm 0xd28000a1 s = aconst 1 5 s := by machine_rfl

private theorem step_0xcb0e01a0 (s : ArmState) :
    rawArm 0xcb0e01a0 s = abinary (fun a b => (AddWithCarry a (~~~(b <<< 0)) 1#1).1) s := by machine_rfl

private theorem step_0xaa0003e1 (s : ArmState) :
    rawArm 0xaa0003e1 s = amove 1 0 s := by machine_rfl

/-- A boundary just before an SSA slot. Counts start at the ABI entry.
    The last use of a value may share a physical register with a new result. -/
structure Boundary where
  slot : Nat
  xSteps : Nat
  aSteps : Nat
  live : List VReg

def points : List Boundary :=
  [⟨0, 2, 3, [0,1]⟩, ⟨1, 3, 4, [0,1,3]⟩, ⟨2, 4, 8, [1,4]⟩,
   ⟨3, 5, 9, [1,4,5]⟩, ⟨4, 6, 13, [1,6]⟩, ⟨5, 7, 17, [7]⟩,
   ⟨6, 8, 18, [7,8]⟩, ⟨7, 11, 22, [9]⟩]

/-- Recompute the set of live scalar registers before each slot in
    a single straight-line block, starting with no live values after RET. -/
def blockLive (fn : SinterFunc) (slots : List SinterSlot) : List (List VReg) :=
  (slots.foldr (init := (([] : List VReg), ([] : List (List VReg)))) fun sl (after, acc) =>
    let before := (slotUses fn sl ++ after.filter (fun r => !(slotDefs sl).contains r)).eraseDups
    (before, before :: acc)).2

theorem points_cover :
    points.map Boundary.slot = List.range aluFn.numOps.toNat ∧
    (aluFn.decodeAllSlots.map fun slots =>
      let sets := blockLive aluFn slots
      sets.length == points.length && (sets.zip points).all fun (rs,p) =>
        rs.all p.live.contains && p.live.all rs.contains) = some true := by
  constructor <;> machine_rfl

def ssaState (x y : UInt64) : Nat → Option ExecState
  | 0 => some { funcId := 0, blkId := 0, pc := 0, regs := #[x,y,0,0,0,0,0,0,0,0],
                frames := [], arenas := #[], snaps := [] }
  | n+1 => do
    let s ← ssaState x y n
    let .next t ← stepState aluModule s | none
    some t

def xPlan := linearScanAlloc aluFn 10 12
def aPlan := linearScanAlloc aluFn 16 16

private def atSSA (x y : UInt64) (p : Boundary) := do
  let s ← ssaState x y p.slot
  ssaValues s.regs p.live

private def atX (o : Oracle) (x y : UInt64) (p : Boundary) := do
  let (s, _) ← xs o x y p.xSteps
  xValues xPlan s.cpu p.live

private def atArm (x y : UInt64) (p : Boundary) := do
  let s := ars x y p.aSteps
  if read_err s = StateError.None then armValues aPlan s p.live else none

private def observations (a b : BitVec 64) :=
  let sum := a + 27
  let masked := sum &&& b
  [[a,b], [a,b,a], [b,a], [b,a,27], [b,sum], [masked], [masked,5], [masked-5]]

private theorem ssa_trace (x y : UInt64) :
    points.mapM (atSSA x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atSSA x y) =
      let a := x.toBitVec
      let b := y.toBitVec
      let d := a &&& a
      let sum := d + 27
      let masked := sum &&& b
      some [[a,b], [a,b,a], [b,d], [b,d,27], [b,sum], [masked], [masked,5], [masked-5]] := by
    machine_rfl
  simp only [BitVec.and_self] at raw
  exact raw

private theorem x_trace (o : Oracle) (x y : UInt64) :
    points.mapM (atX o x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atX o x y) =
      let a := x.toBitVec
      let b := y.toBitVec
      let d := a &&& a
      let sum := 27 + d + 0
      let masked := sum &&& b
      some [[a,b], [a,b,a], [b,d], [b,d,27], [b,sum], [masked], [masked,5], [masked-5-0]] := by
    machine_rfl
  simp at raw
  rw [BitVec.add_comm (27#64)] at raw
  exact raw

private theorem arm_prologue (x y : UInt64) :
    ag x y 3 2 = x.toBitVec ∧ ag x y 3 1 = y.toBitVec := by
  have regs : (ag x y 3 2, ag x y 3 1) =
      (amov (amov x.toBitVec), amov y.toBitVec) := by machine_rfl
  simpa [amov] using regs

private theorem arm_trace (x y : UInt64) :
    points.mapM (atArm x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atArm x y) =
      some [[ag x y 3 2, ag x y 3 1], [ag x y 4 2, ag x y 4 1, ag x y 4 3],
            [ag x y 8 1, ag x y 8 3], [ag x y 9 1, ag x y 9 3, ag x y 9 2],
            [ag x y 13 1, ag x y 13 2], [ag x y 17 2], [ag x y 18 2, ag x y 18 1],
            [ag x y 22 1]] := by machine_rfl
  have hp := arm_prologue x y
  rw [raw]
  have h14 : ars x y 4 = amove 3 2 (ars x y 3) :=
    (armStep (ars x y 3) 0xaa0203e3 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203e3 _)
  have h15 : ars x y 5 = amove 13 2 (ars x y 4) :=
    (armStep (ars x y 4) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h16 : ars x y 6 = amove 14 3 (ars x y 5) :=
    (armStep (ars x y 5) 0xaa0303ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0303ee _)
  have h17 : ars x y 7 = abinary (fun a b => a &&& (b <<< 0)) (ars x y 6) :=
    (armStep (ars x y 6) 0x8a0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8a0e01a0 _)
  have h18 : ars x y 8 = amove 3 0 (ars x y 7) :=
    (armStep (ars x y 7) 0xaa0003e3 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e3 _)
  have h19 : ars x y 9 = aconst 2 27 (ars x y 8) :=
    (armStep (ars x y 8) 0xd2800362 (by machine_rfl) (by machine_rfl)).trans (step_0xd2800362 _)
  have h20 : ars x y 10 = amove 13 3 (ars x y 9) :=
    (armStep (ars x y 9) 0xaa0303ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0303ed _)
  have h21 : ars x y 11 = amove 14 2 (ars x y 10) :=
    (armStep (ars x y 10) 0xaa0203ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ee _)
  have h22 : ars x y 12 = abinary (fun a b => (AddWithCarry a (b <<< 0) 0#1).1) (ars x y 11) :=
    (armStep (ars x y 11) 0x8b0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8b0e01a0 _)
  have h23 : ars x y 13 = amove 2 0 (ars x y 12) :=
    (armStep (ars x y 12) 0xaa0003e2 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e2 _)
  have h24 : ars x y 14 = amove 13 2 (ars x y 13) :=
    (armStep (ars x y 13) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h25 : ars x y 15 = amove 14 1 (ars x y 14) :=
    (armStep (ars x y 14) 0xaa0103ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0103ee _)
  have h26 : ars x y 16 = abinary (fun a b => a &&& (b <<< 0)) (ars x y 15) :=
    (armStep (ars x y 15) 0x8a0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8a0e01a0 _)
  have h27 : ars x y 17 = amove 2 0 (ars x y 16) :=
    (armStep (ars x y 16) 0xaa0003e2 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e2 _)
  have h28 : ars x y 18 = aconst 1 5 (ars x y 17) :=
    (armStep (ars x y 17) 0xd28000a1 (by machine_rfl) (by machine_rfl)).trans (step_0xd28000a1 _)
  have h29 : ars x y 19 = amove 13 2 (ars x y 18) :=
    (armStep (ars x y 18) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h30 : ars x y 20 = amove 14 1 (ars x y 19) :=
    (armStep (ars x y 19) 0xaa0103ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0103ee _)
  have h31 : ars x y 21 = abinary (fun a b => (AddWithCarry a (~~~(b <<< 0)) 1#1).1) (ars x y 20) :=
    (armStep (ars x y 20) 0xcb0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0xcb0e01a0 _)
  have h32 : ars x y 22 = amove 1 0 (ars x y 21) :=
    (armStep (ars x y 21) 0xaa0003e1 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e1 _)
  unfold ag at hp ⊢
  simp only [h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32]
  simp [state_simp_rules, minimal_theory, bitvec_rules, amove, abinary, aconst, amov,
    observations, read_gpr] at hp ⊢
  rw [hp.1, hp.2]
  repeat' constructor

private theorem lookup_trace {α β : Type} {f : α → Option β} {ps : List α} {vs : List β}
    (h : ps.mapM f = some vs) (i : Nat) {p : α} (hp : ps[i]? = some p) :
    ∃ v, f p = some v ∧ vs[i]? = some v := by
  induction ps generalizing i vs with
  | nil => simp at hp
  | cons a ps ih =>
    cases ha : f a <;> cases ht : ps.mapM f <;> simp [List.mapM_cons, ha, ht] at h
    subst vs
    cases i with
    | zero =>
      simp at hp
      subst p
      exact ⟨_, ha, rfl⟩
    | succ i => exact ih ht i hp

private theorem agree {α β : Type} {f g : α → Option β} {ps : List α} {vs : List β}
    (h : ps.mapM f = some vs) (k : ps.mapM g = some vs) (p : α) (hp : p ∈ ps) :
    ∃ v, f p = some v ∧ g p = some v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨v, hv, he⟩ := lookup_trace h i hi
  obtain ⟨w, hw, he'⟩ := lookup_trace k i hi
  rw [he] at he'
  cases he'
  exact ⟨_, hv, hw⟩

theorem x64_slots (o : Oracle) (x y : UInt64) (p : Boundary) (hp : p ∈ points) :
    ∃ st s t, ssaState x y p.slot = some st ∧ xs o x y p.xSteps = some (s,t) ∧
      SimulatesRegsX64 xPlan st.regs s.cpu p.live := by
  obtain ⟨v,hv,hx⟩ := agree (ssa_trace x y) (x_trace o x y) p hp
  cases hs : ssaState x y p.slot with
  | none => simp [atSSA, hs] at hv
  | some st =>
    cases hm : xs o x y p.xSteps with
    | none => simp [atX, hm] at hx
    | some pair =>
      obtain ⟨s,t⟩ := pair
      simp [atSSA, hs] at hv
      simp [atX, hm] at hx
      exact ⟨st,s,t,rfl,rfl,v,hv,hx⟩

theorem arm64_slots (x y : UInt64) (p : Boundary) (hp : p ∈ points) :
    ∃ st, ssaState x y p.slot = some st ∧ read_err (ars x y p.aSteps) = .None ∧
      SimulatesRegsArm64 aPlan st.regs (ars x y p.aSteps) p.live := by
  obtain ⟨v,hv,ha⟩ := agree (ssa_trace x y) (arm_trace x y) p hp
  cases hs : ssaState x y p.slot with
  | none => simp [atSSA, hs] at hv
  | some st =>
    simp [atSSA, hs] at hv
    by_cases ok : read_err (ars x y p.aSteps) = .None
    · simp [atArm, ok] at ha
      exact ⟨st,rfl,ok,v,hv,ha⟩
    · simp [atArm, ok] at ha

theorem x_emitted : ∃ w, X64.emitModuleX64 aluModule = some (xCode, w) ∧
    checkNativeModuleX64 aluModule xCode w = true ∧ w.funcs[0]!.alloc = xPlan := by
  refine ⟨((X64.emitModuleX64 aluModule).map Prod.snd).getD default, ?_, ?_, ?_⟩ <;> machine_rfl

theorem arm_emitted : ∃ w, Arm64.emitModuleArm64 aluModule = some (aCode, w) ∧
    checkNativeModuleArm64 aluModule aCode w = true ∧ w.funcs[0]!.alloc = aPlan := by
  refine ⟨((Arm64.emitModuleArm64 aluModule).map Prod.snd).getD default, ?_, ?_, ?_⟩ <;> machine_rfl

private def beforeRet : Boundary := ⟨7, 11, 22, [9]⟩

private theorem last_value {f : Boundary → Option (List (BitVec 64))} {x y : UInt64}
    (h : points.mapM f = some (observations x.toBitVec y.toBitVec)) :
    f beforeRet = some [(result x y).toBitVec] := by
  obtain ⟨v, hv, he⟩ := lookup_trace h 7 (p := beforeRet) rfl
  exact hv.trans he.symm

private theorem x64_exit {m : Option (State × Nat)} {v : BitVec 64}
    (value : m.map (fun p => [p.1.cpu.gpr.rax]) = some [v])
    (ret : m.map (fun p => (p.1.cpu.rip, p.1.cpu.gpr.rsp, p.2)) = some (0x100, 0x12000, 2)) :
    ∃ s, m = some (s, 2) ∧ s.cpu.gpr.rax = v ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  cases m with
  | none => contradiction
  | some pair =>
    obtain ⟨s,t⟩ := pair
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at value ret
    exact ⟨s, by rw [ret.2.2], value, ret.1, ret.2.1⟩

/-- The epilogue moves the live return value to RAX
    and returns to the address stored on the entry stack. -/
theorem x64_ret (o : Oracle) (x y : UInt64) :
    ∃ s, xs o x y 13 = some (s, 2) ∧ s.cpu.gpr.rax = (result x y).toBitVec ∧
      s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  have raw : (xs o x y 13).map (fun p => [p.1.cpu.gpr.rax]) =
      let a := x.toBitVec
      let b := y.toBitVec
      some [(((27 + (a &&& a) + 0) &&& b) - 5) - 0] := by machine_rfl
  have ret : (xs o x y 13).map (fun p => (p.1.cpu.rip, p.1.cpu.gpr.rsp, p.2)) =
      some (0x100, 0x12000, 2) := by machine_rfl
  refine x64_exit (raw.trans ?_) ret
  simp [result]
  rw [BitVec.add_comm (27#64)]

theorem arm64_ret (x y : UInt64) :
    read_err (ars x y 24) = .None ∧ read_gpr 64 0 (ars x y 24) = (result x y).toBitVec ∧
      read_pc (ars x y 24) = 0x100 ∧ read_gpr 64 31 (ars x y 24) = 0x12000 := by
  have reg : atArm x y beforeRet = some [ag x y 22 1] := by machine_rfl
  have equal := reg.symm.trans (last_value (arm_trace x y))
  have ret : read_gpr 64 0 (ars x y 24) = amov (ag x y 22 1) := by machine_rfl
  simp only [Option.some.injEq, List.cons.injEq, and_true] at equal
  refine ⟨by machine_rfl, ?_, by machine_rfl, by machine_rfl⟩
  rw [ret, equal]
  simp [amov]

/-! ## From prefixes to individual slot transitions -/

private theorem segment_x {o : Oracle} {x y : UInt64} {i j t u : Nat} {s s' : State}
    (hi : xs o x y i = some (s,t)) (hj : xs o x y j = some (s',u)) (le : i ≤ j) :
    runX64Steps baseProfile o (j-i) s t = some (s',u) := by
  unfold xs at hi hj
  have h := runX64Steps_add baseProfile o i (j-i) (x64Entry xCode x y) 0
  rw [Nat.add_sub_of_le le, hi, hj] at h
  exact h.symm

private theorem segment_a (x y : UInt64) {i j : Nat} (le : i ≤ j) :
    runArm64Steps (j-i) (ars x y i) = ars x y j := by
  unfold ars
  rw [← runArm64Steps_add, Nat.add_sub_of_le le]

private theorem segment_ssa {x y : UInt64} {i : Nat} {st st' : ExecState}
    (hi : ssaState x y i = some st) (hj : ssaState x y (i+1) = some st') :
    stepState aluModule st = some (.next st') := by
  rw [ssaState, hi] at hj
  cases h : stepState aluModule st with
  | none => simp [h] at hj
  | some out =>
    cases out <;> simp [h] at hj
    rw [hj]

private theorem forward_counts {p q : Boundary} (hp : p ∈ points) (hq : q ∈ points)
    (h : q.slot = p.slot + 1) : p.xSteps < q.xSteps ∧ p.aSteps < q.aSteps := by
  have ok : (points.all fun a => points.all fun b =>
      b.slot != a.slot + 1 || (a.xSteps < b.xSteps && a.aSteps < b.aSteps)) = true := by
    machine_rfl
  have pair := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq
  simpa [h] using pair

/-- Every MOV, AND, MOV-immediate, ADD and SUB in the body is simulated
    by a nonempty run between consecutive boundaries. This includes the
    move through the scratch register for the noncommutative subtraction. -/
theorem body_slot_simulates (o : Oracle) (x y : UInt64) (p q : Boundary)
    (hp : p ∈ points) (hq : q ∈ points) (h : q.slot = p.slot + 1) :
    ∃ st st' s s' t u,
      ssaState x y p.slot = some st ∧ stepState aluModule st = some (.next st') ∧
      xs o x y p.xSteps = some (s,t) ∧ SimulatesRegsX64 xPlan st.regs s.cpu p.live ∧
      SimulatesRegsArm64 aPlan st.regs (ars x y p.aSteps) p.live ∧
      runX64Steps baseProfile o (q.xSteps - p.xSteps) s t = some (s',u) ∧
      runArm64Steps (q.aSteps - p.aSteps) (ars x y p.aSteps) = ars x y q.aSteps ∧
      read_err (ars x y q.aSteps) = .None ∧
      SimulatesRegsX64 xPlan st'.regs s'.cpu q.live ∧
      SimulatesRegsArm64 aPlan st'.regs (ars x y q.aSteps) q.live := by
  obtain ⟨st,s,t,hs,hx,sx⟩ := x64_slots o x y p hp
  obtain ⟨st',s',u,hs',hx',sx'⟩ := x64_slots o x y q hq
  obtain ⟨a,ha,_,sa⟩ := arm64_slots x y p hp
  obtain ⟨b,hb,ok,sa'⟩ := arm64_slots x y q hq
  cases Option.some.inj (ha.symm.trans hs)
  cases Option.some.inj (hb.symm.trans hs')
  obtain ⟨ltx,lta⟩ := forward_counts hp hq h
  rw [h] at hs'
  exact ⟨_,_,_,_,_,_,hs, segment_ssa hs hs', hx, sx, sa,
    segment_x hx hx' (Nat.le_of_lt ltx), segment_a x y (Nat.le_of_lt lta), ok, sx', sa'⟩

/-- Starting at the actual return slot, both epilogues consume the
    corresponding machine state and deliver the same scalar to the caller. -/
theorem return_slot_simulates (o : Oracle) (x y : UInt64) :
    ∃ st s t final,
      ssaState x y 7 = some st ∧
      stepState aluModule st = some (.returned (result x y) #[] []) ∧
      xs o x y 11 = some (s,t) ∧ runX64Steps baseProfile o 2 s t = some (final,2) ∧
      final.cpu.gpr.rax = (result x y).toBitVec ∧ final.cpu.rip = 0x100 ∧
      read_gpr 64 0 (runArm64Steps 2 (ars x y 22)) = (result x y).toBitVec ∧
      read_pc (runArm64Steps 2 (ars x y 22)) = 0x100 := by
  obtain ⟨st,s,t,hs,hx,_⟩ := x64_slots o x y beforeRet (by simp [points, beforeRet])
  have ev : (ssaState x y 7).bind (stepState aluModule) = evalModule 8 aluModule [x,y] #[] := by
    machine_rfl
  change ssaState x y 7 = some st at hs
  rw [hs, eval_alu] at ev
  obtain ⟨final,hf,reg,pc,_⟩ := x64_ret o x y
  have arm := arm64_ret x y
  exact ⟨st,s,t,final,hs,ev,hx,segment_x hx hf (by decide),reg,pc,arm.2.1,arm.2.2.1⟩

end Scalar
open Scalar

/-- Forward execution from ABI entry through RET, with no restriction on either
    argument or on the oracle stream. -/
theorem native_x64_straightline_alu_simulates (o : Oracle) (x y v : UInt64)
    (ev : evalModule 8 aluModule [x,y] #[] = some (.returned v #[] [])) :
    ∃ s, runX64Steps baseProfile o 13 (x64Entry xCode x y) 0 = some (s,2) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  rw [eval_alu] at ev
  cases ev
  exact x64_ret o x y

theorem native_arm64_straightline_alu_simulates (x y v : UInt64)
    (ev : evalModule 8 aluModule [x,y] #[] = some (.returned v #[] [])) :
    let s := runArm64Steps 24 (armEntry aCode x y)
    read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧
      read_pc s = 0x100 ∧ read_gpr 64 31 s = 0x12000 := by
  rw [eval_alu] at ev
  cases ev
  exact arm64_ret x y


end Sinter.Cert
