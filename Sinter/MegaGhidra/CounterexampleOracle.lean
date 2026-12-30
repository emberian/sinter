/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.AlgebraicCleanAndRepIso

/-! An executable certificate for reified specifications, and a separate
bounded differential runner for arbitrary pure Lean functions. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra.Oracle
open Core Ir

deriving instance DecidableEq for Edge, Source, Assign, Atom, Linear

-- The machine lifters have no indirect branch. Fail closed on switches
-- and opaque continuations instead of treating them as equal placeholders.
private inductive Key where
  | step (a : Atom)
  | effect (op : SinterSlot)
  | linear (l : Linear)
  | seq (a b : Key)
  | branch (c : VReg) (a b : Key) (outs : Array VReg)
  | join (l : UInt16) (a b : Key)
  | loop (h : UInt16) (ps xs : Array VReg) (body : Key) (outs : Array VReg)
  | letVal (e : Expr) (body : Key)
  deriving DecidableEq

private def Key.region : Key → SRegion
  | .step a => .step a
  | .effect o => .effect o
  | .linear l => .linear l
  | .seq a b => .seq a.region b.region
  | .branch c a b os => .branch c a.region b.region os
  | .join l a b => .join l a.region b.region
  | .loop h ps xs a os => .loop h ps xs a.region os
  | .letVal e a => .letVal e a.region

private def key : (r : SRegion) → Option {k : Key // k.region = r}
  | .step a => some ⟨.step a,rfl⟩
  | .effect o => some ⟨.effect o,rfl⟩
  | .linear l => some ⟨.linear l,rfl⟩
  | .seq a b => do
    let x ← key a
    let y ← key b
    return ⟨.seq x.val y.val,by simp [Key.region,x.property,y.property]⟩
  | .branch c a b os => do
    let x ← key a
    let y ← key b
    return ⟨.branch c x.val y.val os,by simp [Key.region,x.property,y.property]⟩
  | .join l a b => do
    let x ← key a
    let y ← key b
    return ⟨.join l x.val y.val,by simp [Key.region,x.property,y.property]⟩
  | .loop h ps xs a os => do
    let x ← key a
    return ⟨.loop h ps xs x.val os,by simp [Key.region,x.property]⟩
  | .letVal e a => do
    let x ← key a
    return ⟨.letVal e x.val,by simp [Key.region,x.property]⟩
  | _ => none

/-- Compare the complete normalized trees, including effects and edges.
Interned IDs are local to their own graph and cannot be compared directly. -/
def agrees (width : Nat) (r spec : SRegion) : Bool :=
  match key (elaborateRegion width r), key (elaborateRegion width spec) with
  | some x, some y => decide (x.val = y.val)
  | _, _ => false

theorem agrees_sound {width : Nat} {r spec : SRegion} (proof : agrees width r spec)
    (m : SinterModule) (ρ : Cache) (fuel : Nat) (s : ExecState) (sz : s.regs.size = width) :
    evalRegion m ρ r fuel s = evalRegion m ρ spec fuel s := by
  unfold agrees at proof
  split at proof
  · rename_i x y _ _
    have h := x.property.symm.trans ((congrArg Key.region (of_decide_eq_true proof)).trans y.property)
    subst width
    rw [← elaborateRegion_ok m r, ← elaborateRegion_ok m spec, h]
  · contradiction

theorem verifies_cfg {g : Graph} {spec : SRegion}
    (proof : agrees g.func.numRegs.toNat (liftFunc g.func) spec)
    (fuel : Nat) (s : ExecState) (cur : Current g.func g.program s)
    (en : Entry g.func s) (id : s.blkId = 0) (sz : s.regs.size = g.func.numRegs.toNat) :
    finish g.program (evalRegion g.program emptyCache spec fuel s) =
      runSteps fuel g.program s := by
  rw [← agrees_sound proof _ _ _ _ sz]
  exact (lift_ok g.func cur en id fuel emptyCache).done

structure Input where
  regs : Array UInt64 := #[]
  bytes : ByteArray := ByteArray.empty
  mask : UInt64 := 0

def Input.pool (p : PoolState) : Input := ⟨#[],p.bytes,31⟩

def Input.state (v : Input) (g : Graph) : ExecState :=
  let mem := if v.bytes.size == 0 then #[] else
    #[ArenaView.mk 0 v.mask (v.mask+1) (v.bytes ++ ⟨Array.replicate 16 0⟩)]
  g.initial v.regs mem

/-- Report PCs in the source ISA's units. Coalesce lowering temporaries
without coalescing consecutive traversals of a self edge. -/
def trace (g : Graph) : Nat → ExecState → List Nat
  | 0,_ => []
  | k+1,s =>
    let pc := g.origins[s.pc.toNat]?.getD s.pc.toNat
    match stepState g.program s with
    | some (.next t) =>
      if t.pc == s.pc + 1 && g.origins[t.pc.toNat]? == some pc then trace g k t
      else pc :: trace g k t
    | _ => [pc]

inductive Observation where
  | value (v : UInt64)
  | trap (code : UInt32)
  deriving Repr, BEq

structure Witness where
  input : Input
  binary : Observation
  conjectured : Observation
  pcs : List Nat
  divergence : Option Nat

def Witness.describe (w : Witness) : String :=
  s!"input = {reprStr w.input.bytes.data}, regs = {reprStr w.input.regs}, binary = {reprStr w.binary}, conjectured_spec = {reprStr w.conjectured}, pcs = {reprStr w.pcs}, divergence = {reprStr w.divergence}"

inductive Verdict where
  | refuted (w : Witness)
  | bounded (tested : Nat)
  | unknown (completed : Nat)

private def divergence : List Nat → List Nat → Option Nat
  | [],_ => none
  | x::xs,[] => some x
  | x::xs,y::ys => if x == y then divergence xs ys else some x

/-- A checker returns the observed and required values on failure.
An opaque spec has no internal PCs, so the output comparison is at RET.
A reified reference can additionally supply its expected path. -/
def check (g : Graph) (fuel : Nat) (inputs : List Input)
    (judge : Input → Observation → Array ArenaView → Option (Observation × Observation))
    (reference : Input → List Nat := fun _ => []) : Verdict := Id.run do
  let mut completed := 0
  for v in inputs do
    if v.bytes.size != 0 && v.mask.toNat ≥ v.bytes.size then continue
    let s := v.state g
    let some out := g.run fuel s | continue
    let some (obs,mem) := (match out with
      | .returned x a _ => some (Observation.value x,a)
      | .trapped x a _ => some (.trap x,a)
      | .next _ => none) | continue
    if let some (actual,want) := judge v obs mem then
      let pcs := trace g fuel s
      let path := reference v
      let atPc := if path.isEmpty then pcs.getLast? else (divergence pcs path).orElse fun _ => pcs.getLast?
      return .refuted ⟨v,actual,want,pcs,atPc⟩
    completed := completed+1
  if completed == 0 || completed != inputs.length then return .unknown completed
  return .bounded completed

def differential (g : Graph) (fuel : Nat) (inputs : List Input)
    (spec : Input → Observation) (reference : Input → List Nat := fun _ => []) : Verdict :=
  check g fuel inputs (fun v obs _ =>
    let want := spec v
    if obs == want then none else some (obs,want)) reference

def invariant (g : Graph) (fuel : Nat) (inputs : List Input)
    (holds : Input → Observation → Array ArenaView → Bool) : Verdict :=
  check g fuel inputs fun v obs mem =>
    if holds v obs mem then none else some (.value 0,.value 1)

/-- Exhaustive for a finite scalar interval specified by the analyst. -/
def interval (g : Graph) (fuel lo count : Nat) (encode : UInt64 → Input)
    (spec : Input → Observation) : Verdict :=
  if lo + count > 2^64 then .unknown 0
  else differential g fuel ((List.range count).map fun i => encode (lo+i).toUInt64) spec

private def random (seed : UInt64) : UInt64 :=
  seed * 6364136223846793005 + 1442695040888963407

def vectors (count : Nat) (seed : UInt64 := 1) : List Input := Id.run do
  let mut out := #[]
  for x in [0,1,2,9999,10000,10001,0x8000000000000000,0xffffffffffffffff] do
    out := out.push (Input.pool ⟨1000,2000,30,x⟩)
  let mut x := seed
  for _ in [:count] do
    let y := random x
    let fee := random y
    let amount := random fee
    out := out.push (Input.pool ⟨x,y,fee%10001,amount⟩)
    x := random amount
  return out.toList

end Sinter.MegaGhidra.Oracle
