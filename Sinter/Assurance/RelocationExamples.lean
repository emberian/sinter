/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.Relocation
import Sinter.Assurance.OpenCallback

/-! Move the identity dispatcher from slot zero to slot two, its
client from one to zero, and a suspended ordinary caller from two
to one. The result register remains live in its resumed observation. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.Relocation
open Ir Cert Cert.CompositionalLink Cert.LogicalRelation Cert.Relocation
open Cert.LogicalRelation.Example (identityCode papWorld)
open Opt.RuntimeSlice Opt.RuntimeSlice.Embedding

def relay (i : UInt16) : SinterFunc :=
  SinterFunc.ofSlots "relay" 2 .i64 #[.i64,.i64,.tok] #[⟨0,1,0,2,2⟩]
    #[.tailCall i 0 2 2] #[0,1]

def caller (i : UInt16) : SinterFunc :=
  SinterFunc.ofSlots "caller" 2 .i64 #[.i64,.i64,.tok,.i64,.tok] #[⟨0,4,0,2,2⟩]
    #[.observePt 11 2,.call .i64 3 4 i 0 2 2,.observePt 12 4,.ret .i64 3 4] #[0,1]

def order (withCaller : Bool) (i : UInt16) : UInt16 :=
  if i = 0 then 2 else if i = 1 then 0 else if withCaller && i == 2 then 1 else 65535

def original : SinterModule := {funcs := #[identityCode,relay 0,caller 1],entryFunc := 2}

def moved : SinterModule := {funcs := #[relay 2,caller 0,identityCode],entryFunc := 0}

private theorem identity_row (extra : Bool) : Row (order extra) identityCode identityCode := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have dec : identityCode.decodeAllSlots = some [.ret .i64 1 2] := rfl
  intro pc
  rw [SinterFunc.getSlot?_eq_getElem? dec,← List.getElem?_map]
  rfl

private theorem relay_row (extra : Bool) : Row (order extra) (relay 2) (relay 0) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have dec (i) : (relay i).decodeAllSlots = some [.tailCall i 0 2 2] := rfl
  intro pc
  rw [SinterFunc.getSlot?_eq_getElem? (dec 2),SinterFunc.getSlot?_eq_getElem? (dec 0),
    ← List.getElem?_map]
  rfl

private theorem caller_row : Row (order true) (caller 0) (caller 1) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  have dec (i) : (caller i).decodeAllSlots = some [.observePt 11 2,.call .i64 3 4 i 0 2 2,
      .observePt 12 4,.ret .i64 3 4] := rfl
  intro pc
  rw [SinterFunc.getSlot?_eq_getElem? (dec 0),SinterFunc.getSlot?_eq_getElem? (dec 1),
    ← List.getElem?_map]
  rfl

theorem place : Embedding (order true) original moved := by
  intro i
  by_cases hz : i = 0
  · subst i; exact .inr ⟨by decide,by decide,identity_row true⟩
  by_cases ho : i = 1
  · subst i; exact .inr ⟨by decide,by decide,relay_row true⟩
  by_cases ht : i = 2
  · subst i; exact .inr ⟨by decide,by decide,caller_row⟩
  left
  simp only [order,hz,ho,beq_eq_false_iff_ne.mpr ht,Bool.and_false,↓reduceIte,Bool.false_eq_true]
  change ¬65535 < 3 ∧ ¬i.toNat < 3
  have z : i.toNat ≠ 0 := fun h => hz (UInt16.toNat_inj.mp h)
  have o : i.toNat ≠ 1 := fun h => ho (UInt16.toNat_inj.mp h)
  have t : i.toNat ≠ 2 := fun h => ht (UInt16.toNat_inj.mp h)
  omega

/-- A verified two-row callback subsystem is embedded in the same
table. No premise about the new ordinary caller is needed. -/
theorem subsystem : Embedding (order false) OpenCallback.code moved := by
  intro i
  by_cases hz : i = 0
  · subst i; exact .inr ⟨by decide,by decide,identity_row false⟩
  by_cases ho : i = 1
  · subst i; exact .inr ⟨by decide,by decide,relay_row false⟩
  left
  simp only [order,hz,ho,Bool.false_and,↓reduceIte,Bool.false_eq_true]
  change ¬65535 < 3 ∧ ¬i.toNat < 2
  have z : i.toNat ≠ 0 := fun h => hz (UInt16.toNat_inj.mp h)
  have o : i.toNat ≠ 1 := fun h => ho (UInt16.toNat_inj.mp h)
  omega

theorem contract (t : Ty) :
    Linked (language OpenCallback.lang (closedEnv moved) (order false)) moved
      (boundary (order false) (OpenCallback.spec t OpenCallback.relayABI)) := by
  apply Cert.Relocation.linked (C := OpenCallback.lang) subsystem _ (OpenCallback.link t).2
  change (∃ f, some identityCode = some f ∧ f.name = "__sinter_apply_1") ↔
    (∃ f, some identityCode = some f ∧ f.name = "__sinter_apply_1")
  rfl

theorem callback (marker x : UInt64) :
    ∃ u us vs v a b k n last snaps,
      evalModule 2 moved [marker,128] papWorld.views = some (.returned u us snaps) ∧
      evalModule k {moved with entryFunc := 2} [u,128] us = some (.returned v vs a) ∧
      evalModule n {moved with entryFunc := 2} [v,x] vs = some (.returned x last b) := by
  obtain ⟨u,us,vs,v,a,b,k,n,last,snaps,first,second,third⟩ := OpenCallback.execute marker x
  refine ⟨u,us,vs,v,a.map (snap (order false)),b.map (snap (order false)),k,n,last,
    snaps.map (snap (order false)),?_,?_,?_⟩
  · rw [subsystem.eval rfl,first]; rfl
  · exact (subsystem.export_eval 0 k [u,128] us).trans (by rw [second]; rfl)
  · exact (subsystem.export_eval 0 n [v,x] vs).trans (by rw [third]; rfl)

theorem resumed (x y : UInt64) (vs : Array ArenaView) :
    checkModuleWf original = true ∧ checkModuleWf moved = true ∧
    evalModule 6 {moved with entryFunc := 1} [x,y] vs =
      some (.returned y vs [⟨11,1,0,0,#[x,y,0,0,0]⟩,⟨12,1,0,2,#[x,y,0,y,0]⟩]) := by
  have run : evalModule 6 original [x,y] vs =
      some (.returned y vs [⟨11,2,0,0,#[x,y,0,0,0]⟩,⟨12,2,0,2,#[x,y,0,y,0]⟩]) := by
    rw [evalModule_eq_indexed]
    witness_refl
  refine ⟨by witness_refl,by witness_refl,?_⟩
  exact (place.export_eval 2 6 [x,y] vs).trans ((congrArg (Option.map (outcome (order true))) run).trans rfl)

private def first : SinterFunc :=
  SinterFunc.ofSlots "first" 2 .i64 #[.i64,.i64,.tok] #[⟨0,1,0,2,2⟩]
    #[.ret .i64 0 2] #[0,1]

private def wrong : SinterModule := {funcs := #[relay 1,first,identityCode],entryFunc := 0}

/-- A stale edge can still hit a valid same-arity worker. No slot
mapping preserving the exported entry can justify this wiring. -/
theorem tooth_wrong_target (x y : UInt64) (vs : Array ArenaView) :
    checkModuleWf wrong = true ∧
    evalModule 2 wrong [x,y] vs = some (.returned x vs []) ∧
    evalModule 2 moved [x,y] vs = some (.returned y vs []) ∧
    ¬∃ ρ, Embedding ρ OpenCallback.code wrong ∧ ρ OpenCallback.code.entryFunc = wrong.entryFunc := by
  refine ⟨by witness_refl,?_,?_,?_⟩
  · rw [evalModule_eq_indexed]; witness_refl
  · rw [evalModule_eq_indexed]; witness_refl
  rintro ⟨ρ,map,entry⟩
  have eq := map.eval entry 2 [0,1] #[]
  have a : evalModule 2 wrong [0,1] #[] = some (.returned 0 #[] []) := by witness_refl
  have b : evalModule 2 OpenCallback.code [0,1] #[] = some (.returned 1 #[] []) := by witness_refl
  rw [a,b] at eq
  have bad : (0 : UInt64) = 1 := (StepOutcome.returned.inj (Option.some.inj eq)).1
  contradiction

end Sinter.Assurance.Relocation
