-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDischarge
import tests.observations.Reuse
import tests.observations.Difference

set_option autoImplicit false
namespace TabledTest
open Lean Meta Sinter.Elab.ObservationDischarge
open Sinter.Core.Observation.Difference

open Lean.Elab.Tactic in
elab "tabled_evidence" : tactic => do
  let g ← getMainGoal
  withMainContext do
    let answer ← solveTabled (← g.getType) 128
    let some proof := answer.proof | throwError "unsolved {answer.missing.toList}"
    g.assign proof
    replaceMainGoal []

-- Imported rules, independent of this module's test providers.
theorem fromLibrary (i n : Nat) : Reuse.Valid (n+1+1) (i%(n+1)+1) := by
  tabled_evidence

theorem fromSeed (k i j : Nat) : Fits (push (push (seed k) i) j) := by
  tabled_evidence

structure First (x : Nat) : Prop where ok : 0 < x
structure Second (x : Nat) : Prop where ok : 0 < x
structure Seed (x : Nat) : Prop where ok : 0 < x
structure Both (x : Nat) : Prop where
  a : First x
  b : Second x

@[sinter_supply] theorem combine (x : Nat) (a : First x) (b : Second x) : Both x := ⟨a,b⟩
@[sinter_supply] theorem aFromB (x : Nat) (b : Second x) : First x := ⟨b.ok⟩
@[sinter_supply] theorem bFromA (x : Nat) (a : First x) : Second x := ⟨a.ok⟩
@[sinter_supply] theorem zFromSeed (x : Nat) (s : Seed x) : First x := ⟨s.ok⟩

-- First waits for Second or Seed. Second waits for First. Until
-- Seed is supplied, neither cycle edge may prove its own premise.
theorem cycle (x : Nat) (h : Seed x) : Both x := by tabled_evidence

open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let root := mkApp (mkConst ``Both) x
    withLocalDeclD `seed (mkApp (mkConst ``Seed) x) fun _ => do
      let short ← solve root 13
      unless short.proof.isNone && short.exhausted && short.remaining == 0 do
        throwError "accepted a proof before its last edge"
      let (a,t) ← solveTabledWithStats root 14
      unless a.proof.isSome && a.remaining == 0 && !a.exhausted &&
          t.goals == 4 && t.waits == 5 && t.wakes == 4 && t.lets == 3 &&
          a.used == #[``combine,``zFromSeed,``bFromA] do
        throwError "late answer did not reach the whole cycle {repr t} {a.remaining} {a.used}"
    let gone ← solve root 100
    unless gone.proof.isNone && !gone.exhausted && gone.missing == #[mkApp (mkConst ``Seed) x] do
      throwError "a cycle closed without evidence"

structure Expands (x : Nat) : Prop where ok : True
@[sinter_supply] theorem aLarger (x : Nat) (h : Expands (x+1)) : Expands x := ⟨h.ok⟩

-- Without a base, growth is a cutoff, never evidence of impossibility.
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let a ← solveTabled (mkApp (mkConst ``Expands) (mkNatLit 0)) 500
  unless a.exhausted && a.proof.isNone do throwError "expected growth cutoff"

@[sinter_supply] theorem zFinite (x : Nat) : Expands x := ⟨trivial⟩
theorem finiteFirst (x : Nat) : Expands x := by tabled_evidence

-- An infinite first alternative used to starve the next provider.
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let g := mkApp (mkConst ``Expands) (mkNatLit 0)
  let fair ← solveTabled g 4
  unless fair.proof.isSome &&
      !fair.exhausted && fair.remaining == 0 && fair.used == #[``zFinite] do
    throwError "starvation under an unbounded provider"

-- A 24-level diamond would contain over 33 million provider calls
-- after naive tree expansion. Demand one shared subproof at each level.
structure Diamond (n : Nat) : Prop where ok : True
@[sinter_supply] theorem beginAtZero : Diamond 0 := ⟨trivial⟩
@[sinter_supply] theorem diamondStep (n : Nat) (x y : Diamond n) : Diamond (Nat.succ n) :=
  ⟨(And.intro x.ok y.ok).left⟩
theorem compact : Diamond 24 := by tabled_evidence
private def countLets : Expr → Nat
  | .letE _ _ _ body _ => 1 + countLets body
  | _ => 0
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let (a,t) ← solveTabledWithStats (mkApp (mkConst ``Diamond) (mkNatLit 24)) 98
  let some pf := a.proof | throwError "missing diamond proof"
  unless a.reused == 24 && t.lets == 24 && countLets pf == 24 &&
      t.goals == 25 && a.used.size == 25 && !a.exhausted do
    throwError "lost sharing {repr t} {a.reused} {countLets pf}"

-- A vacuous closed blocker must not obscure a useful open premise.
structure Guard (x : Nat) : Prop where ok : 0 < x
@[sinter_supply] theorem aFalse (x : Nat) (h : False) : Guard x := h.elim
@[sinter_supply] theorem zUseful (x : Nat) (h : Seed x) : Guard x := ⟨h.ok⟩
open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let g := mkApp (mkConst ``Guard) x
    let a ← solve g 20
    unless a.missing == #[mkApp (mkConst ``Seed) x] && a.used == #[``zUseful] do
      throwError "a closed blocker obscured the open route"

#print axioms cycle
#print axioms compact
end TabledTest
