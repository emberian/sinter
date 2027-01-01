-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDischarge

set_option autoImplicit false
namespace DischargeTest
open Lean Meta Sinter.Elab.ObservationDischarge

structure Positive (x : Nat) : Prop where
  ok : 0 < x
structure Bound (x : Nat) : Prop where
  ok : 0 < x
structure Ready (x : Nat) : Prop where
  ok : 0 < x

@[sinter_supply] theorem ready (x : Nat) (h : Bound x) : Ready x := ⟨h.ok⟩
@[sinter_supply] theorem bound (x : Nat) (h : Positive x) : Bound x := ⟨h.ok⟩

open Lean.Elab.Tactic in
elab "prove_registered" : tactic => do
  let g ← getMainGoal
  withMainContext do
    let ans ← solve (← g.getType) 32
    let some pf := ans.proof | throwError "search left {ans.missing.toList}"
    g.assign pf
    replaceMainGoal []

-- The only visible fact is the bottom of the chain. Have Lean kernel
-- check the actual proof produced by solve.
example (x : Nat) (h : Positive x) : Ready x := by prove_registered
example (x : Nat) : x + 0 = x := by prove_registered
example : 7 < (13 : Nat) := by prove_registered

open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let target := mkApp (mkConst ``Ready) x
    let p := mkApp (mkConst ``Positive) x
    let unknown ← solve target 20
    unless unknown.proof.isNone && unknown.missing == #[p] &&
      unknown.remaining == 15 && !unknown.exhausted &&
      unknown.used == #[``ready,``bound] do
      throwError "expected one leaf, got {unknown.missing.toList} {unknown.remaining}"
    withLocalDeclD `fact p fun _ => do
      let noneLeft ← solve target 0
      unless noneLeft.exhausted && noneLeft.remaining == 0 && noneLeft.proof.isNone do
        throwError "spent budget zero"
      let short ← solve target 7
      unless short.exhausted && short.proof.isNone && short.remaining == 0 do
        throwError "stopped before charging the local proof edge"
      let complete ← solve target 8
      unless complete.proof.isSome && !complete.exhausted && complete.remaining == 0 &&
          complete.used == #[``ready,``bound] && complete.missing.isEmpty do
        throwError "expected success on the final unit"
    let gone ← solve target 20
    unless gone.proof.isNone && gone.missing == #[p] do
      throwError "discharged with a stale local assumption"
  let bad ← mkEq (mkNatLit 2) (mkNatLit 3)
  let falseAnswer ← solve bad 20
  unless falseAnswer.proof.isNone && falseAnswer.missing == #[bad] && !falseAnswer.exhausted do
    throwError "accepted false closed premise"
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let unresolved ← solve (← mkEq m (mkNatLit 5)) 20
  unless unresolved.proof.isNone && unresolved.missing.isEmpty && !(← m.mvarId!.isAssigned) do
    throwError "assigned the caller's metavariable"

structure Converges (x : Nat) : Prop where
  ok : 0 < x
@[sinter_supply] theorem loop (x : Nat) (h : Converges x) : Converges x := h

open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let root := mkApp (mkConst ``Converges) x
    let cyclic ← solve root 20
    unless cyclic.proof.isNone && cyclic.missing == #[root] && cyclic.used.isEmpty &&
        cyclic.remaining == 17 && !cyclic.exhausted do
      throwError "cycle should consume a provider edge and two visits"

-- A failing provider before the independent proof must not poison it.
@[sinter_supply] theorem zBase (x : Nat) (h : Positive x) : Converges x := ⟨h.ok⟩
example (x : Nat) (h : Positive x) : Converges x := by prove_registered

structure Wants (x y : Nat) : Prop where
  left : Positive x
  right : Positive y

@[sinter_supply] theorem conjunction (x y : Nat)
    (a : Positive x) (b : Positive y) : Wants x y := ⟨a,b⟩

open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x =>
    withLocalDeclD `y (mkConst ``Nat) fun y => do
      let target := mkApp2 (mkConst ``Wants) x y
      let result ← solve target 10
      unless result.missing == #[mkApp (mkConst ``Positive) x, mkApp (mkConst ``Positive) y] do
        throwError "lost a sibling premise"
      let sameLeaf ← solve (mkApp2 (mkConst ``Wants) x x) 10
      unless sameLeaf.missing.size == 1 do
        throwError "duplicated repeated premise"

def Valid (n k : Nat) : Prop := k < n
@[sinter_supply] theorem validWrap (n x : Nat) : Valid (n+1) (x%(n+1)) :=
  Nat.mod_lt x (Nat.succ_pos n)
@[sinter_supply] theorem validNext (n i : Nat) (h : Valid n i) : Valid (n+1) (i+1) :=
  Nat.succ_lt_succ h

example (x n : Nat) : Valid (n+1) (x%(n+1)) := by prove_registered
example : Valid 3 1 := by prove_registered
example (x : Nat) : Valid 8 (x%8) := by prove_registered
example (x n : Nat) : Valid (n+2) (x%(n+1)+1) := by prove_registered
example (n x : Nat) (h : x < n) : Valid n x := by prove_registered

-- Both rules occupy the same bucket. A failed conclusion match costs
-- one edge even though the second rule proves the goal with no premises.
structure Pulse (x : Nat) : Prop where
  ok : True
@[sinter_supply] theorem firstZero : Pulse 0 := ⟨True.intro⟩
@[sinter_supply] theorem secondOne : Pulse 1 := ⟨True.intro⟩

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let g := mkApp (mkConst ``Pulse) (mkNatLit 1)
  let a ← solve g 2
  let b ← solve g 3
  unless a.exhausted && a.proof.isNone && a.remaining == 0 &&
      !b.exhausted && b.proof.isSome && b.remaining == 0 && b.used == #[``secondOne] do
    throwError "expected one rejected edge and one selected edge"

structure Unbounded (x : Nat) : Prop where
  ok : x = 0
@[sinter_supply] theorem grows (x : Nat) (h : Unbounded (x+1)) : Unbounded x :=
  False.elim (Nat.succ_ne_zero _ h.ok)

open Lean.Elab.Command in
run_cmd liftTermElabM do
  withLocalDeclD `x (mkConst ``Nat) fun x => do
    let root := mkApp (mkConst ``Unbounded) x
    let a ← solve root 9
    unless a.exhausted && a.remaining == 0 && a.proof.isNone && a.missing == #[root] do
      throwError "did not stop a growing search at the declared budget"
    let b ← solve root 500
    unless b.exhausted && b.remaining > 0 && b.proof.isNone do
      throwError "independent depth cap did not bound the search"
    let target := mkApp2 (mkConst ``Wants) x (mkNatLit 0)
    let c ← solve target 3
    unless c.exhausted && c.proof.isNone && c.missing == #[target] do
      throwError "reported only the first of several needed conditions"

-- Expensive definitional equality must be reported as exhausted, not
-- turn a bounded query into an elaboration failure for the whole file.
private def slow (x : Nat) := (List.replicate x (2 : Nat)).reverse.length
set_option maxRecDepth 512 in
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let n := mkNatLit 50000
  let goal ← mkEq (mkApp (mkConst ``slow) n) n
  let result ← solve goal 32
  unless result.proof.isNone && result.exhausted && result.missing == #[goal] do
    throwError "expected a bounded reduction failure"

end DischargeTest

namespace SharedSubproof
open Lean Meta Sinter.Elab.ObservationDischarge
structure Chain (n : Nat) : Prop where
  valid : True
@[sinter_supply] theorem initial : Chain 0 := ⟨trivial⟩
@[sinter_supply] theorem step (n : Nat) (a b : Chain n) : Chain (Nat.succ n) :=
  ⟨(And.intro a.valid b.valid).left⟩
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let goal := mkApp (mkConst ``Chain) (mkNatLit 16)
  let a ← solve goal 72
  unless a.proof.isSome && a.reused == 16 && !a.exhausted do
    throwError "expected 16 table hits, got {a.reused}, remaining {a.remaining}"
  let b ← solve goal 1
  unless b.exhausted && b.proof.isNone do throwError "a local proof escaped its query"
end SharedSubproof
