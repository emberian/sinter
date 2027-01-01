-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSharing
import Sinter.Elab.ObservationFinite
import Sinter.Elab.ObservationAbduction
import tests.observations.Reuse

set_option autoImplicit false
namespace SharingCost
open Lean Meta Elab Command Sinter.Elab.ObservationSharing

-- Zeta expansion preserves the proof but can move a whole preparation
-- into a callback. The first client uses the generated recurrence rule.
def prepare (n : Nat) (xs : List Nat) :=
  let a := Array.range n
  (xs.map Nat.succ).foldl (fun s i => s + a[i]?.getD 0) 0
synthesize_recurrence prepare as prepared
example : prepare = prepared := prepared_correct
def regenerated (n : Nat) (xs : List Nat) :=
  xs.foldl (fun s i => s + (Array.range n)[i.succ]?.getD 0) 0
example : regenerated = prepared := rfl

def shared (xs : List Nat) :=
  let total := (xs.map Nat.succ).foldl (fun s i => (s + i) % 7) 0
  xs.foldl (fun s i => (s + i * total) % 19) total
synthesize_recurrence shared as fused
example : shared = fused := fused_correct

-- The payload in the offset lookup asks twice for its argument.
def shifted (n x : Nat) := Reuse.lookup ((n+1)+1) (fun i => x+i*i) (x%(n+1)+1)
synthesize_abductively shifted as direct
example : shifted = direct := direct_correct

private def value (n : Name) : MetaM Expr := do
  let .defnInfo d ← getConstInfo n | throwError "expected definition"
  return d.value

private def inspectCost (source target : Expr) : MetaM Report := do
  let some r := analyze source target | throwError "unexpected cost cutoff"
  return r

run_cmd liftTermElabM do
  for (src,dst,op) in [(``prepare,``prepared,``Array.range),(``shared,``fused,``List.foldl)] do
    let s ← value src
    let t ← value dst
    let expanded ← zetaReduce t
    unless ← isDefEq t expanded do throwError "invalid control"
    let good ← inspectCost s t
    let bad ← inspectCost s expanded
    unless good.penalty == 0 && bad.penalty > 0 && bad.sunk.any (·.1 == op) do
      throwError "wrong callback accounting at {src} {toJson good} {toJson bad}"
  let s ← value ``shifted
  let t ← value ``direct
  let good ← inspectCost s t
  let bad ← inspectCost s (← zetaReduce t)
  unless bad.duplicated.any (·.1 == ``HMod.hMod) && good.sharedAfter > bad.sharedAfter &&
      bad.penalty > good.penalty do
    throwError "missed duplicated index {toJson bad}"

-- Read the old value at a neighboring slot. Using exactly the same
-- slot as the update would let downstream CSE erase the late read.
abbrev State := Array Nat × Nat
def cached (s : State) (i : Nat) : State :=
  let a := s.1
  let x := a[(i+1)%a.size]!
  let b := a.set! i (a[i]!+1)
  (b,s.2 + x)
def live (s : State) (i : Nat) : State :=
  let a := s.1
  let b := a.set! i (a[i]!+1)
  (b,s.2 + a[(i+1)%a.size]!)
example : cached = live := rfl

def varying (n : Nat) (xs : List Nat) :=
  xs.foldl (fun s i => let j := i+1; s + (Array.range j).size) (Array.range n).size
def counts (n : Nat) (xs : List Nat) :=
  xs.foldl (fun s i => s + (i+1)) (Array.range n).size
example : varying = counts := by
  funext n xs
  simp [varying,counts]

def outside (n x : Nat) := let y := x % n; if x < 3 then y else y + 1
def choice (n x : Nat) := if x < 3 then x % n else (x % n) + 1
example : outside = choice := rfl

-- The sink can also be a project-specific producer unknown to the pass.
def table (n : Nat) := (Array.range n).map Nat.succ
def query (n : Nat) (xs : List Nat) :=
  let a := table n
  xs.foldl (fun s i => s + a[i]?.getD 0) 0
def queryFor (n : Nat) (xs : Array Nat) := Id.run do
  let a := table n
  let mut s := 0
  for i in xs do s := s + a[i]?.getD 0
  return s

run_cmd liftTermElabM do
  let a ← value ``cached
  let b ← value ``live
  unless (← inspectCost a b).retained == 1 && (← inspectCost b a).penalty == 0 do
    throwError "wrong update lifetime"
  unless (← inspectCost (← value ``counts) (← value ``varying)).sunk.isEmpty do
    throwError "iteration-dependent preparation counted as invariant"
  unless (← inspectCost (← value ``outside) (← value ``choice)).duplicated.isEmpty do
    throwError "counted disjoint arms twice"
  for n in [``query,``queryFor] do
    let q ← value n
    unless (← inspectCost q (← zetaReduce q)).sunk.any (·.1 == ``table) do
      throwError "ignored a local producer under {n}"
  let mut dag := mkBVar 0
  for _ in [:20] do dag := mkApp2 (mkConst ``Nat.add) dag dag
  let body := mkLambda `x .default (mkConst ``Nat) dag
  unless (analyze a body 400).isNone do throwError "unbounded occurrence traversal"

end SharingCost
