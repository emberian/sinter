/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ScopedAeGraph

/-! Run with `lake env lean --run tests/ScopedEpoch.lean`. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Core Sinter.Core.ScopedAeGraph

-- Forgetting a fragment must never be confused with an empty write set.
example (g : Scope) (s : PureSea) (r : SRegion) :
    (pack g s r).next = g.clobber (footprint r) := rfl

-- Clock ticks are exact even for writes with no earlier observers.
example (g : Scope) (r : VReg) (h : g.epoch.bound ≤ r.toNat) :
    let e := (g.clobber (writes r)).epoch
    e.changed = g.epoch.changed ∧ e.now = g.epoch.now + 1 := by
  change (g.epoch.bump r).changed = g.epoch.changed ∧ (g.epoch.bump r).now = g.epoch.now + 1
  simp [Epoch.bump, Nat.not_lt.mpr h]

example (g : Scope) (r : VReg) (h : r.toNat < g.epoch.bound) :
    (g.clobber (writes r)).epoch.age r = g.epoch.now + 1 := by
  change (g.epoch.bump r).age r = g.epoch.now + 1
  simp [age_bump,h]

private def plus (r : VReg) : Expr := .imm .add64 r 1

-- A new high input is above the old support. The *next* write to that
-- input must still invalidate the low destination. A sibling retains it.
private def scenario (r : VReg) : Bool :=
  let root := initial 65536
  let pre := root.clobber (writes r)
  let withLow := pre.record 2 (plus 0) 1
  let untouched := withLow.clobber (writes r)
  let withHigh := untouched.record 1 (plus r) 2
  let changed := withHigh.clobber (writes r)
  let reset := changed.clobber {allRegs := true, memory := true}
  pre.epoch.now == 1 && pre.epoch.changed.isEmpty &&
    withLow.epoch.bound == 3 && untouched.epoch.changed.isEmpty &&
    withHigh.epoch.bound == r.toNat + 1 && (withHigh.definition 1).isSome &&
    (changed.definition 1).isNone && (changed.definition 2).isSome &&
    (withHigh.definition 1).isSome && reset.calls == 1 &&
    reset.limit == root.limit && reset.epoch.bound == 0 &&
    (reset.definition 2).isNone && ((reset.record 1 (plus r) 3).definition 1).isSome

example : scenario 65535 = true := by decide +kernel

private def delayed : Bool :=
  let g := (initial 8).record 3 (plus 5) 0
  let arm := scalar 5 (.lit .i64 9)
  let branch := SRegion.branch 0 arm .cfg #[]
  let out := walk g emptySea off branch
  out.pending.isSome && (out.base.definition 3).isSome && (out.next.definition 3).isNone &&
    ((initial 5).record 3 (plus 5) 0).defs.isEmpty &&
    ((initial 5).record 5 (plus 3) 0).defs.isEmpty

example : delayed = true := by decide +kernel

def main : IO Unit := do
  unless delayed do throw (IO.userError "branch did not discharge the pending writes")
  for r in [3:65536] do
    unless scenario r.toUInt16 do throw (IO.userError s!"bad generation for r{r}")
  IO.println "PASS scoped generations and branch invalidation"
