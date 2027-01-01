-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationTuning

/-! Evaluate a proposed implementation against each measured input.
The objective is the largest ratio to the fastest distinct Sinter image
on that input. A split is only a proposal to compile and measure. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSplit
open ObservationTuning

structure Split where
  below : Nat
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

def Split.pick (s : Split) (x : Nat) := if x < s.below then s.left else s.right

structure Result where
  best : Nat
  worst : Nat
  proposal : Option Split
  predicted : Nat
  deriving Repr, DecidableEq

/-- Per-input medians in half microseconds, from the same six trials as
    the aggregate. One column per input position, including repeats. -/
def medians (inputs : Array Nat) (times : Array (Array Nat)) : Except String (Array Nat) := do
  unless times.size == 6 && times.all (·.size == inputs.size) do
    throw "incomplete measurements for input comparison"
  return (Array.range inputs.size).map fun i =>
    let col := (times.map (·[i]!)).qsort (· < ·)
    col[2]! + col[3]!

/-- Integer basis points relative to each column's best sample median.
    A floor of half a microsecond prevents division by zero. -/
def ratios (rs : Array Row) (times : Array (Array Nat)) (n : Nat) :
    Except String (Array (Array Nat)) := do
  unless !rs.isEmpty && n > 0 && times.size == rs.size && times.all (·.size == n) &&
      (rs.zipIdx.all fun (r,i) => r.index == i) && rs[0]!.same.isNone do
    throw "invalid image comparison"
  let mut floor := times[0]!
  for r in rs do
    if r.same.isNone then floor := floor.zipWith min times[r.index]!
  return times.map fun row => row.zipWith (fun a b => (10000 * max 1 a) / (max 1 b)) floor

private def peak (cost : Array Nat) := cost.foldl max 0

/-- Fit the zero of the difference between two costs, constrained to
    the open gap after the low input and up to the high input. Repeated
    arguments still count as separate samples in the objective. -/
private def crossover (lo hi a b : Nat) : Nat :=
  let gap := hi - lo
  let delta := if a > 0 && b > 0 then gap * a / (a+b) else gap / 2
  min hi (lo + delta + 1)

def decide (inputs : Array Nat) (rs : Array Row) (times : Array (Array Nat))
    (change : Bool := false) : Except String Result := do
  let costs ← ratios rs times inputs.size
  let mut best := none
  for r in rs do
    if !r.eligible change then continue
    let score := peak costs[r.index]!
    if best.all (fun z : Result => score < z.worst) then
      best := some ⟨r.index,score,none,score⟩
  let some result := best | throw "no eligible implementation"
  let mut selected := result
  let sorted := inputs.zipIdx.qsort (·.1 < ·.1)
  for j in [1:sorted.size] do
    let (lo,i) := sorted[j-1]!
    let (hi,k) := sorted[j]!
    if lo == hi then continue
    for left in rs do
      if left.same.isSome then continue
      for right in rs do
        if left.index == right.index || right.same.isSome then continue
        let l := times[left.index]!
        let r := times[right.index]!
        let threshold := crossover lo hi (r[i]! - l[i]!) (l[k]! - r[k]!)
        let s : Split := ⟨threshold,left.index,right.index⟩
        let mut score := 0
        for h : i in [:inputs.size] do
          score := max score costs[s.pick inputs[i]]![i]!
        if score < selected.predicted then
          selected := {result with proposal := some s, predicted := score}
  return selected

end Sinter.Elab.ObservationSplit
