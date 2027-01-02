-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json

/-!
# Learn an ordering for expensive native experiments

Run `lean --run tools/ObservationPriority.lean reports.jsonl [--budget K]`.
One eligible --brief --tune record represents one equal-cost experiment.
The label compares the original image with the planner's proposal, even
if a different alternative won. Negative gains are retained.

Pairwise regret sums the missed CPU saving over every pair. Budget regret
is the gap to the best possible set of exactly K experiments (default 1).
Both expectations use uniform tie breaking. Pairwise regret also equals
the sum of budget regrets over all prefix lengths. Neither statistic is
elapsed time saved or permission to install a transformation.

The observations at each stage are the *scores*, not program identities.
If every eligible record has a nonempty inputs array, also test count,
sum, maximum and scaled variants. Repetitions count. The numeric size of
an argument may be a poor proxy for work, particularly across programs.
The fitted lower bound uses measured gains to order equal-score classes
on these records only. Distinct signatures can drive it to zero even when
no available ranking generalizes. See tests/ObservationPriority.lean
for a direct comparison with exhaustive enumeration.
-/
set_option autoImplicit false
open Lean

namespace ObservationPriority

structure Sample where
  trials : Nat
  cuts : Nat
  steps : Nat
  original : Nat
  proposed : Nat
  gain : Int -- twice the CPU microseconds saved
  inputs : Array Nat := #[]
  deriving Inhabited

private def time (j : Json) : Except String Int := do
  let n ← (← j.getObjVal? "cpuMs").getNum?
  unless n.mantissa ≥ 0 && n.exponent ≤ 18 do throw "invalid CPU time"
  let unit := (10 : Int)^n.exponent
  return (2000 * n.mantissa + unit / 2) / unit

/-- The first image is the independent control. Treat skipped builds and
    byte-identical proposals separately, even when their timings differ. -/
def sample (j : Json) : Except String (Option Sample) := do
  let selected ← (← j.getObjVal? "selected").getStr?
  let rows ← (← j.getObjVal? "images").getArr?
  let some a := rows[0]? | return none
  if (← a.getObjVal? "entry") == toJson selected then return none
  let some b := rows.find? (fun r => (r.getObjVal? "entry").toOption == some (toJson selected))
    | return none
  if (← b.getObjVal? "sameTextAs") != .null then return none
  let t ← (← j.getObjVal? "trials").getNat?
  let c ← (← j.getObjVal? "cuts").getNat?
  let s := (← (← j.getObjVal? "strategies").getArr?).size
  let x ← (← a.getObjVal? "bytes").getNat?
  let y ← (← b.getObjVal? "bytes").getNat?
  unless t > 0 && c > 0 && s > 0 && x > 0 && y > 0 do throw "invalid plan or image"
  -- An absent workload is unknown, even if the other rows all used zero.
  let inputs ← match j.getObjVal? "inputs" with
    | .error _ => pure #[]
    | .ok raw => do
      let ns ← raw.getArr?
      if ns.isEmpty || ns.size > 16 then throw "expected 1–16 tuning inputs"
      ns.mapM Json.getNat?
  return some ⟨t,c,s,x,y,(← time a) - (← time b),inputs⟩

inductive Rule where
  | cuts | trials | steps | stepsPerTrial | cutsPerTrial
  | shrink | relativeShrink | change | relativeChange
  | load | peak | count | loadPerTrial | weightedChange
  deriving Repr, DecidableEq

def early := [Rule.cuts, .trials, .steps, .stepsPerTrial, .cutsPerTrial]
def late := [Rule.shrink, .relativeShrink, .change, .relativeChange]
def workload := [Rule.load, .peak, .count, .loadPerTrial]

/-- Input magnitudes are hypotheses about the work of a run. They
    are known before measurement, unlike the target CPU gain. -/
def score (x : Sample) : Rule → Int × Int
  | .cuts => (x.cuts,1)
  | .trials => (x.trials,1)
  | .steps => (x.steps,1)
  | .stepsPerTrial => (x.steps,x.trials)
  | .cutsPerTrial => (x.cuts,x.trials)
  | .shrink => ((x.original : Int) - x.proposed,1)
  | .relativeShrink => ((x.original : Int) - x.proposed,x.original)
  | .change => (((x.original : Int) - x.proposed).natAbs,1)
  | .relativeChange => (((x.original : Int) - x.proposed).natAbs,x.original)
  | .load => (x.inputs.sum,1)
  | .peak => ((x.inputs.foldl Nat.max 0 : Nat),1)
  | .count => (x.inputs.size,1)
  | .loadPerTrial => (x.inputs.sum,x.trials)
  | .weightedChange => (((x.original : Int) - x.proposed).natAbs * x.inputs.sum,1)

private abbrev Key := List (Int × Int)

private def order : Key → Key → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | (a,b)::xs, (c,d)::ys =>
    match compare (a*d) (b*c) with
    | .eq => order xs ys
    | o => o

private structure Group where
  size : Nat := 0
  total : Int := 0
  spread : Nat := 0
  deriving Inhabited

/-- Sort scores once, then accumulate tied groups in decreasing gain
    order. Each new observation adds the sum of the gaps to earlier
    members of its own class. No quadratic pair enumeration. -/
private def groups (xs : Array Sample) (rs : List Rule) : Array Group := Id.run do
  let rows := xs.map fun x => (rs.map (score x), x.gain)
  let sorted := rows.toList.mergeSort fun (k,x) (l,y) =>
    match order k l with
    | .eq => x ≥ y
    | o => o == .gt
  let mut out := #[]
  let mut key := []
  let mut g : Group := {}
  for (k,y) in sorted do
    if g.size != 0 && order key k != .eq then
      out := out.push g
      g := {}
    key := k
    g := ⟨g.size+1, g.total+y, g.spread + (g.total - g.size*y).toNat⟩
  if g.size != 0 then out := out.push g
  return out

structure Dataset where
  gains : Array Int
  spread : Nat

def prepare (xs : Array Sample) : Dataset := Id.run do
  let gains := ((xs.map Sample.gain).toList.mergeSort (· ≥ ·)).toArray
  let mut spread := 0
  let mut sum := 0
  for y in gains, i in [:gains.size] do
    spread := spread + (sum - (i : Int)*y).toNat
    sum := sum + y
  return ⟨gains,spread⟩

structure Risk where
  pairwise : Nat -- units of a quarter microsecond
  missed : Nat -- numerator of expected missed gain, in half microseconds
  divisor : Nat -- size of the group split at the budget cutoff
  deriving Repr, BEq

/-- For a pair with gain gap d, twice the expected regret is |d| − d
    if the first item goes first, |d| + d otherwise, and |d| on a tie.
    Across groups A before B, the signed correction to all-ties regret
    is |B| sum(A) − |A| sum(B). It is maximized by putting the larger
    mean first. The same ordering maximizes expected gain at every
    exact budget k, with a uniformly sampled fraction of the last group.
    Integer arithmetic throughout, including negative gains. -/
private def risk (data : Dataset) (gs : Array Group) (k : Nat) : Risk := Id.run do
  let mut count := 0
  let mut sum := 0
  let mut credit := 0
  let mut gain := 0
  let mut divisor := 1
  for g in gs do
    credit := credit + sum*g.size - g.total*count
    if count < k then
      if count + g.size ≤ k then gain := sum + g.total
      else
        divisor := g.size
        gain := sum*divisor + g.total*(k-count)
    count := count + g.size
    sum := sum + g.total
  let ideal := (data.gains.take k).sum
  return ⟨((data.spread : Int)-credit).toNat, (ideal*divisor-gain).toNat, divisor⟩

def evaluate (xs : Array Sample) (rs : List Rule) (k : Nat) : Risk :=
  risk (prepare xs) (groups xs rs) k

/-- Best possible score-only fit on these labels, with random ties.
    This in-sample lower bound is not a policy for unseen programs. -/
def optimum (xs : Array Sample) (rs : List Rule) (k : Nat) : Risk :=
  let gs := (groups xs rs).toList.mergeSort fun a b => a.total*b.size ≥ b.total*a.size
  risk (prepare xs) gs.toArray k

def loss (xs : Array Sample) (rule : Rule) : Nat := (evaluate xs [rule] 0).pairwise

def collisions (xs : Array Sample) (rules : List Rule) : Nat × Nat :=
  (groups xs rules).foldl (fun (n,c) g => (n+g.size*(g.size-1)/2, c+g.spread)) (0,0)

def fit (xs : Array Sample) (rules : List Rule) :=
  (rules.map (fun r => (r, loss xs r))).mergeSort (fun a b => a.2 ≤ b.2)

#guard let a : Sample := ⟨2,1,1,40,240,100,#[]⟩
       let b : Sample := ⟨2,1,1,40,39,-10,#[]⟩
       collisions #[a,b] early == (1,110) && collisions #[a,b] (early ++ late) == (0,0) &&
         loss #[a,b] .cuts == 110 && loss #[a,b] .shrink == 220 &&
         loss #[b,a] .change == 0 && (fit #[a,b] late).head?.map Prod.fst == some .change

-- A faster measured duplicate is still the same program. An alternative
-- winning the race must never supply the selected proposal's label.
#guard Id.run do
  let image (name : String) (ms : Nat) (duplicate := Json.null) :=
    Json.mkObj [("entry",toJson name),("bytes",toJson 24),("cpuMs",toJson ms),
      ("sameTextAs",duplicate)]
  let record := Json.mkObj [("selected",toJson "proposed"),("compiled",toJson "alt"),
    ("trials",toJson 2),("cuts",toJson 1),("strategies",toJson #["step"])]
  let test := fun x => (sample (record.setObjVal! "images"
    (.arr #[image "original" 20, x, image "alt" 1]))).toOption
  return (test (image "proposed" 5)).any (fun r => r.any (·.gain == 30000)) &&
    (test (image "proposed" 5 (toJson "original"))).any (·.isNone)


private def formatRisk (r : Risk) : String :=
  s!"pairwise regret {r.pairwise.toFloat / 4000} ms · budget regret {r.missed.toFloat / (2000*r.divisor.toFloat)} ms"

private def report (xs : Array Sample) (k : Nat) (label : String)
    (rules available : List Rule) : IO Unit := do
  IO.println label
  let data := prepare xs
  let results := (rules.map fun r => (r,risk data (groups xs [r]) k)).mergeSort
    (fun a b => a.2.pairwise ≤ b.2.pairwise)
  for (r,c) in results do IO.println s!"  {repr r}  {formatRisk c}"
  let byBudget := results.mergeSort fun a b =>
    a.2.missed * b.2.divisor ≤ b.2.missed * a.2.divisor
  if let (winner,_) :: _ := byBudget then
    if results.head?.map Prod.fst != some winner then
      IO.println s!"  lowest regret at budget {k} among these rules · {repr winner}"
  let (n,c) := collisions xs available
  let best := optimum xs available k
  IO.println s!"  {n} indistinguishable pairs, unavoidable tie loss {c.toFloat / 4000} ms"
  if c < best.pairwise then
    IO.println s!"  additional loss between classes with overlapping gains {(best.pairwise-c).toFloat / 4000} ms"
  IO.println s!"  best possible fit on these observations · {formatRisk best}"

end ObservationPriority
open ObservationPriority

def main (args : List String) : IO Unit := do
  let (file,k) ← match args with
    | [file] => pure (file,1)
    | [file,"--budget",s] => do
      let some k := s.toNat? | throw (IO.userError "invalid budget")
      pure (file,k)
    | _ => throw (IO.userError "expected a file of --brief JSON lines and optional --budget K")
  let mut xs := #[]
  let mut skipped := 0
  for line in ← IO.FS.lines file do
    let some row ← IO.ofExcept (Json.parse line >>= sample) | skipped := skipped + 1; continue
    xs := xs.push row
  IO.println s!"eligible={xs.size} skipped={skipped}"
  if xs.size < 2 then throw (IO.userError "need at least two changed plans")
  if k == 0 || k > xs.size then throw (IO.userError "budget must be 1 through the number of eligible experiments")
  IO.println s!"budget={k} experiments · uniform tie breaking · in-sample fit"
  report xs k "after planning" early early
  report xs k "after native emission" late (early ++ late)
  let known := xs.countP (!·.inputs.isEmpty)
  if known == xs.size then
    report xs k "planning with workload" workload (early ++ workload)
    report xs k "native emission with workload" [.weightedChange] (early ++ late ++ workload)
  else IO.println s!"workload observations present for {known}/{xs.size}, skipping workload comparisons"
