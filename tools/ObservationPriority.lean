-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json

/-!
# Learn an ordering for expensive native experiments

Consume one --brief tuning record per line. Compare the original image
with the planner's proposal, even if a different alternative eventually
won. A policy orders pairs of experiments of equal assumed cost. It has
no authority to accept a transformation, discard a case or select an image.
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
  return some ⟨t,c,s,x,y,(← time a) - (← time b)⟩

inductive Rule where
  | cuts | trials | steps | stepsPerTrial | cutsPerTrial
  | shrink | relativeShrink | change | relativeChange
  deriving Repr, DecidableEq

def early := [Rule.cuts, .trials, .steps, .stepsPerTrial, .cutsPerTrial]
def late := [Rule.shrink, .relativeShrink, .change, .relativeChange]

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

/-- Sum twice the regret of choosing the lower-gain experiment first.
    Score ties receive the expected loss of a fair coin. -/
def loss (xs : Array Sample) (rule : Rule) : Nat := Id.run do
  let mut cost := 0
  for i in [:xs.size] do
    let x := xs[i]!
    let (a,b) := score x rule
    for j in [i+1:xs.size] do
      let y := xs[j]!
      let (c,d) := score y rule
      let gap := x.gain - y.gain
      let dir := (a*d - b*c)*gap
      cost := cost + (if dir < 0 then 2*gap.natAbs else if dir == 0 then gap.natAbs else 0)
  return cost

/-- Unavoidable tie loss for any policy using only these scores.
    No classifier over the same observations can separate such a pair. -/
def collisions (xs : Array Sample) (rules : List Rule) : Nat × Nat := Id.run do
  let mut count := 0
  let mut cost := 0
  for i in [:xs.size] do
    let x := xs[i]!
    for j in [i+1:xs.size] do
      let y := xs[j]!
      if rules.all fun r =>
          let (a,b) := score x r
          let (c,d) := score y r
          a*d == b*c then
        count := count + 1
        cost := cost + (x.gain - y.gain).natAbs
  return (count,cost)

def fit (xs : Array Sample) (rules : List Rule) :=
  (rules.map (fun r => (r, loss xs r))).mergeSort (fun a b => a.2 ≤ b.2)

#guard let a : Sample := ⟨2,1,1,40,240,100⟩
       let b : Sample := ⟨2,1,1,40,39,-10⟩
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

end ObservationPriority

open ObservationPriority

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a file of --brief JSON lines")
  let mut xs := #[]
  let mut skipped := 0
  for line in ← IO.FS.lines file do
    let some row ← IO.ofExcept (Json.parse line >>= sample) | skipped := skipped + 1; continue
    xs := xs.push row
  IO.println s!"eligible={xs.size} skipped={skipped}"
  if xs.size < 2 then throw (IO.userError "need at least two changed plans")
  for (stage,rs) in [("after planning",early),("after native emission",late)] do
    IO.println stage
    for (r,c) in fit xs rs do IO.println s!"  {repr r}  pairwise regret {c.toFloat / 4000} ms"
    let (n,c) := collisions xs (if rs == early then early else early ++ late)
    IO.println s!"  {n} indistinguishable pairs so far, unavoidable regret {c.toFloat / 4000} ms"
