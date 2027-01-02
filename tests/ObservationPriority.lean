-- SPDX-License-Identifier: AGPL-3.0-only
import tools.ObservationPriority

/-! Compare the offline ranking calculation with direct enumeration.
    The tests use no environment state, workload files or timings. -/
set_option autoImplicit false
namespace PriorityTest
open Lean ObservationPriority

private def row (t : Nat) (gain : Int) (inputs := #[1]) : Sample :=
  ⟨t,1,1,16,17,gain,inputs⟩

-- A repeated score straddles a third gain. One indistinguishable
-- pair costs 5 units of expected loss. Any class order loses another 4.
#guard let xs := #[row 1 10, row 1 0, row 2 4]
       let r := optimum xs early 1
       collisions xs early == (1,10) && r.pairwise == 18 &&
         r.missed == 5*r.divisor

-- Exact integer cross-products for equal fractions, decreasing size,
-- equal gains, and negative scores.
private def quadratic (xs : Array Sample) (rule : Rule) : Nat := Id.run do
  let mut result := 0
  for i in [:xs.size] do
    let x := xs[i]!
    let (a,b) := score x rule
    for j in [i+1:xs.size] do
      let y := xs[j]!
      let (c,d) := score y rule
      let gain := x.gain - y.gain
      let sign := (a*d - b*c)*gain
      result := result + (if sign < 0 then 2*gain.natAbs else if sign == 0 then gain.natAbs else 0)
  return result

#guard Id.run do
  let xs := #[row 1 (-4), row 1 10, row 2 0, row 3 (-4) #[0,0],
              ⟨2,2,2,32,34,7,#[5,1]⟩, ⟨4,4,4,30,24,-6,#[6]⟩, ⟨3,1,1,20,7,5,#[3]⟩]
  for r in early ++ late ++ workload ++ [.weightedChange] do
    unless loss xs r == quadratic xs r && loss xs.reverse r == quadratic xs r do return false
  return true

-- Enumerate all six orders of three observable classes. Class zero
-- contains two entries. Average over both permutations of its members.
private def costs (g : Array Int) (order : List Nat) (k : Nat) : Nat × Nat := Id.run do
  let mut regret := 0
  let mut missed := 0
  let ideal := ((g.toList.mergeSort (· ≥ ·)).take k).sum
  for pair in [[0,1],[1,0]] do
    let indices := order.flatMap fun c => if c == 0 then pair else [c+1]
    let ranked := indices.map fun i => g[i]!
    missed := missed + (ideal - (ranked.take k).sum).toNat
    for i in [:4] do
      for j in [i+1:4] do
        regret := regret + (ranked[j]! - ranked[i]!).toNat
  return (regret,missed)

private def verify (a b c d : Int) : Bool := Id.run do
  let xs := #[row 1 a, row 1 b, row 2 c, row 3 d]
  let orders := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
  for k in [0:5] do
    let r := optimum xs early k
    let all := orders.map fun o => costs #[a,b,c,d] o k
    unless all.any (fun (x,y) => x == r.pairwise && y*r.divisor == 2*r.missed) &&
           all.all (fun (x,y) => x ≥ r.pairwise && y*r.divisor ≥ 2*r.missed) do
      return false
  return true

#guard Id.run do
  let labels : List Int := [-3,0,4]
  for a in labels do
    for b in labels do
      for c in labels do
        for d in labels do
          unless verify a b c d do return false
  return true

-- Preserve multiplicity and distinguish a missing measurement coordinate
-- from an explicit zero. Always label the selected image, not the winner.
private def summary : Json :=
  let image (entry : String) (ms : Nat) := Json.mkObj [
    ("entry",toJson entry), ("bytes",toJson 17), ("cpuMs",toJson ms), ("sameTextAs",.null)]
  Json.mkObj [("images",.arr #[image "raw" 20,image "choice" 13,image "winner" 9]),
    ("selected","choice"),("compiled","winner"),("trials",toJson 1),("cuts",toJson 1),
    ("strategies",.arr #["derived"])]

#guard Id.run do
  let some (some legacy) := (sample summary).toOption | return false
  let get := fun ns => (sample (summary.setObjVal! "inputs" (toJson (ns : Array Int)))).toOption
  let some (some zero) := get #[0] | return false
  let some (some many) := get #[4,1,4] | return false
  return legacy.inputs.isEmpty && zero.inputs == #[0] && many.gain == 14000 &&
    many.inputs == #[4,1,4] && score many .load == (9,1) && score many .peak == (4,1) &&
    (get #[-1]).isNone && (get #[]).isNone && (get (Array.replicate 17 1)).isNone

end PriorityTest
