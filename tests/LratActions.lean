/- SPDX-License-Identifier: AGPL-3.0-only -/
import Std.Tactic.BVDecide.LRAT.Checker

open Std.Sat Std.Tactic.BVDecide

-- z, ¬z, ¬x ∨ y. Adding x by RAT requires a witness for clause 3.
-- LRAT actions number variables from one, CNF literals from zero.
def formula : CNF Nat :=
  ⟨#[.ofLiterals [(2, true)], .ofLiterals [(2, false)],
      .ofLiterals [(0, false), (1, true)]]⟩

def actions (n : Nat) : Array LRAT.IntAction :=
  let pivot := if n == 1 then 2 else 1
  let rat := if n == 2 then #[] else #[(3, #[1, 2])]
  let del := if n == 3 then #[1] else #[3]
  let rup := if n == 4 then #[1] else #[1, 2]
  let last := if n == 5 then #[2] else #[1, 2]
  #[.addRat 4 #[1] (pivot, true) #[] rat, .del del,
    .addRup 5 #[2] rup, .addEmpty 6 last]

def bench (n : Nat) : Nat :=
  if LRAT.check (actions n) formula then 1 else 0
