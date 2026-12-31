/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Command
open Lean
@[noinline] partial def tally (i n acc : Nat) : Nat :=
  if i < n then tally (i + 1) n (acc + i) else acc
macro "tally!" n:num : term => do
  let total := tally 0 n.getNat 0
  return quote total
