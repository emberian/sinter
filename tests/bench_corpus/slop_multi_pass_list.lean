-- SPDX-License-Identifier: AGPL-3.0-only
-- Deliberately materialize the intermediate lists.
@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let samples := (List.range n).map fun x => (x*48271+7)%65521
  let even := samples.filter fun x => x%2 == 0
  let scores := even.reverse.map fun x => x*x+3*x+11
  let keep := scores.filter fun x => x%7 != 0
  let scaled := keep.map fun x => (x/3)%1000003
  scaled.reverse.foldl (fun h x => h*257 + UInt64.ofNat x) 0
