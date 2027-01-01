-- SPDX-License-Identifier: AGPL-3.0-only
-- Edit a token stream with a cursor and a stack of persistent snapshots.
abbrev Document := List Nat × List Nat

def bench (n : Nat) : Nat := Id.run do
  let mut seed := n+127
  let mut doc : Document := ([],[])
  let mut history : List Document := []
  let mut readback := 0
  for _ in [:n] do
    seed := (seed*48271+19)%2147483647
    let (left,right) := doc
    match seed%10 with
    | 0 => history := doc::history
    | 1 =>
      if let snap::rest := history then
        doc := snap
        history := rest
    | 2 | 3 =>
      if let t::ts := left then doc := (ts,t::right)
    | 4 | 5 =>
      if let t::ts := right then doc := (t::left,ts)
    | 6 => doc := (left,right.drop 1)
    | _ => doc := ((seed%257)::left,right)
    readback := readback + doc.1.headD 0
  return readback + doc.1.length * 11 + doc.2.length * 7
