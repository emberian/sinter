-- SPDX-License-Identifier: AGPL-3.0-only
-- Normalize an absolute path. Empty components and "." disappear,
-- ".." moves up one directory and cannot escape the root.
def bench (n : Nat) : Nat := Id.run do
  let mut seed := n+103
  let mut stack : List Nat := []
  for _ in [:n] do
    seed := (seed*48271+11)%2147483647
    match seed%8 with
    | 0 | 1 => pure ()
    | 2 | 3 => stack := stack.drop 1
    | _ => stack := (1+seed%65521)::stack
  return stack.reverse.foldl (fun s id => (s*257+id)%1000003) 0
