-- SPDX-License-Identifier: AGPL-3.0-only
def bench (n freq : Nat) : Nat × Nat :=
  let xs := mkMap n (if freq == 0 then 1 else freq)
  match xs with
  | [] => (0,0)
  | m :: _ => (myLen xs 0, fold (fun _ v r => if v then r + 1 else r) m 0)
