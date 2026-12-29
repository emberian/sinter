-- SPDX-License-Identifier: AGPL-3.0-only
def bench (n : Nat) : Nat :=
  fold (fun _ v r => if v then r + 1 else r) (mkMap n) 0
