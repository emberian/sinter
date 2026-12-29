-- SPDX-License-Identifier: AGPL-3.0-only
def bench (n : Nat) : Nat :=
  match run (test n) with
  | (Except.ok v, _) => v
  | _ => 0
