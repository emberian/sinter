/- SPDX-License-Identifier: AGPL-3.0-only -/
inductive Fork (α : Type) where
  | leaf (val : α)
  | node (l r : Fork α)

def leaves {α : Type} : Fork α → Nat
  | .leaf _ => 1
  | .node l r => leaves l + leaves r

def bench (n : Nat) : Nat :=
  leaves (.node (.leaf n) (.node (.leaf n) (.leaf n)))

def countItems {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => countItems xs + 1

def listBench (n : Nat) : Nat :=
  countItems [n, n, n, n]
