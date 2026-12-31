import Lean.Elab.Command

namespace Rewriter
open Lean Elab Command

/-- A shared expression with 2^depth occurrences of the same loose bvar. -/
def build (seed : Expr) : Nat → Expr
  | 0 => seed
  | n + 1 => let t := build seed n; mkApp t t

@[noinline] def shift (offset index : Nat) := offset + index

/-- Rewrite occurrences, not distinct pointers. Give each leaf a fresh index,
    applying a caller-supplied renaming to the original index first. -/
@[nospecialize] partial def walk (rename : Nat → Nat) (e : Expr) : StateRefT Nat BaseIO Expr := do
  match e with
  | .app f a => return mkApp (← walk rename f) (← walk rename a)
  | .bvar i =>
    let j ← modifyGet fun next => (next, next + 1)
    return mkBVar (rename i + j)
  | _ => return e

partial def sum : Expr → Nat
  | .app f a => sum f + sum a
  | .bvar i => i
  | _ => 0

@[noinline] def pass (root : Expr) (offset : Nat) : BaseIO (Expr × Nat) :=
  (walk (shift offset) root).run 0

elab "#rewrite_tree " result:ident " depth " depth:num " rounds " rounds:num : command => do
  let d := depth.getNat
  let n := rounds.getNat
  unless d ≤ 18 && 0 < n && n ≤ 64 do throwError "invalid size"
  let root := build (mkBVar 1) d
  let leaves := 2^d
  let mut total := 0
  for offset in [:n] do
    let (tree, count) ← pass root offset
    let actual := sum tree
    let expected := leaves * (offset + 1) + leaves * (leaves - 1) / 2
    unless count == leaves && actual == expected do
      throwError "round {offset}, {count} leaves, sum {actual}, expected {expected}"
    total := total + actual
  elabCommand (← `(def $result : Nat := $(quote total)))
  logInfo m!"{n} rounds, {n * leaves} renamed bvars, sum {total}"

end Rewriter
