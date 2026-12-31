/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.AppBuilder

open Lean Meta Elab Tactic

namespace CongruenceTree

def tree (x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => Nat.add (tree x n) (tree x n)

/-- Lift a local equality through both arguments of a binary operation.
    Build both subproofs independently, as for an unshared input tree. -/
partial def liftTree (op h : Expr) (depth : Nat) : MetaM Expr := do
  if depth == 0 then return h
  let left ← liftTree op h (depth - 1)
  let right ← liftTree op h (depth - 1)
  mkCongr (← mkCongrArg op left) right

elab "tree_congr " h:ident " depth " n:num : tactic => withMainContext do
  let d := n.getNat
  unless d ≤ 20 do throwError "tree too deep"
  let hyp ← getFVarId h
  let proof ← liftTree (mkConst ``Nat.add) (mkFVar hyp) d
  closeMainGoalUsing `tree_congr fun _ _ => pure proof
  logInfo m!"lifted equality through {(2^d - 1 : Nat)} additions"

theorem addBoth (a b x y : Nat) (left : a = x) (right : b = y) :
    Nat.add a b = Nat.add x y := by
  cases left
  cases right
  rfl

def expand (op x : Expr) : Nat → Expr
  | 0 => x
  | n+1 => let t := expand op x n; mkApp2 op t t

/-- Rewrite every leaf of a Nat.add tree using a reverse local equality.
    The result pairs the rewritten expression with its equality certificate. -/
partial def rewriteAdd (join e y h : Expr) : MetaM (Expr × Expr) := do
  match e with
  | .app (.app op a) b =>
    let (x', left) ← rewriteAdd join a y h
    let (y', right) ← rewriteAdd join b y h
    return (mkApp2 op x' y', mkApp6 join a b x' y' left right)
  | _ => return (y, ← mkEqSymm h)

elab "rewrite_add_tree " h:ident " depth " n:num : tactic => withMainContext do
  let d := n.getNat
  unless d ≤ 20 do throwError "tree too deep"
  let hyp := mkFVar (← getFVarId h)
  let some (_, y, x) := (← inferType hyp).eq? | throwError "expected equality"
  let op := mkConst ``Nat.add
  let (result, proof) ← rewriteAdd (mkConst ``addBoth) (expand op x d) y hyp
  unless result == expand op y d do throwError "invalid rewrite"
  closeMainGoalUsing `rewrite_add_tree fun _ _ => pure proof
  logInfo m!"rewrote {(2^d : Nat)} leaves with addition congruence"

end CongruenceTree

namespace GoalChecks

@[noinline] def elabLocal (stx : Syntax) : TermElabM Expr :=
  Term.elabTerm stx none

@[noinline] def discharge (proof : Expr) : TacticM Unit :=
  closeMainGoal .anonymous proof

elab "exact_each " h:ident : tactic => do
  for _ in (← getGoals) do
    withMainContext do
      discharge (← elabLocal h)

end GoalChecks
