/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.LitValues

open Lean Elab Tactic Meta

namespace Subset

/-- A certificate contains one inclusion or omission per weight. -/
inductive CanSum : List Nat → Nat → Prop
  | empty : CanSum [] 0
  | skip (w : Nat) (ws : List Nat) {s : Nat} : CanSum ws s → CanSum (w :: ws) s
  | take (w : Nat) (ws : List Nat) {s : Nat} : CanSum ws s → CanSum (w :: ws) (w + s)

structure Step where
  weight : Nat
  skip : Expr
  take : Expr

/-- Search the two branches in order. Build a proof only on a successful
    return, letting the elaborator infer each intermediate sum. -/
@[nospecialize] partial def search (applyStep : Expr → Expr → MetaM Expr)
    (base : Expr) (steps : List Step) (remaining : Nat) : MetaM (Option Expr) := do
  match steps with
  | [] => return if remaining == 0 then some base else none
  | s :: rest =>
    if let some h ← search applyStep base rest remaining then
      return some (← applyStep s.skip h)
    if s.weight ≤ remaining then
      if let some h ← search applyStep base rest (remaining - s.weight) then
        return some (← applyStep s.take h)
    return none

elab "subset_sum" : tactic => withMainContext do
  let target ← getMainTarget
  unless target.isAppOfArity ``CanSum 2 do throwError "expected a CanSum goal"
  let some total ← getNatValue? target.appArg! | throwError "expected a numeric target"
  let some weights ← getListLit? target.appFn!.appArg! | throwError "expected a list of weights"
  let mut steps := []
  let mut tail ← mkListLit (mkConst ``Nat) []
  for w in weights.reverse do
    let some n ← getNatValue? w | throwError "expected a numeric weight"
    steps := Step.mk n (mkApp2 (mkConst ``CanSum.skip) w tail)
      (mkApp2 (mkConst ``CanSum.take) w tail) :: steps
    tail := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Nat) w tail
  let some h ← search (fun f p => mkAppM' f #[p]) (mkConst ``CanSum.empty) steps total
    | throwError "no subset sums to {total}"
  closeMainGoal `subset_sum h
  logInfo m!"proved subset sum {total} from {weights.size} weights"

end Subset
