-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Elab.Tactic.Basic

open Lean Elab

-- Leave the conversion to the kernel, including the negative tests.
elab "open_rhs" : tactic => Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected equality"
  g.assign (← Meta.mkEqRefl rhs)
  return []

-- Build a genuine constructor spine without spending most of the benchmark
-- elaborating thousands of overloaded numerals.
elab "nat_table% " n:num : term => do
  let ty := mkConst ``Nat
  let cons := mkApp (mkConst ``List.cons [.zero]) ty
  let mut xs := mkApp (mkConst ``List.nil [.zero]) ty
  for i in [:n.getNat] do
    xs := mkApp2 cons (mkRawNatLit (i+1)) xs
  return xs

elab "copies% " n:num x:ident : term => do
  let e ← Term.elabTerm x none
  let ty ← Meta.inferType e
  let .sort (.succ u) ← Meta.whnf (← Meta.inferType ty) | throwError "expected a type"
  let cons := mkApp2 (mkConst ``List.cons [u]) ty e
  let mut xs := mkApp (mkConst ``List.nil [u]) ty
  for _ in [:n.getNat] do xs := mkApp cons xs
  return xs
