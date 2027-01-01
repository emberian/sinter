-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Meta.AppBuilder
import Lean.Meta.Transform
import Sinter.Core.ObservationAffine

/-! Recover an affine function of an arbitrary base from an expanded
sum. Reuse the original direct expression when the pattern fails. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationAffine
open Lean Meta Sinter.Core.Observation.Affine

private def binary? (op : Name) (e : Expr) : Option (Expr × Expr) := do
  guard (e.isAppOfArity op 6)
  return (e.appFn!.appArg!,e.appArg!)

private def offset? (p : Expr) : Nat → Expr → MetaM (Option Nat)
  | 0,_ => return none
  | k+1,v => do
    if v == p then return some 0
    let some (a,b) := binary? ``HAdd.hAdd v | return none
    let some i ← getNatValue? b | return none
    let some j ← offset? p k a | return none
    return some (j+i)

/-- Collect a dynamic base times a dynamic head and finitely many
    literal-weighted offsets. Each step records its own arithmetic proof. -/
def factorWeighted? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← inferType e).isConstOf ``Nat do return none
  let mut cursor := e
  let mut terms := #[]
  for _ in [:32] do
    let some (a,b) := binary? ``HAdd.hAdd cursor | break
    let some (v,m) := binary? ``HMul.hMul b | return none
    let some w ← getNatValue? m | return none
    terms := terms.push (a,v,w,cursor)
    cursor := a
  if terms.size < 2 then return none
  let some (p,x) := binary? ``HMul.hMul cursor | return none
  -- Do not assume a user-defined HMul or HAdd instance on Nat has
  -- standard semantics. Require agreement for each recorded operation.
  unless (← inferType p).isConstOf ``Nat && (← inferType x).isConstOf ``Nat &&
      (← isDefEq cursor (mkApp2 (mkConst ``Nat.mul) p x)) do return none
  let mut cert ← mkAppM ``weightedStart #[p,x]
  let mut n : Nat := 0
  let mut b : Nat := 0
  for (a,v,w,original) in terms.reverse do
    let some i ← offset? p 32 v | return none
    if i > 4096 || w > 4096 then return none
    let term := mkApp2 (mkConst ``Nat.mul) (mkApp2 (mkConst ``Nat.add) p (toExpr i)) (toExpr w)
    let expanded := mkApp2 (mkConst ``Nat.add) a term
    unless ← isDefEq expanded original do return none
    cert ← mkAppM ``weighted #[p,x,toExpr n,toExpr b,toExpr i,toExpr w,a,cert]
    n := n+w
    b := b+i*w
  let out := mkApp2 (mkConst ``Nat.add)
    (mkApp2 (mkConst ``Nat.mul) p (mkApp2 (mkConst ``Nat.add) x (toExpr n))) (toExpr b)
  return some (out,cert)

end Sinter.Elab.ObservationAffine
