import Lean.Elab.Command

/-! An exhaustive model counter for small CNFs. Each clause is a pair of
positive and negative literal masks, bit zero denoting the first variable. -/
namespace Circuit
open Lean Elab Command

structure Clause where
  pos : UInt64
  neg : UInt64

@[noinline] def accepts (xs : List Clause) (bits : UInt64) : Bool :=
  match xs with
  | [] => true
  | c :: cs =>
    if ((bits &&& c.pos) ||| ((~~~bits) &&& c.neg)) == 0 then false
    else accepts cs bits

partial def models (xs : List Clause) (stop i total : UInt64) : UInt64 :=
  if i < stop then
    let n := if accepts xs i then total + 1 else total
    models xs stop (i + 1) n
  else total

elab "#models " result:ident " : " width:num " [" clauses:term,* "]" " = " expected:num : command => do
  let w := width.getNat
  unless w ≤ 24 do throwErrorAt width "at most 24 variables"
  let mut formula := []
  for stx in clauses.getElems do
    let `(($p:num, $n:num)) := stx | throwErrorAt stx "expected two masks"
    unless p.getNat < 2^w && n.getNat < 2^w do throwErrorAt stx "mask out of range"
    formula := Clause.mk p.getNat.toUInt64 n.getNat.toUInt64 :: formula
  let answer := models formula.reverse (1 <<< w.toUInt64) 0 0
  unless answer.toNat == expected.getNat do
    throwErrorAt expected "found {answer} models"
  elabCommand (← `(def $result : Nat := $(quote answer.toNat)))
  logInfo m!"{clauses.getElems.size} clauses, {(2^w : Nat)} assignments, {answer} models"

end Circuit
