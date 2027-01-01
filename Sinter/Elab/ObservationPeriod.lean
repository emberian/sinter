-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Elab.BuiltinEvalCommand
import Lean.Meta.AppBuilder
import Lean.Meta.Transform
import Lean.Util.ForEachExpr
import Lean.Util.CollectAxioms

/-!
A period is sufficient if every use of the parameter is covered by
a residue, possibly after scaling, adding or dividing by a constant. The outer client
is arbitrary. The inferred period need not be minimal.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationPeriod
open Lean Meta

private theorem digit (x d k p : Nat) (h : d*k ∣ p) :
    (x % p) / d % k = x / d % k := by
  rcases Nat.eq_zero_or_pos d with rfl | positive
  · simp only [Nat.div_zero]
  obtain ⟨z,hz⟩ := h
  have recover : x % p + d * (k * (z * (x / p))) = x := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← hz, Nat.mod_add_div]
  conv => rhs; rw [← recover]
  rw [Nat.add_mul_div_left _ _ positive, Nat.add_mul_mod_self_left]

private theorem affine (x a b k p : Nat) (h : k ∣ p) :
    (a * (x % p) + b) % k = (a * x + b) % k := by
  rw [Nat.add_mod, Nat.add_mod (a*x), Nat.mul_mod, Nat.mul_mod a x k,
    Nat.mod_mod_of_dvd x h]

private theorem scaleRight (x a b k p : Nat) (h : k ∣ p) :
    (x % p * a + b) % k = (x * a + b) % k := by
  simpa only [Nat.mul_comm _ a] using affine x a b k p h

private theorem offset (x b k p : Nat) (h : k ∣ p) :
    (x % p + b) % k = (x + b) % k := by
  simpa only [Nat.one_mul] using affine x 1 b k p h

private structure Key where
  term : Expr
  period : Nat
  law : Expr → Expr → Expr

private def key? (x e : Expr) : MetaM (Option Key) := do
  unless e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``Nat.mod 2 do return none
  let a := e.appFn!.appArg!
  let some w ← getNatValue? e.appArg! | return none
  if w == 0 then return none
  let width := mkNatLit w
  unless ← isDefEq e (mkApp2 (mkConst ``Nat.mod) a width) do return none
  if a == x then return some ⟨e,w,fun p h => mkApp4 (mkConst ``Nat.mod_mod_of_dvd) width p x h⟩
  if a.isAppOfArity ``HDiv.hDiv 6 || a.isAppOfArity ``Nat.div 2 then
    unless a.appFn!.appArg! == x do return none
    let some d ← getNatValue? a.appArg! | return none
    if d == 0 then return none
    unless ← isDefEq a (mkApp2 (mkConst ``Nat.div) x (mkNatLit d)) do return none
    return some ⟨e,d*w,fun p h => mkApp5 (mkConst ``digit) x (mkNatLit d) width p h⟩
  let (m,b) := if a.isAppOfArity ``HAdd.hAdd 6 || a.isAppOfArity ``Nat.add 2 then
      (a.appFn!.appArg!,a.appArg!) else (a,mkNatLit 0)
  if b.hasFVar || !(← isDefEq a (mkApp2 (mkConst ``Nat.add) m b)) then return none
  if m == x then return some ⟨e,w,fun p h => mkApp5 (mkConst ``offset) x b width p h⟩
  unless m.isAppOfArity ``HMul.hMul 6 || m.isAppOfArity ``Nat.mul 2 do return none
  let l := m.appFn!.appArg!
  let r := m.appArg!
  unless ← isDefEq m (mkApp2 (mkConst ``Nat.mul) l r) do return none
  let (coef,law) := if l == x then (r,``scaleRight) else (l,``affine)
  unless (l == x || r == x) && !coef.hasFVar do return none
  return some ⟨e,w,fun p h => mkAppN (mkConst law) #[x,coef,b,width,p,h]⟩

/-- Return a positive p ≤ cap and a proof of ∀ x, f (x % p) = f x.
    Unsupported dependency patterns fail rather than guessing a period. -/
def infer (f : Expr) (cap : Nat := 128) : MetaM (Nat × Expr) := do
  unless cap > 0 && f.isLambda && !f.hasLooseBVars && !f.hasMVar && !f.hasFVar do
    throwError "expected a closed lambda and a positive period budget"
  let nat := mkConst ``Nat
  unless ← isDefEq (← inferType f) (← mkArrow nat nat) do throwError "expected Nat → Nat"
  withLocalDeclD `x nat fun x => do
    let body ← zetaReduce (mkApp f x).headBeta
    let keys ← IO.mkRef (#[] : Array Key)
    let nodes ← IO.mkRef 0
    body.forEach fun e => do
      nodes.modify (· + 1)
      if (← nodes.get) > 4096 then throwError "period search expression too large"
      unless e.hasLooseBVars do
        if let some k ← key? x e then keys.modify (·.push k)
    let ks ← keys.get
    if ks.size > 32 then throwError "too many period selectors"
    let skeleton := body.replace fun t =>
      if ks.any (fun k => k.term == t) then some (mkNatLit 0) else none
    if skeleton.containsFVar x.fvarId! then throwError "uncovered period input"
    let p := ks.foldl (fun n k => Nat.lcm n k.period) 1
    unless p ≤ cap do throwError "period {p} exceeds cap {cap}"
    let width := mkNatLit p
    let arg := mkApp2 (mkConst ``Nat.mod) x width
    let mut cur := body
    let mut proof ← mkEqRefl body
    for k in ks do
      let dvd := mkApp3 (mkConst ``Nat.dvd_of_mod_eq_zero)
        (mkNatLit k.period) width (← mkEqRefl (mkNatLit 0))
      let law := k.law width dvd
      let select := fun v => cur.replace fun e => if e == k.term then some v else none
      let ctx ← withLocalDeclD `slot nat fun v => mkLambdaFVars #[v] (select v)
      proof ← mkEqTrans proof (← mkCongrArg ctx (← mkEqSymm law))
      cur := select (k.term.replaceFVar x arg)
    let expected ← mkEq (mkApp f arg) (mkApp f x)
    let result ← mkEqSymm proof
    unless ← isDefEq (← inferType result) expected do throwError "input escapes selected residues"
    return (p, ← mkLambdaFVars #[x] result)

end Sinter.Elab.ObservationPeriod
