-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector

/-! Transport questions about the bit length of a natural back through
integer division. A branch cut at k on the quotient becomes one test
against a closed power of two. Binary dispatch covers a bounded prefix
of the range, with a checked residual for the unbounded tail. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationBounded

private theorem binary (k : Nat) : Nat.pow 2 k = Nat.shiftLeft 1 k := by
  change 2 ^ k = (1 : Nat) <<< k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem cut (x d k : Nat) :
    x.log2 / (d+1) < k+1 ↔ x < 2^((k+1)*(d+1)) := by
  by_cases h : x = 0
  · subst x
    exact iff_of_true (by simp) (Nat.two_pow_pos _)
  · rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos d),Nat.log2_lt h]

private def Piece (x d : Nat) (f : Nat → Nat) (lo hi v : Nat) : Prop :=
  let q := x.log2 / (d+1)
  lo ≤ q → q < hi → f q = v

private theorem singleton (x d : Nat) (f : Nat → Nat) (lo : Nat) :
    Piece x d f lo (lo+1) (f lo) := by
  intro a b
  exact congrArg f (Nat.le_antisymm (Nat.le_of_lt_succ b) a)

private theorem split (x d : Nat) (f : Nat → Nat) (lo k hi l r : Nat)
    (left : Piece x d f lo (k+1) l) (right : Piece x d f (k+1) hi r) :
    Piece x d f lo hi (if x < 2^((k+1)*(d+1)) then l else r) := by
  intro a b
  split
  next h => exact left a ((cut x d k).mpr h)
  next h => exact right (Nat.le_of_not_lt (mt (cut x d k).mp h)) b

private theorem finish (x d : Nat) (f : Nat → Nat) (k l r : Nat)
    (small : Piece x d f 0 (k+1) l) (large : f (x.log2 / (d+1)) = r) :
    f (x.log2 / (d+1)) = (if x < 2^((k+1)*(d+1)) then l else r) := by
  split
  next h => exact small (Nat.zero_le _) ((cut x d k).mpr h)
  next => exact large

open Lean Meta

private def power (e : Expr) : Bool :=
  e.isAppOfArity ``Nat.pow 2 || e.isAppOfArity ``HPow.hPow 6

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    (d.value.find? power).isSome && (d.value.find? (·.isAppOf ``Nat.log2)).isSome

private def branch (x : Expr) (d k : Nat) (l r : Expr) : Expr :=
  let nat := mkConst ``Nat
  let threshold := mkNatLit (2^(k*d))
  let test := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) x threshold
  let dec := mkApp2 (mkConst ``Nat.decLt) x threshold
  mkApp5 (mkConst ``ite [1]) nat test dec l r

private def tree (x : Expr) (d : Nat) (f : Expr) (lo hi : Nat) :
    Nat → MetaM (Expr × Expr)
  | 0 => throwError "bit-length tree exceeds depth limit"
  | fuel+1 => do
    let div := mkNatLit (d-1)
    if hi == lo+1 then
      let out := (mkApp f (mkNatLit lo)).headBeta
      let w ← match Kernel.whnf (← getEnv) (← getLCtx) out with
        | .ok w => pure w
        | .error .interrupted => throwInterruptException
        | .error _ => throwError "cannot evaluate bit-length leaf"
      let some n ← getNatValue? w | throwError "bit-length leaf not constant"
      return (mkNatLit n,mkAppN (mkConst ``singleton) #[x,div,f,mkNatLit lo])
    let mid := (lo+hi)/2
    let (l,a) ← tree x d f lo mid fuel
    let (r,b) ← tree x d f mid hi fuel
    return (branch x d mid l r, mkAppN (mkConst ``split)
      #[x,div,f,mkNatLit lo,mkNatLit (mid-1),mkNatLit hi,l,r,a,b])

private def transformPower (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let exponent := e.appArg!
  let plus := exponent.isAppOfArity ``Nat.add 2 || exponent.isAppOfArity ``HAdd.hAdd 6
  let some k ← (if plus then getNatValue? exponent.appArg! else pure (some 0)) | return none
  if k > 16 then return none
  let q := if plus then exponent.appFn!.appArg! else exponent
  let divided := q.isAppOfArity ``Nat.div 2 || q.isAppOfArity ``HDiv.hDiv 6
  let some d ← (if divided then getNatValue? q.appArg! else pure (some 1)) | return none
  if d == 0 || d > 8 then return none
  let log := if divided then q.appFn!.appArg! else q
  unless log.isAppOfArity ``Nat.log2 1 do return none
  let x := log.appArg!
  unless x.isFVar && (← inferType x).isConstOf ``Nat do return none
  let f := mkLambda `q .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkApp2 (mkConst ``Nat.add) (.bvar 0) (mkNatLit k)))
  let actual := mkApp2 (mkConst ``Nat.div) log (mkNatLit d)
  let exp := mkApp2 (mkConst ``Nat.add) actual (mkNatLit k)
  -- Pin ordinary natural operations even in a scope with overloaded syntax.
  unless ← isDefEq e (mkApp f q) do return none
  if divided && !(← isDefEq actual q) then return none
  let size := 32 / d
  let (v,h) ← tree x d f 0 size 7
  let fallback := mkApp2 (mkConst ``Nat.shiftLeft) (mkNatLit 1) exp
  let pf := mkAppN (mkConst ``finish)
    #[x,mkNatLit (d-1),f,mkNatLit (size-1),v,fallback,h,mkApp (mkConst ``binary) exp]
  let pf ← if divided then pure pf else do
    let one ← mkAppM ``Nat.div_one #[log]
    mkEqTrans (← mkEqSymm (← mkCongrArg f one)) pf
  return some (branch x d size v fallback,pf)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := ObservationSelector.bounded do
  unless d.safety == .safe && candidate (← getEnv) d do throwError "expected a Nat bit-length client"
  forallTelescope d.type fun xs _ => do
    let body := (mkAppN d.value xs).headBeta
    let terms ← IO.mkRef (#[] : Array Expr)
    let nodes ← IO.mkRef 0
    body.forEach fun e => do
      nodes.modify (·+1)
      if (← nodes.get) > 512 then throwError "bit-length source limit"
      if power e && !e.hasLooseBVars then terms.modify (·.push e)
    if (← terms.get).size > 4 then throwError "too many powers"
    let mut result := body
    let mut proof ← mkEqRefl body
    for e in ← terms.get do
      let some (v,h) ← transformPower e | continue
      let replace := fun t => result.replace fun a => if a == e then some t else none
      let ctx ← withLocalDeclD `value (mkConst ``Nat) fun t => mkLambdaFVars #[t] (replace t)
      proof ← mkEqTrans proof (← mkCongrArg ctx h)
      result := replace v
    if result == body then throwError "no eligible bit-length decision"
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs result,proof)

def strategy : ObservationSynthesis.Strategy := ⟨"_bounded",candidate,plan⟩

end Sinter.Elab.ObservationBounded
