-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSynthesis

/-!
# A finite observer of a digit stream

Find a literal width and a candidate radix. The shape of the producer,
the ordering of the digits, the weights and the terminal answer all
have to agree by conversion at an arbitrary input. Width bounds the
number of reductions, independently of the number of possible inputs.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationDigits

theorem combine (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    x%a + a*(x/a%b) = x%(a*b) := by
  let u := x % a + a * (x/a%b)
  have lim : u < a * b := by
    calc
      _ < a + a * (x/a%b) := Nat.add_lt_add_right (Nat.mod_lt _ ha) _
      _ = a * (x/a%b+1) := by rw [Nat.mul_succ,Nat.add_comm]
      _ ≤ a*b := Nat.mul_le_mul_left a (Nat.mod_lt _ hb)
  have eq : u + a*b*(x/a/b) = x := by
    unfold u
    rw [Nat.add_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]
  conv => rhs; rw [← eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lim]

private def low (digit : Nat → Nat) (a : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x => digit x + a * low digit a k (x/a)

private theorem recover (digit : Nat → Nat) (a : Nat) (ha : 0 < a)
    (valid : ∀ n, digit n = n%a) (k : Nat) :
    low digit a k = fun n => n % (a^k) := by
  funext x
  induction k generalizing x with
  | zero => exact (Nat.mod_one x).symm
  | succ k ih =>
    rw [low,Nat.pow_succ', ← combine _ _ _ ha (Nat.pow_pos ha),valid,ih]

private def decideBit (x : Nat) := if decide (x%2 = 1) then 1 else 0
private def beqBit (x : Nat) := if x%2 == 1 then 1 else 0

private theorem decideLow (k : Nat) :
    low decideBit 2 k = fun n => n % (2^k) :=
  recover decideBit 2 (by decide)
    (fun n => by unfold decideBit; rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> rfl) k

private theorem beqLow (k : Nat) :
    low beqBit 2 k = fun n => n % (2^k) :=
  recover beqBit 2 (by decide)
    (fun n => by unfold beqBit; rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> rfl) k

private theorem rawLow (a k : Nat) :
    low (fun n => n % (a+1)) (a+1) k = fun n => n % ((a+1)^k) :=
  recover _ _ (Nat.succ_pos a) (fun _ => rfl) k

private def sumBits (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sumBits x k + x / 2^k % 2 * k

private theorem sumBits_spec (x k : Nat) :
    ((List.range k).filter x.testBit).foldl (· + ·) 0 = sumBits x k := by
  induction k with
  | zero => rfl
  | succ k h =>
    rw [List.range_succ,List.filter_append,List.foldl_append,h,sumBits]
    simp only [List.filter_cons, List.filter_nil, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x/2^k) with he | he <;>
      simp [he]
open Lean Meta

/-- For a bounded sum of selected bit positions, eliminate both the
    list and the generic bit probe. This separate law inherits the
    source dependency of Nat.testBit on classical choice. -/
private def sum? (d : DefinitionVal) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``List.foldl 5 do return none
  let xs := e.appArg!
  let mut widths := #[]
  for arg in xs.getAppArgs.take 4 do
    if arg.hasLooseBVars then continue
    if let some n ← getNatValue? arg then widths := widths.push n
  if xs.isAppOfArity ``List.filter 3 && xs.appArg!.isAppOfArity ``List.range 1 then
    if let some n ← getNatValue? xs.appArg!.appArg! then widths := widths.push n
  for w in widths do
    unless 0 < w && w ≤ 32 do continue
    let nat := mkConst ``Nat
    let x := mkBVar 0
    let mut v := mkNatLit 0
    for i in [:w] do
      let q := mkApp2 (mkConst ``Nat.div) x (mkNatLit (2^i))
      let row := mkApp2 (mkConst ``Nat.mul)
        (mkApp2 (mkConst ``Nat.mod) q (mkNatLit 2)) (mkNatLit i)
      v := mkApp2 (mkConst ``Nat.add) v row
    let body := mkLambda `n .default nat v
    let h ← mkFunExt (mkLambda `n .default nat
      (mkApp2 (mkConst ``sumBits_spec) x (mkNatLit w)))
    let eq ← mkEq d.value body
    match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) eq with
    | .ok true => return some (body,h)
    | .error .interrupted => throwInterruptException
    | _ => pure ()
  return none

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.type.isForall && d.type.bindingDomain!.isConstOf ``Nat &&
    d.type.bindingBody!.isConstOf ``Nat && d.value.isLambda &&
    let e := d.value.bindingBody!
    e.getAppNumArgs >= 2 && e.appArg!.isApp && e.appArg!.hasLooseBVars &&
      e.getAppArgs.any fun arg => !arg.hasLooseBVars

-- Only suggest radices from literal constants visible in the two
-- functions and their direct equation helpers. These are search hints.
private def radices (env : Environment) (expr : Expr) : MetaM (Array Nat) := do
  let hints ← IO.mkRef #[2]
  for t in [expr,expr.appArg!] do
    let some name := t.getAppFn.constName? | continue
    let some (.defnInfo d) := env.find? name | continue
    for e in #[d.value] ++ (d.value.getUsedConstants.take 16).filterMap (fun n =>
        if name.isPrefixOf n then (env.find? n).bind (·.value?) else none) do
      if e.approxDepth > 128 then continue
      e.forEach fun x => do
        if let .lit (.natVal n) := x then
          if 2 ≤ n && n ≤ 256 && (← hints.get).size < 6 && !(← hints.get).contains n then
            hints.modify (·.push n)
  hints.get

private def attempt (d : DefinitionVal) (a k : Nat) (h : Expr) : MetaM (Option (Expr × Expr)) := do
  let body := mkLambda `n .default (mkConst ``Nat)
    (mkApp2 (mkConst ``Nat.mod) (.bvar 0) (mkNatLit (a^k)))
  let eq ← mkEq d.value body
  match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) eq with
  | .ok true => return some (body,h)
  | .error .interrupted => throwInterruptException
  | _ => return none

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d && d.safety == .safe do throwError "expected a bounded stream reader"
  let e := d.value.bindingBody!
  if let some sum ← sum? d e then return sum
  let bases ← radices (← getEnv) e
  for arg in e.getAppArgs.take 4 do
    if arg.hasLooseBVars then continue
    let some width ← getNatValue? arg | continue
    if width < 1 || width > 32 then continue
    let k := mkNatLit width
    for law in [``decideLow,``beqLow] do
      if let some p ← attempt d 2 width (mkApp (mkConst law) k) then return p
    for a in bases do
      if let some p ← attempt d a width (mkApp2 (mkConst ``rawLow) (mkNatLit (a-1)) k) then return p
  throwError "no verified digit reconstruction"

def strategy : ObservationSynthesis.Strategy := ⟨"_digits",candidate,plan⟩

end Sinter.Elab.ObservationDigits
