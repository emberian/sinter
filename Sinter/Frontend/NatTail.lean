/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.TypedCore

/-! Saturated, function-valued natural recursion. Tail calls become jumps.
    Other fully applied calls share a direct recursive worker. -/
set_option autoImplicit false
namespace Sinter.Frontend.NatTail

/-- Keep de Bruijn indices until erasure. The state parameters are the
    innermost binders, then the IH, then the predecessor. -/
inductive Edge where
  | next (args : List KExpr)
  | done (value : KExpr)
  | branch (test : KExpr) (yes no : Edge)
  deriving Inhabited

private def uses (i : Nat) : KExpr → Bool
  | .bvar j => i == j
  | .app a b => uses i a || uses i b
  | .lam _ t b | .forallE _ t b => uses i t || uses (i+1) b
  | .letE _ t v b => uses i t || uses i v || uses (i+1) b
  | .proj _ _ e => uses i e
  | _ => false

private def edge? (arity : Nat) : Nat → KExpr → Option Edge
  | 0, _ => none
  | fuel+1, e => do
    let (head,args) := e.getAppFnArgs
    if head == .bvar arity then
      guard (args.length == arity && !args.any (uses arity))
      return .next args
    if !uses arity e then return .done e
    let .const name _ := head | none
    let [_,_,test,yes,no] := args | none
    guard (name == .mkSimple "ite" && !uses arity test)
    return .branch test (← edge? arity fuel yes) (← edge? arity fuel no)

private def peel : Nat → KExpr → Option KExpr
  | 0, e => some e
  | n+1, .lam _ _ b => peel n b
  | _, _ => none

structure Plan where
  types : List KExpr
  zero : KExpr
  step : Edge

inductive Strategy where
  | loop (plan : Plan)
  | direct (types : List KExpr)

/-- Count arguments on the current application spine only. An IH passed
    as a value, even to a saturated outer call, would still need a PAP. -/
private def saturated (arity ih pending : Nat) : KExpr → Bool
  | .bvar j => j != ih || pending == arity
  | .app f a => saturated arity ih (pending+1) f && saturated arity ih 0 a
  | .lam _ t b | .forallE _ t b =>
    !uses ih t && saturated arity (ih+1) 0 b
  | .letE _ t v b =>
    !uses ih t && saturated arity ih 0 v && saturated arity (ih+1) 0 b
  | .proj _ _ x => saturated arity ih 0 x
  | _ => true

/-- Dependent motives and erased arguments keep the ordinary fold ABI.
    Both minors must actually *produce functions* before any state is
    supplied, or changing evaluation order could evaluate a branch early. -/
def plan? (env : CompileEnv) (motive base step : KExpr) (arity : Nat) : Option Strategy := do
  guard (0 < arity && arity ≤ 12)
  let .lam _ _ ty := motive | none
  guard (!uses 0 ty)
  let types := binderTypes (substBVar0 0 (.sort .zero) ty)
  guard (types.length == arity && !types.any (isErasedParamType env))
  for (t,i) in types.zipIdx do
    guard (!((List.range i).any fun j => uses j t))
  let zero ← peel arity base
  let body ← peel (arity+2) step
  guard (uses arity body)
  if let some edge := edge? arity 64 body then return .loop ⟨types,zero,edge⟩
  guard (saturated arity arity 0 body)
  return .direct types

/-- Pass the predecessor function directly to the step. It may be
    invoked any number of times and with different states. -/
def recurse {σ α : Type} (z : σ → α) (step : Nat → (σ → α) → σ → α) : Nat → σ → α
  | 0, s => z s
  | n+1, s => step n (recurse z step n) s

/-- The projection used by the equation compiler is exactly the previous
    function. Neither linear use nor a tail position is required. -/
theorem recurse_eq_brecOn {σ α : Type} (z : σ → α) (step : Nat → (σ → α) → σ → α)
    (n : Nat) :
    recurse z step n = Nat.brecOn (motive := fun _ => σ → α) n
      (fun m => match m with
        | 0 => fun _ => z
        | i+1 => fun below => step i below.1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s
    rw [recurse, ih]

/-- #tooth A use under a binder must still count its own arguments.
    Nested full calls are valid, but a bare IH or partial call escapes. -/
theorem direct_calls :
    let call := KExpr.app (.bvar 1) (.bvar 0)
    saturated 1 1 0 (.app (.bvar 1) call) = true ∧
    saturated 1 1 0 (.lam .anonymous (.sort .zero) (.app (.bvar 2) (.bvar 0))) = true ∧
    saturated 1 1 0 (.lam .anonymous (.sort .zero) (.bvar 2)) = false ∧
    saturated 1 1 0 (.app (.bvar 0) (.bvar 1)) = false ∧
    saturated 2 1 0 call = false := by decide +kernel

/-- The induction law for the transformation. An early result bypasses
    the remaining predecessors. The state can be an arbitrary product. -/
def descend {σ α : Type} (z : σ → α) (step : Nat → σ → σ ⊕ α) : Nat → σ → α
  | 0, s => z s
  | n+1, s =>
    match step n s with
    | .inr a => a
    | .inl t => descend z step n t

theorem descend_eq {σ α : Type} (z : σ → α) (step : Nat → σ → σ ⊕ α) (n : Nat) :
    descend z step n = Nat.rec (motive := fun _ => σ → α) z
      (fun i ih s => (step i s).elim ih id) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    funext s
    change _ = (step i s).elim (Nat.rec (motive := fun _ => σ → α) z
      (fun j f x => (step j x).elim f id) i) id
    rw [descend, ih]
    cases step i s <;> rfl

/-- #tooth Neither a partial call nor an IH buried in an argument or
    returned through another function permits the back edge. -/
theorem reject_non_tail :
    (edge? 2 8 (.app (.bvar 2) (.bvar 0))).isNone &&
    (edge? 1 8 (.app (.bvar 1) (.app (.bvar 1) (.bvar 0)))).isNone &&
    (edge? 1 8 (.app (.bvar 0) (.bvar 1))).isNone = true := by decide +kernel

end Sinter.Frontend.NatTail
