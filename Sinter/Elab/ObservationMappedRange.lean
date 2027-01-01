-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationMappedRange
import Sinter.Elab.ObservationSpine

/-! Remove an intermediate mapped range without reducing the caller's
other computations. In particular the enclosing match on a tuple may
consume several components of a single shared fold. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationMappedRange
open Lean Meta

private def mapped (e : Expr) : Bool :=
  e.isAppOfArity ``List.map 4 && e.appArg!.isAppOfArity ``List.range 1

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  (d.value.find? mapped).isSome && (d.value.find? (·.isAppOfArity ``List.foldl 5)).isSome

/-- Charge occurrences even in a shared expression DAG. Depth alone
    would not limit the number of application paths explored. -/
private def small : Nat → List Expr → Bool
  | _, [] => true
  | 0, _ => false
  | n+1,e::es =>
    match e with
    | .app f a | .lam _ f a _ | .forallE _ f a _ => small n (f :: a :: es)
    | .letE _ t v b _ => small n (t :: v :: b :: es)
    | .mdata _ v | .proj _ _ v => small n (v :: es)
    | _ => small n es

private structure Site where
  fold : Expr
  plug : Expr → Expr

/-- Only follow strict positions. Never cross a callback binder or
    substitute the selected computation at another occurrence. -/
private def findSite (want : Expr → Bool) : Nat → Expr → Option Site
  | 0, _ => none
  | n+1,e => do
    if e.isAppOfArity ``List.foldl 5 && want e.appArg! then return ⟨e,id⟩
    match e with
    | .app f a =>
      if let some s := findSite want n f then return ⟨s.fold,fun x => .app (s.plug x) a⟩
      let s ← findSite want n a
      return ⟨s.fold,fun x => .app f (s.plug x)⟩
    | .letE name ty v b nd =>
      let s ← findSite want n v
      return ⟨s.fold,fun x => .letE name ty (s.plug x) b nd⟩
    | .mdata m b =>
      let s ← findSite want n b
      return ⟨s.fold,fun x => .mdata m (s.plug x)⟩
    | .proj name i b =>
      let s ← findSite want n b
      return ⟨s.fold,fun x => .proj name i (s.plug x)⟩
    | _ => none

private def splice (s : Site) : MetaM (Expr × Expr) := do
  let args := s.fold.getAppArgs
  let xs := args[4]!
  let h ← mkAppM ``Sinter.Core.Observation.MappedRange.run
    #[xs.appFn!.appArg!,args[2]!,args[3]!,xs.appArg!.appArg!]
  let some (_,_,out) := (← inferType h).eq? | throwError "expected fold equality"
  let k ← withLocalDeclD `answer (← inferType s.fold) fun x => mkLambdaFVars #[x] (s.plug x)
  return (s.plug out,← mkCongrArg k h)

/-- A strict let binding can go away if the input is the sole use.
    Keep all surrounding bindings, including expensive callback captures. -/
private def region : Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "mapped range nesting limit"
  | n+1, e => do
    if let some s := findSite mapped 64 e then return ← splice s
    let .letE name ty v b nd := e | throwError "no strict consumer of a mapped range"
    if mapped v then
      if let some s := findSite (· == .bvar 0) 64 b then
        unless (s.plug (mkConst ``True)).hasLooseBVar 0 || s.fold.appFn!.hasLooseBVar 0 do
          return ← splice ⟨s.fold.instantiate1 v,fun x => (s.plug x).instantiate1 v⟩
    withLocalDeclD name ty fun x => do
      let (out,h) ← region n (b.instantiate1 x)
      return (.letE name ty v (out.abstract #[x]) nd,mkApp (← mkLambdaFVars #[x] h) v)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "expected a safe monomorphic definition"
  unless small 4096 [d.value] do throwError "mapped range occurrence limit"
  ObservationSpine.screen (← getEnv) d
  lambdaTelescope d.value fun xs body => do
    let (out,h) ← region 64 body
    let mut proof := h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs out,proof)

def strategy : ObservationSynthesis.Strategy := ⟨"_mappedRange",candidate,plan⟩

end Sinter.Elab.ObservationMappedRange
