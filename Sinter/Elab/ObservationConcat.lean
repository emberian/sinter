-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Sinter.Core.ObservationConcat
import Sinter.Elab.ObservationSpine
import Sinter.Elab.ObservationGuard

/-!
# Fold over the fragments of a constructed string

Expose only the operand of a fold. Preserve the original wrapper for
clients which need the string itself. Limit expansion to small producers.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationConcat
open Lean Meta Sinter.Core.Observation.Concat

private def stringFold (e : Expr) : Bool :=
  e.isAppOfArity ``String.foldl 4 || e.isAppOfArity ``String.foldr 4

private def listFold (e : Expr) : Bool :=
  e.isAppOfArity ``List.foldl 5 || e.isAppOfArity ``List.foldr 5

private def client (e : Expr) : Bool :=
  stringFold e || (listFold e && e.appArg!.isAppOfArity ``String.toList 1)

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.safety == .safe &&
    (d.value.find? client).isSome

-- Exposing a logical body would bypass its runtime replacement.
private def ordinary (env : Environment) (n : Name) : Bool :=
  !isExtern env n && (Compiler.getImplementedBy? env n).isNone &&
    ((Compiler.CSimp.ext.getState env).map.find? n).isNone

private def wrapper (env : Environment) (e : Expr) : Bool := Id.run do
  let some n := e.getAppFn.constName? | return false
  unless ordinary env n do return false
  if let some i := env.getModuleIdxFor? n then
    if [`Init,`Lean,`Std].contains env.header.moduleNames[i.toNat]!.getRoot then return false
  let some (.defnInfo d) := env.find? n | return false
  return d.type.getForallBody.isConstOf ``String && d.safety == .safe &&
    d.type.getForallArity == e.getAppNumArgs && d.value.approxDepth ≤ 64 &&
    e.getAppArgs.all (fun x => x.isFVar || x.isConst || x.isLit)

private def expose (env : Environment) (e : Expr) : MetaM Expr := do
  let budget ← IO.mkRef 0
  Meta.transform e (pre := fun t => do
    budget.modify (·+1)
    if (← budget.get) > 2048 then throwError "string fold exposure limit"
    if let .letE _ _ v body _ := t then
      if client body then
        let operand := if listFold body then body.appArg!.appArg! else body.appArg!
        if operand == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
          return .visit (body.instantiate1 v)
    unless client t do return .continue
    let arg := t.appArg!
    let list := listFold t
    let mut src := if list then arg.appArg! else arg
    for _ in [:4] do
      unless wrapper env src do break
      let some u ← unfoldDefinition? src | break
      src := u.headBeta
    return .done (mkApp t.appFn! (if list then mkApp arg.appFn! src else src)))

private def strings? (env : Environment) (t : Expr) : Option (Array String) := do
  let some n := t.constName? | none
  guard (ordinary env n)
  let some (.defnInfo d) := env.find? n | none
  guard (d.safety == .safe && d.levelParams.isEmpty && d.value.isAppOfArity ``List.toArray 2)
  let mut e := d.value.appArg!
  let mut out := #[]
  for _ in [:33] do
    if e.isAppOfArity ``List.nil 1 then return out
    guard (e.isAppOfArity ``List.cons 3)
    let .lit (.strVal s) := e.appFn!.appArg! | none
    guard (s.utf8ByteSize ≤ 24)
    out := out.push s
    e := e.appArg!
  none

/-- Compile literal fragments once. The proposed tree maps the original
    index to a packed scale and offset. Zero encodes the identity action.
    Reusing a let-bound seed matters when the input is itself a fold. -/
private def table? (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``String.foldl 4 do return none
  let #[α,step,z,text] := e.getAppArgs | return none
  unless α.isConstOf ``Nat && text.isAppOfArity ``getElem 8 do return none
  let #[_,idx,_,_,_,a,i,_] := text.getAppArgs | return none
  unless idx.isAppOfArity ``Fin 1 && a.isConst do return none
  let some names := strings? (← getEnv) a | return none
  let .lam _ _ (.lam _ _ r _) _ := step | return none
  unless r.isAppOfArity ``HMod.hMod 6 || r.isAppOfArity ``Nat.mod 2 do return none
  let add := r.appFn!.appArg!
  unless add.isAppOfArity ``HAdd.hAdd 6 || add.isAppOfArity ``Nat.add 2 do return none
  let prod := add.appFn!.appArg!
  unless prod.isAppOfArity ``HMul.hMul 6 || prod.isAppOfArity ``Nat.mul 2 do return none
  unless prod.appFn!.appArg! == .bvar 1 && add.appArg!.isAppOfArity ``Char.toNat 1 &&
      add.appArg!.appArg! == .bvar 0 do return none
  unless ← isDefEq idx.appArg! (← mkAppM ``Array.size #[a]) do return none
  if prod.appArg!.hasLooseBVars || r.appArg!.hasLooseBVars then return none
  let some b ← getNatValue? prod.appArg! | return none
  let some m ← getNatValue? r.appArg! | return none
  if b < 2 || b > 65536 then return none
  let coefficients := names.map fun s => weight b s.toList
  let maxOffset := coefficients.foldl (fun acc v => max acc v.2) 0
  let q := 2^(maxOffset.log2+1)
  let mut rows := #[]
  let mut proof := mkConst ``True.intro
  for s in names, (scale,offset) in coefficients do
    let v := if s.isEmpty then 0 else scale*q+offset
    if v ≥ 2^61 then return none
    rows := rows.push (mkNatLit v)
    let eq ← mkEqRefl (mkApp2 (mkConst ``decode) (mkNatLit q) (mkNatLit v))
    proof ← mkAppM ``And.intro #[proof,eq]
  let f ← withLocalDeclD `index (mkConst ``Nat) fun x => do
    mkLambdaFVars #[x] (← ObservationGuard.dispatch x rows 32)
  let args := #[a,mkNatLit b,mkNatLit q,f,proof,i,mkNatLit m,z]
  let pf := mkAppN (mkConst ``table) args
  let some (_,lhs,_) := (← inferType pf).eq? | return none
  unless ← isDefEq lhs e do return none
  let key ← mkAppM ``Fin.val #[i]
  let out ← withLetDecl `seed (mkConst ``Nat) z fun seed => do
    let some (_,_,.letE _ ty _ body _) := (← inferType (mkApp pf.appFn! seed)).eq?
      | throwError "unexpected table theorem"
    withLetDecl `slot (mkConst ``Nat) key fun slot => do
      let selected := (mkApp f slot).headBeta
      mkLetFVars #[seed,slot] (.letE `action ty selected body false)
  return some {expr := out,proof? := some pf}

private def tables (v : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext (config := {maxSteps := 5000, zeta := false, zetaDelta := false})
    (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Simp.main v ctx (methods := {post := fun e => do
    if let some result ← table? e then return .done result
    return .done {expr := e}})
  return r

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d && ordinary env d.name do throwError "expected a string fold"
  ObservationSpine.screen env d
  let exposed ← expose env d.value
  let mut thms : SimpTheorems := {}
  for n in [``appendL,``appendR,``pushL,``pushR,``listL,``listR] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := {maxSteps := 4000, zeta := false, zetaDelta := false})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp exposed ctx
  let out ← tables r.expr
  unless stats.usedTheorems.toArray.any (fun t => thms.isLemma t) || out.proof?.isSome do
    throwError "no concatenation, character-list conversion or table consumed"
  return (out.expr,← mkEqTrans (← r.getProof) (← out.getProof))

def strategy : ObservationSynthesis.Strategy := ⟨"_concat",candidate,plan⟩
end Sinter.Elab.ObservationConcat
