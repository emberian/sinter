-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationBlock
import Sinter.Elab.ObservationPeriod
import Sinter.Elab.ObservationGuard
import Sinter.Elab.ObservationRelink

/-! Lift a periodic scalar observation to a block of updates. The
    procedure checks the original zero and successor equations at
    arbitrary state and counter values. No assumption about the
    benchmark input or the number of wraps enters the proof. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationBlock
open Lean Meta Sinter.Core.Observation.Block Sinter.Core.Observation.Selector

private def nat := mkConst ``Nat

private def stage (f r b : Expr) (m w p : Nat) (law : Expr)
    (prev : Option (Expr × Expr)) : MetaM (Expr × Expr) := do
  let width := mkNatLit w
  let cost := match prev with
    | none => mkApp4 (mkConst ``delta) f r b width
    | some (jump,_) => mkApp3 (mkConst ``twice) r (mkNatLit (w/2)) jump
  let mut vals := #[]
  let mut evidence := mkConst ``True.intro
  for i in [:p] do
    let .ok v := Kernel.whnf (← getEnv) (← getLCtx) (mkApp cost (mkNatLit i)) |
      throwError "block advance did not reduce"
    let some n ← getNatValue? v | throwError "nonliteral block advance"
    if n*4 >= m then throwError "block too large relative to the state cap"
    vals := vals.push (mkNatLit n)
    evidence ← mkAppM ``And.intro #[evidence,← mkEqRefl (mkNatLit n)]
  let fn ← withLocalDeclD `index nat fun i => do
    mkLambdaFVars #[i] (← ObservationGuard.dispatch i vals 128)
  withLocalDeclD `x nat fun x => do
    let v := mkApp2 (mkConst ``Nat.mod) x (mkNatLit p)
    let jump := if fn.bindingBody!.hasLooseBVars then
        Expr.letE `index nat v fn.bindingBody! false
      else fn.bindingBody!
    let h := mkAppN (mkConst ``periodic) #[f,r,b,mkNatLit p,law,width,x]
    let out := mkAppN (mkConst ``onMod) #[cost,fn,mkNatLit (p-1),x,evidence]
    let mut pf ← mkEqSymm h
    if let some (lower,h₀) := prev then
      let half := mkAppN (mkConst ``double) #[f,r,b,mkNatLit (w/2),lower,h₀,v]
      pf ← mkEqTrans pf half
    return (← mkLambdaFVars #[x] jump, ← mkLambdaFVars #[x] (← mkEqTrans pf out))

private def table (f r b : Expr) (m w p : Nat) (law : Expr) : MetaM (Expr × Expr) := do
  let mut k := w
  -- When a residual call still performs a fold, tabulate one step
  -- first. Repeated doubling only reduces the previous small table.
  let base := if (f.find? fun t => t.isConstOf ``List.foldl || t.isConstOf ``Array.foldl).isSome then 1 else 8
  while k > base && k % 2 == 0 do k := k / 2
  let mut prev ← stage f r b m k p law none
  while k < w do
    k := 2*k
    prev ← stage f r b m k p law (some prev)
  return prev

private def operands (e : Expr) (op impl : Name) : MetaM (Expr × Expr) := do
  unless e.isAppOfArity op 6 || e.isAppOfArity impl 2 do throwError "expected {impl}"
  let a := e.appFn!.appArg!
  let b := e.appArg!
  unless ← isDefEq e (mkApp2 (mkConst impl) a b) do throwError "nonstandard {impl}"
  return (a,b)

private def add (e : Expr) := operands e ``HAdd.hAdd ``Nat.add

private def stride (arg i s : Expr) : MetaM Nat := do
  if arg == s then return 0
  let (state,k) ← add arg
  unless state == s do throwError "unrecognized state input"
  if k == i then return 1
  let (counter,r) ← operands k ``HMul.hMul ``Nat.mul
  unless counter == i do throwError "unrecognized phase"
  let some n ← getNatValue? r | throwError "nonconstant stride"
  return n

abbrev Cut := Name × Name × Name
private structure Proposal where
  producer : Name
  value : Expr
  proof : Expr
  period : Nat
  deriving Inhabited

private def propose (d : DefinitionVal) (cuts : Array Cut) (w : Nat) : MetaM Proposal := do
  let orig := mkConst d.name
  withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
    let succ := mkApp2 orig (mkApp (mkConst ``Nat.succ) i) s
    let e ← withTransparency .all <| whnf succ
    unless e.isAppOfArity d.name 2 && e.appFn!.appArg! == i do throwError "no self edge"
    let (a,modulus) ← operands e.appArg! ``HMod.hMod ``Nat.mod
    let some m ← getNatValue? modulus | throwError "variable cap"
    let (left,right) ← add a
    let (state,call,b) ← if left == s then pure (s,right,mkNatLit 0) else do
      let (state,call) ← add left
      let some k ← getNatValue? right | throwError "variable bias"
      pure (state,call,mkNatLit k)
    unless state == s do throwError "not additive"
    let .app (.const name []) arg := call | throwError "unrecognized observation"
    let r := mkNatLit (← stride arg i s)
    let edge := cuts.find? (fun c => c.1 == name)
    let .defnInfo src ← getConstInfo ((edge.map (·.2.1)).getD name) | throwError "unknown function"
    unless src.safety == .safe && src.levelParams.isEmpty do throwError "unsupported function"
    let f := src.value
    let (p,periodProof) ← ObservationPeriod.infer f
    let (jump,summary) ← table f r b m w p periodProof
    let base ← mkLambdaFVars #[s] (← mkEqRefl s)
    let step ← match edge with
      | some (_,_,link) =>
        let ctx ← withLocalDeclD `g src.type fun g =>
          mkLambdaFVars #[g] (e.replace fun a => if a.isConstOf name then some g else none)
        mkCongrArg ctx (mkConst link)
      | none => mkEqRefl succ
    let step ← mkLambdaFVars #[i,s] step
    let proof := mkAppN (mkConst ``correct) #[f,r,b,modulus,orig,mkNatLit w,jump,base,step,summary]
    let out := mkAppN (mkConst ``fast) #[f,r,b,modulus,mkNatLit w,jump,i,s]
    return ⟨name,← mkLambdaFVars #[i,s] out,proof,p⟩

/-- Ask whether a checked replacement reveals a new transition law in
    its caller. Consume only the replacement used by that proof. -/
def plan (d : DefinitionVal) (cuts : Array Cut) (target : Name) (w := 16) : MetaM (Name × Nat) := do
  unless 2 ≤ w && w ≤ 64 do throwError "block width out of range"
  let q ← propose d cuts w
  addDecl (.defnDecl {name := target, levelParams := [], type := d.type, value := q.value,
                      hints := .abbrev, safety := .safe})
  let type ← mkEq (mkConst d.name) (mkConst target)
  addDecl (.thmDecl {name := target.appendAfter "_link",levelParams := [],type,value := q.proof})
  return (q.producer,q.period)

end Sinter.Elab.ObservationBlock
