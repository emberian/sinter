-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSynthesis
import Sinter.Core.ObservationSelector

/-! Split a finite selector in a list or conditional observation. Payloads and
the enclosing function's arguments remain symbolic in every branch.
Different occurrences of the same selector share one decision. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSelector
open Lean Meta Elab Command Sinter.Core.Observation.Selector

private structure Key where
  term : Expr
  input : Expr
  width : Nat

private def modulo (e : Expr) : Bool :=
  e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``Nat.mod 2

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.type.getForallBody.isConstOf ``Nat && (d.value.find? modulo).isSome &&
    (d.value.find? (fun e => e.isAppOfArity ``List.cons 3 || e.isAppOfArity ``List.foldl 5 ||
      e.isAppOfArity ``ite 5)).isSome

/-- A decision can move before a branch. Avoid promoting an arbitrary
    computation to an unconditional selector. A constant divisor also
    allows digit observations such as (x / 10) % 10. -/
private def dividend (x : Expr) : MetaM Bool := do
  if x.isFVar then return true
  unless x.isAppOfArity ``HDiv.hDiv 6 || x.isAppOfArity ``Nat.div 2 do return false
  let a := x.appFn!.appArg!
  unless a.isFVar && (← inferType a).isConstOf ``Nat do return false
  let some n ← getNatValue? x.appArg! | return false
  if n == 0 then return false
  isDefEq x (mkApp2 (mkConst ``Nat.div) a (mkNatLit n))

private def keys (e : Expr) : MetaM (Array Key) := do
  let terms ← IO.mkRef (#[] : Array Expr)
  e.forEach fun t => do
    if modulo t && !t.hasLooseBVars then terms.modify (·.push t)
  let mut out : Array Key := #[]
  for t in ← terms.get do
    let x := t.appFn!.appArg!
    unless ← dividend x do continue
    let some n ← getNatValue? t.appArg! | continue
    if n < 2 || n > 32 then continue
    unless (← inferType x).isConstOf ``Nat do continue
    unless ← isDefEq t (mkApp2 (mkConst ``Nat.mod) x (mkNatLit n)) do continue
    if out.size ≥ 8 then throwError "more than eight distinct selectors"
    out := out.push (Key.mk t x n)
  if out.isEmpty then throwError "no bounded Nat selector"
  return out.qsort (·.width < ·.width)

/-- If one selector determines another, specialize their common
    refinement once. E.g. x % 10 determines x % 2, but x % 3 does not.
    Rewriting the smaller selector before case generation avoids
    unreachable combinations, with a proof for symbolic x. -/
private def coalesce (body : Expr) (indices : Array Key) :
    MetaM (Expr × Array Key × Expr) := do
  let mut cur := body
  let mut proof ← mkEqRefl body
  let mut needed := #[]
  let mut size := 1
  for key in indices do
    let some other := indices.find? (fun t =>
        t.input == key.input && t.width > key.width && t.width % key.width == 0)
      | do
        size := size * key.width
        if size > 32 then throwError "selector product exceeds 32 cases"
        needed := needed.push key
        continue
    let m := mkNatLit key.width
    let n := mkNatLit other.width
    let dvd := mkApp3 (mkConst ``Nat.dvd_of_mod_eq_zero) m n (← mkEqRefl (mkNatLit 0))
    let eq := mkApp4 (mkConst ``Nat.mod_mod_of_dvd) m n key.input dvd
    let use := fun v => cur.replace fun t => if t == key.term then some v else none
    let ctx ← withLocalDeclD `slot (mkConst ``Nat) fun i => mkLambdaFVars #[i] (use i)
    proof ← mkEqTrans proof (← mkCongrArg ctx (← mkEqSymm eq))
    cur := use (mkApp2 (mkConst ``Nat.mod) other.term m)
  return (cur,needed,proof)

private def plus (e : Expr) (n : Nat) :=
  if n == 0 then e else mkApp2 (mkConst ``Nat.add) e (mkNatLit n)

/-- The original program itself computes each branch. Permit literals
    and a symbolic input with a bounded additive offset. -/
private def payload (e : Expr) : MetaM Expr := do
  let mut w := e
  let mut offset := 0
  for _ in [:33] do
    match Kernel.whnf (← getEnv) (← getLCtx) w with
    | .ok v => w := v
    | .error .interrupted => throwInterruptException
    | .error _ => throwError "selector branch reduction failed"
    if w.isFVar then return plus w offset
    if let some n ← getNatValue? w then return mkNatLit (n+offset)
    if w.isAppOfArity ``Nat.succ 1 then
      offset := offset+1
      w := w.appArg!
    else if w.isAppOfArity ``Nat.add 2 || w.isAppOfArity ``HAdd.hAdd 6 then
      let some n ← getNatValue? w.appArg! | break
      if offset+n > 4096 then break
      offset := offset+n
      w := w.appFn!.appArg!
    else break
  throwError "branch retains a nontrivial payload headed by {w.getAppFn}"

private def pick (i : Expr) (rows : Array Expr) : MetaM Expr := do
  let freq := fun (x : Expr) => rows.foldl (fun n y => if x == y then n+1 else n) (0 : Nat)
  let common := rows.foldl (fun x y => if freq y > freq x then y else x) rows[0]!
  -- Sorted runs can avoid multiple independent equality tests.
  let mut transitions := #[]
  for j in [:rows.size-1] do
    unless rows[j]! == rows[j+1]! do transitions := transitions.push j
  if transitions.size < rows.size - freq common then
    let mut out := rows.back!
    for j in transitions.reverse do
      let test ← mkAppM ``LT.lt #[i,mkNatLit (j+1)]
      out ← mkAppM ``ite #[test,rows[j]!,out]
    return out
  let mut result := common
  for (v,j) in rows.toList.zipIdx.reverse do
    if v == common then continue
    let test ← mkEq i (mkNatLit j)
    result ← mkAppM ``ite #[test,v,result]
  return result

private def split (body : Expr) : List Key → MetaM (Expr × Expr)
  | [] => do
    let out ← payload body
    match Kernel.isDefEq (← getEnv) (← getLCtx) body out with
    | .ok true => pure ()
    | .error .interrupted => throwInterruptException
    | _ => throwError "branch failed conversion"
    return (out,← mkEqRefl out)
  | key :: rest => withLocalDeclD `selector (mkConst ``Nat) fun i => do
    let gen := body.replace fun t => if t == key.term then some i else none
    let mut rows := #[]
    let mut proof := mkConst ``True.intro
    for k in [:key.width] do
      let (v,h) ← split (gen.replaceFVar i (mkNatLit k)) rest
      rows := rows.push v
      proof ← mkAppM ``And.intro #[proof,h]
    let answer ← pick i rows
    let src ← mkLambdaFVars #[i] gen
    let dst ← mkLambdaFVars #[i] answer
    let h := mkAppN (mkConst ``onMod) #[src,dst,mkNatLit (key.width-1),key.input,proof]
    let out := if !answer.containsFVar i.fvarId! then answer else Expr.letE `selector (mkConst ``Nat) key.term (answer.abstract #[i]) false
    return (out,h)

private def propose (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless d.levelParams.isEmpty && candidate (← getEnv) d do
    throwError "expected a monomorphic Nat observation with a list or conditional and bounded selector"
  forallTelescope d.type fun xs _ => do
    let body ← zetaReduce (mkAppN d.value xs).headBeta
    let nodes ← IO.mkRef (0 : Nat)
    body.forEach fun _ => do
      nodes.modify (· + 1)
      if (← nodes.get) > 1024 then throwError "selector source exceeds 1024 distinct subexpressions"
    let (reduced,indices,equal) ← coalesce body (← keys body)
    let (value,h) ← split reduced indices.toList
    let mut proof ← mkEqTrans equal h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    logInfo m!"symbolic selector widths {indices.toList.map Key.width}"
    return (← mkLambdaFVars xs value,proof)

/-- Limit the proposal independently of the surrounding elaborator.
    Kernel checking of the published theorem still runs under the
    command's own budget. -/
def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let used := (← IO.getNumHeartbeats) - (← getInitHeartbeats)
  let limit ← getMaxHeartbeats
  let bound := used + 50000000
  let cap := if limit == 0 then bound else min limit bound
  tryCatchRuntimeEx
    (controlAt CoreM fun run =>
      withReader (fun (ctx : Core.Context) => {ctx with maxHeartbeats := cap}) (run (propose d)))
    fun ex => do
      if ex.isMaxHeartbeat || ex.isMaxRecDepth then
        throwError "selector reduction budget exhausted"
      throw ex

def strategy : ObservationSynthesis.Strategy := ⟨"_selector",candidate,plan⟩

elab "synthesize_selector " source:ident " as " target:ident : command =>
  strategy.named source target

end Sinter.Elab.ObservationSelector
