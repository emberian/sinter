-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSynthesis
import Sinter.Core.ObservationSelector

/-! Split a finite selector in a list or conditional observation. Payloads and
the enclosing function's arguments remain symbolic in every branch.
Different occurrences of the same selector share one decision. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSelector
open Lean Meta Elab Command Sinter.Core.Observation.Selector

structure Key where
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

/-- For each dividend, keep pairwise coprime periods. A new modulus
    can connect several groups. Taking their LCM removes unreachable
    tuples, e.g. x % 8 and x % 12 have just 24 joint cases. Splitting
    coprime periods separately keeps the existing nested decisions. -/
def periods (indices : Array Key) (limit : Nat := 32) : MetaM (Array Key) := do
  let mut groups : Array Key := #[]
  for key in indices do
    let (linked,rest) := groups.partition fun g =>
      g.input == key.input && Nat.gcd g.width key.width > 1
    let width := linked.foldl (fun w g => Nat.lcm w g.width) key.width
    if width > limit then throwError "joint selector period {width} exceeds {limit} cases"
    let term := if width == key.width then key.term
      else mkApp2 (mkConst ``Nat.mod) key.input (mkNatLit width)
    groups := rest.push {key with term, width}
  if groups.foldl (fun n g => n * g.width) 1 > limit then
    throwError "selector product exceeds {limit} cases"
  return groups.qsort (·.width < ·.width)

/-- Use divisibility to project the chosen period onto each original
    selector. The proof checks the proposed refinement for symbolic x
    independently of the algorithm that proposed it. -/
def projectTo (body : Expr) (indices needed : Array Key) :
    MetaM (Expr × Expr) := do
  let mut cur := body
  let mut proof ← mkEqRefl body
  for key in indices do
    let some other := needed.find? (fun t =>
        t.input == key.input && t.width % key.width == 0)
      | throwError "uncovered selector"
    if key.term == other.term then continue
    let m := mkNatLit key.width
    let n := mkNatLit other.width
    let dvd := mkApp3 (mkConst ``Nat.dvd_of_mod_eq_zero) m n (← mkEqRefl (mkNatLit 0))
    let eq := mkApp4 (mkConst ``Nat.mod_mod_of_dvd) m n key.input dvd
    let use := fun v => cur.replace fun t => if t == key.term then some v else none
    let ctx ← withLocalDeclD `slot (mkConst ``Nat) fun i => mkLambdaFVars #[i] (use i)
    proof ← mkEqTrans proof (← mkCongrArg ctx (← mkEqSymm eq))
    cur := use (mkApp2 (mkConst ``Nat.mod) other.term m)
  return (cur,proof)

private def coalesce (body : Expr) (indices : Array Key) :
    MetaM (Expr × Array Key × Expr) := do
  let needed ← periods indices
  let (reduced,proof) ← projectTo body indices needed
  return (reduced,needed,proof)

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

private def pick (boolEq : Bool) (i : Expr) (rows : Array Expr) : MetaM Expr := do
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
    let test ← if boolEq then
        -- The discriminator uses ordinary Nat equality, even under
        -- a client's local BEq instance.
        let nat := mkConst ``Nat
        let inst := mkApp2 (mkConst ``instBEqOfDecidableEq [0]) nat (mkConst ``instDecidableEqNat)
        let eq := mkApp4 (mkConst ``BEq.beq [0]) nat inst i (mkNatLit j)
        mkEq eq (mkConst ``Bool.true)
      else mkEq i (mkNatLit j)
    result ← mkAppM ``ite #[test,v,result]
  return result

/-- Discharge one concrete leaf by conversion. -/
def literal (body : Expr) : MetaM (Expr × Expr) := do
  let out ← payload body
  match Kernel.isDefEq (← getEnv) (← getLCtx) body out with
  | .ok true => return (out,← mkEqRefl out)
  | .error .interrupted => throwInterruptException
  | _ => throwError "branch failed conversion"

private def bindDecision (i term value : Expr) :=
  if !value.containsFVar i.fvarId! then value
  else Expr.letE `selector (mkConst ``Nat) term (value.abstract #[i]) false

/-- Estimate the longest branch path. A second remainder must save at
    least two tests before we prefer it. This is a heuristic only. -/
private def depth : Expr → Nat
  | .letE _ _ _ body _ => depth body
  | e@(.app (.app _ a) b) =>
    if e.isAppOfArity ``ite 5 then 1 + max (depth a) (depth b) else 0
  | _ => 0

/-- Reindex the compact rows without evaluating any extra source terms.
    Unreachable pairs take the first reachable answer in their row.
    Both axes can read the original dividend at runtime. -/
private def nested (boolEq : Bool) (a b : Key) (rows : Array Expr) : MetaM Expr := do
  withLocalDeclD `outer (mkConst ``Nat) fun i =>
    withLocalDeclD `inner (mkConst ``Nat) fun j => do
      let mut outer := #[]
      for u in [:a.width] do
        let mut inner := Array.replicate b.width rows[u]!
        for k in [:rows.size] do
          if k % a.width != u then continue
          inner := inner.set! (k % b.width) rows[k]!
        outer := outer.push (bindDecision j b.term (← pick boolEq j inner))
      return bindDecision i a.term (← pick boolEq i outer)

private inductive Layout where
  | auto | flat | nested
  deriving BEq

private structure Axes where
  a : Key
  b : Key
  force : Bool

/-- Only consider two-axis alternatives fitting the original budget.
    The output is a layout choice. The proof always covers the joint
    image once, including when the original Cartesian product is larger. -/
private def axes? (layout : Layout) (raw needed : Array Key) : Option Axes := do
  guard (layout != .flat && needed.size == 1)
  let some period := needed[0]? | none
  for a in raw do
    for b in raw do
      if a.width < b.width && b.width < period.width && a.width * b.width ≤ 32 &&
          Nat.lcm a.width b.width == period.width then
        return ⟨a,b,layout == .nested⟩
  none

private def splitUsing (boolEq : Bool) (axes : Option Axes) (leaf : Expr → MetaM (Expr × Expr))
    (body : Expr) : List Key → MetaM (Expr × Expr)
  | [] => leaf body
  | key :: rest => withLocalDeclD `selector (mkConst ``Nat) fun i => do
    let gen := body.replace fun t => if t == key.term then some i else none
    let mut rows := #[]
    let mut proof := mkConst ``True.intro
    for k in [:key.width] do
      let (v,h) ← splitUsing boolEq none leaf (gen.replaceFVar i (mkNatLit k)) rest
      rows := rows.push v
      proof ← mkAppM ``And.intro #[proof,h]
    let answer ← pick boolEq i rows
    let src ← mkLambdaFVars #[i] gen
    let finish := fun value => do
      let dst ← mkLambdaFVars #[i] value
      pure (mkAppN (mkConst ``onMod) #[src,dst,mkNatLit (key.width-1),key.input,proof])
    if let some p := axes then
      let tree ← nested boolEq p.a p.b rows
      if p.force || depth tree + 1 < depth answer then
        -- Prove the tree correct at each joint residue, then remove
        -- the redundant common reduction by divisibility.
        let (reduced,eq) ← projectTo tree #[p.a,p.b] #[key]
        let rhs := reduced.replace fun t => if t == key.term then some i else none
        return (tree,← mkEqTrans (← finish rhs) (← mkEqSymm eq))
    return (bindDecision i key.term answer,← finish answer)

/-- Construct the decision tree and its proof together. A leaf can
    also be answered by a premise about an abstract producer. -/
def splitWith (leaf : Expr → MetaM (Expr × Expr)) (body : Expr) (indices : List Key) :=
  splitUsing false none leaf body indices

/-- The same contract using Boolean equality for point decisions.
    Each selected answer is still checked by the kernel at its index. -/
def splitBoolWith (leaf : Expr → MetaM (Expr × Expr)) (body : Expr) (indices : List Key) :=
  splitUsing true none leaf body indices

private def extract (d : DefinitionVal) (xs : Array Expr) : MetaM (Expr × Array Key) := do
  unless d.levelParams.isEmpty && candidate (← getEnv) d do
    throwError "expected a monomorphic Nat observation with a list or conditional and bounded selector"
  let body ← zetaReduce (mkAppN d.value xs).headBeta
  let nodes ← IO.mkRef (0 : Nat)
  body.forEach fun _ => do
    nodes.modify (· + 1)
    if (← nodes.get) > 1024 then throwError "selector source exceeds 1024 distinct subexpressions"
  return (body,← keys body)

/-- Reduce redundant selectors before constructing a concrete or parametric plan. -/
def prepare (d : DefinitionVal) (xs : Array Expr) : MetaM (Expr × Array Key × Expr) := do
  let (body,raw) ← extract d xs
  coalesce body raw

private def propose (layout : Layout) (d : DefinitionVal) : MetaM (Expr × Expr) := do
  forallTelescope d.type fun xs _ => do
    let (body,raw) ← extract d xs
    let (reduced,indices,equal) ← coalesce body raw
    let axes := axes? layout raw indices
    if layout == .nested && axes.isNone then throwError "no alternate selector layout"
    let (value,h) ← splitUsing false axes literal reduced indices.toList
    let mut proof ← mkEqTrans equal h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    logInfo m!"symbolic selector widths {indices.toList.map Key.width}"
    return (← mkLambdaFVars xs value,proof)

/-- Limit the proposal independently of the surrounding elaborator.
    Kernel checking of the published theorem still runs under the
    command's own budget. -/
def bounded {α : Type} (proposal : MetaM α) : MetaM α := do
  let used := (← IO.getNumHeartbeats) - (← getInitHeartbeats)
  let limit ← getMaxHeartbeats
  let bound := used + 50000000
  let cap := if limit == 0 then bound else min limit bound
  tryCatchRuntimeEx
    (controlAt CoreM fun run =>
      withReader (fun (ctx : Core.Context) => {ctx with maxHeartbeats := cap}) (run proposal))
    fun ex => do
      if ex.isMaxHeartbeat || ex.isMaxRecDepth then
        throwError "selector reduction budget exhausted"
      throw ex

def plan (d : DefinitionVal) := bounded (propose .auto d)

def strategy : ObservationSynthesis.Strategy := ⟨"_selector",candidate,plan⟩

elab "synthesize_selector " source:ident " as " target:ident : command =>
  strategy.named source target

/-- Use the same independently checked layouts in named trials and entry search. -/
def layouts : List ObservationSynthesis.Strategy := [
    ⟨"_flat",candidate,fun d => bounded (propose .flat d)⟩,
    ⟨"_nested",candidate,fun d => bounded (propose .nested d)⟩]

elab "trial_selector_layouts " source:ident " as " target:ident : command =>
  ObservationSynthesis.trials (fun _ _ => layouts) source target

end Sinter.Elab.ObservationSelector
