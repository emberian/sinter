-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationRecurrence
import Sinter.Core.ObservationBranch
import Sinter.Core.ObservationArray
import Sinter.Elab.Observation
import Sinter.Elab.ObservationSynthesis
import Sinter.Elab.ObservationAffine

/-! Infer a sufficient loop state by closing the client's observations
under one symbolic step. The inferred coordinates are expressions over
the old state. A successful result includes the pointwise source proof. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationRecurrence
open Lean Meta Elab Command
open Sinter.Core.Observation.Recurrence
open Sinter.Core.Observation

def isLoop (e : Expr) : Bool :=
  e.isAppOfArity ``List.foldl 5 || e.isAppOfArity ``List.foldr 5 ||
  e.isAppOfArity ``Array.foldl 7 || e.isAppOfArity ``Nat.repeat 4

private def context : MetaM Simp.Context := do
  let mut laws ← Observation.rules.getTheorems
  for name in [``List.length_cons,``List.length_nil,``List.length_append,
      ``List.length_reverse,``List.length_map,``List.length_replicate,
      ``List.isEmpty_cons,``List.isEmpty_nil,``List.head?_cons,``List.head?_nil,
      ``List.foldl_reverse,``List.foldr_reverse,``List.foldl_append,``List.foldr_append,
      ``List.foldr_cons,``List.foldr_nil,``List.foldl_cons,``List.foldl_nil,
      ``List.foldr_map,``List.foldl_map,``List.foldl_add_const,``List.foldr_add_const,
      ``List.length_range,``repeatAdd,``List.foldl_filter,``List.foldr_filter,
      ``indexed,``Nat.zero_add,``Nat.one_mul,``Prod.fst_swap,``Prod.snd_swap,
      ``Branch.first,``Branch.second,``Branch.length,``Branch.empty,``Branch.head,
      ``Branch.left,``Branch.right,``Branch.pair,``Branch.same,
      ``Array.size_push,``Array.size_empty,``Array.size_append,``Array.size_map,``Array.size_pop,
      ``Array.foldl_map,``pushLeft,``emptyLeft] do
    laws ← laws.addConst name
  -- Full array folds carry their dependent stop. Match it before
  -- size_push rewrites it into arithmetic.
  laws ← laws.addConst ``pushLeft (post := false)
  laws ← laws.addConst ``emptyLeft (post := false)
  Simp.mkContext (config := {maxSteps := 5000}) (simpTheorems := #[laws])
    (congrTheorems := ← getSimpCongrTheorems)

private def normalize (ctx : Simp.Context) (e : Expr) : MetaM Simp.Result := do
  let (r,_) ← Meta.simp (← zetaReduce e) ctx
  return r

private def uses (s e : Expr) : Bool := e.containsFVar s.fvarId!

/-- A coordinate is a field path, or a unary question about one.
    Stop before a changing element or accumulator can enter its key. -/
private partial def path (s e : Expr) : MetaM Bool := do
  if e == s then return true
  if e.isProj then return ← path s e.projExpr!
  if e.isApp then
    if let some f := e.getAppFn.constName? then
      if let some info := (← getEnv).getProjectionFnInfo? f then
        if e.getAppNumArgs == info.numParams + 1 then return ← path s e.appArg!
  return false

private partial def demands (s e : Expr) : MetaM (Array Expr) := do
  if !uses s e then return #[]
  if e.hasLooseBVars then throwError "bound variable in loop observation"
  if ← path s e then return #[e]
  if !e.isApp then throwError "unsupported use of loop state in {e}"
  let args := e.getAppArgs
  -- A traversal over an accumulated segment is itself an observation.
  -- Its seed and its operation must be independent of that segment.
  if (e.isAppOfArity ``List.foldr 5 || e.isAppOfArity ``List.foldl 5) &&
      !(uses s e.appFn!) && (← path s e.appArg!) then return #[e]
  if e.isAppOfArity ``Array.foldl 7 then
    if (← path s args[4]!) && !uses s e.appFn!.appFn!.appFn! &&
        (← isDefEq args[5]! (mkNatLit 0)) &&
        (← isDefEq args[6]! (← mkAppM ``Array.size #[args[4]!])) then return #[e]
  if e.getAppFn.isConst && (← path s e.appArg!) &&
      (← args.pop.allM isType) && !(← inferType e).isForall then
    return #[e]
  let mut all := #[]
  for a in args.push e.getAppFn do
    all := all ++ (← demands s a)
  return all

private def pack (qs : Array Expr) : MetaM Expr := do
  let mut out := qs.back!
  for q in qs.pop.reverse do out ← mkAppM ``Prod.mk #[q,out]
  return out

private def decode (qs : Array Expr) (t : Expr) : MetaM (Array Expr) := do
  let mut p := t
  let mut fields := #[]
  for _ in qs.pop do
    fields := fields.push (← mkAppM ``Prod.fst #[p])
    p ← mkAppM ``Prod.snd #[p]
  return fields.push p

private def factor (s : Expr) (qs vs : Array Expr) (e : Expr) : MetaM Expr := do
  let body := e.replace fun a => vs[qs.idxOf a]?
  if uses s body then throwError "summary still needs original state in {body}"
  return body

/-- A final observation need not occur in every transition. If a
    retained projection supplies all its inputs, perform it once on exit.
    Keep any coordinate independently demanded by another transition,
    including counts that can be maintained without scanning the input. -/
private def deferTerminal (s : Expr) (qs : Array Expr)
    (edges : Array (Array Expr)) (initial : Nat) : MetaM (Array Expr × Nat) := do
  let fields ← qs.filterM (path s)
  let mut live := #[]
  let mut terminal := 0
  for i in [:qs.size] do
    let q := qs[i]!
    if i < initial && !fields.contains q then
      let residual := q.replace fun e => if fields.contains e then some (.bvar 0) else none
      if !(uses s residual) && !(edges.zipIdx.any fun (deps,j) => j != i && deps.contains q) then
        trace[Sinter.observation] "reconstruct on exit · {q}"
        continue
    live := live.push q
    if i < initial then terminal := terminal+1
  return (live, terminal)

/-- Recovering every field of a product in another order still carries
    the complete state. This test is bounded by the coordinate budget. -/
private def covers (qs : Array Expr) (s : Expr) : Nat → MetaM Bool
  | 0 => pure false
  | fuel+1 => do
    if ← qs.anyM (fun q => isDefEq q s) then return true
    unless (← inferType s).isAppOfArity ``Prod 2 do return false
    unless ← covers qs (← mkAppM ``Prod.fst #[s]) fuel do return false
    covers qs (← mkAppM ``Prod.snd #[s]) fuel

/-- Discover new questions only on the frontier. No per-turn unfolding
    past an already represented question. Reject a request for the entire
    state rather than accidentally retaining the original computation. -/
private def close (ctx : Simp.Context) (s x update finish : Expr) :
    MetaM (Array Expr × Nat) := do
  let mut qs := (← demands s finish).toList.eraseDups.toArray
  let initial := qs.size
  let mut edges := #[]
  if qs.isEmpty then throwError "no state observation"
  let mut i := 0
  while i < qs.size do
    if qs.size > 16 then throwError "loop observation budget exceeded"
    let q := qs[i]!
    if q == s then throwError "a turn requires the entire source state"
    let r ← normalize ctx (q.replaceFVar s update)
    let deps ← demands s r.expr
    edges := edges.push deps
    for field in deps do
      if uses x field then throwError "observation depends on a future input"
      unless qs.contains field do qs := qs.push field
    i := i+1
  deferTerminal s qs edges initial

/-- Late physical choice. Keep algebraic rules available until after
    closing the state, then avoid a stack frame per remaining turn. -/
private def tailSafe (e : Expr) : MetaM Simp.Result := do
  if !(e.find? fun a => a.isConstOf ``Nat.repeat || a.isConstOf ``List.foldr).isSome then
    return {expr := e}
  let mut laws : SimpTheorems := {}
  for n in [``Nat.repeat_eq_repeatTR,``List.foldr_eq_foldl_reverse] do
    laws ← laws.addConst n
  let ctx ← Simp.mkContext (config := {zeta := false}) (simpTheorems := #[laws])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp e ctx).1

/-- Do not extract a loop from a delayed or conditional subexpression.
    An enclosing branch is handled separately by region. -/
private def guarded (s e : Expr) : Bool :=
  (e.find? fun u => uses s u && (u.isLambda || u.isAppOf ``ite ||
    u.isAppOf ``dite || u.isAppOf ``Bool.and || u.isAppOf ``Bool.or)).isSome

private def compile (ctx : Simp.Context) (body loop : Expr) : MetaM (Expr × Expr) := do
  let args := loop.getAppArgs
  let iter := loop.isAppOf ``Nat.repeat
  let array := loop.isAppOf ``Array.foldl
  let rightFold := loop.isAppOf ``List.foldr
  let f := args[if iter then 1 else 2]!
  let seed := args[3]!
  let input := args[if iter then 2 else 4]!
  let elemType := if iter then mkConst ``Unit else args[if rightFold || array then 0 else 1]!
  withLocalDeclD `state (← inferType seed) fun s =>
    withLocalDeclD `element elemType fun x => do
      let params := fun z => if iter then #[z] else if rightFold then #[x,z] else #[z,x]
      let raw := body.replace (fun e => if e == loop then some s else none)
      if guarded s raw then throwError "loop occurs beneath a control boundary"
      let ask ← mkLambdaFVars #[s] raw
      let answer ← normalize ctx raw
      let update := mkAppN f (params s)
      let update := (← unfoldDefinition? update).getD update.headBeta
      let (qs,initial) ← close ctx s x update answer.expr
      let summary ← pack qs
      if (← isDefEq s summary) || ((← qs.allM (path s)) && (← covers qs s 16)) then
        throwError "summary reconstructs the whole state"
      let save ← mkLambdaFVars #[s] summary
      let turn ← normalize ctx (summary.replaceFVar s update)
      let start ← normalize ctx (summary.replaceFVar s seed)
      withLocalDeclD `saved (← inferType summary) fun t => do
        let fields ← decode qs t
        let read ← mkLambdaFVars #[t] (← factor s qs fields answer.expr)
        let next ← mkLambdaFVars (params t) (← factor s qs fields turn.expr)
        let turnProof ← mkLambdaFVars (params s) (← turn.getProof)
        let readProof ← mkLambdaFVars #[s] (← answer.getProof)
        let lemmaName := if iter then ``iterate else if array then ``arrayLeft else if rightFold then ``right else ``left
        let arguments := #[f,save,next,turnProof,ask,read,readProof,
          seed,start.expr,← start.getProof,input]
        let proof ← mkAppM lemmaName (if array then arguments ++ #[args[5]!,args[6]!] else arguments)
        let result ← if iter then mkAppM ``Nat.repeat #[next,input,start.expr]
          else if array then mkAppM ``Array.foldl #[next,start.expr,input,args[5]!,args[6]!]
          else mkAppM (if rightFold then ``List.foldr else ``List.foldl) #[next,start.expr,input]
        logInfo m!"loop summary · {initial} terminal, {qs.size - initial} feedback · {save}"
        -- Rewriting the beta-reduced client here would copy the loop at
        -- each use. Normalize the shared result before introducing its let.
        let residual ← normalize ctx result
        let safe ← tailSafe residual.expr
        let same ← mkEqTrans (← residual.getProof) (← safe.getProof)
        let out := Expr.letE `saved read.bindingDomain! safe.expr read.bindingBody! false
        return (out,← mkEqTrans proof (← mkCongrArg read same))

private def stage (e : Expr) : Bool :=
  e.isAppOfArity ``List.zipIdx 3 || e.isAppOfArity ``List.map 4 ||
  e.isAppOfArity ``List.filter 3 || e.isAppOfArity ``List.reverse 2

private def containsLoop (e : Expr) := (e.find? isLoop).isSome

/-- Open a named producer once, only at a saturated call. Do not unfold
    arbitrary recursion or let a source-level search consume its own output. -/
private def classify (env : Environment) (n : Name) (requested : Option Nat := none) : Option Nat := do
  let some (.defnInfo d) := env.find? n | none
  let arity := d.type.getForallArity
  -- The expression walk visits every partial application of the head.
  -- Only inspect the producer body once all its arguments are present.
  guard (requested.all (· == arity))
  guard (d.safety == .safe && (containsLoop d.value ||
    (d.type.getForallBody.isAppOf ``List && (d.value.find? stage).isSome)))
  return arity

private abbrev Lookup := Name → Nat → Bool

private def direct (env : Environment) : Lookup := fun n arity =>
  (classify env n (some arity)).isSome

private def producer (lookup : Lookup) (e : Expr) : Bool :=
  e.getAppFn.constName?.any fun n => lookup n e.getAppNumArgs

private partial def strip (e : Expr) : Expr :=
  if e.isLambda then strip e.bindingBody! else e

private def candidateWith (lookup : Lookup) (d : DefinitionVal) : Bool :=
  containsLoop d.value || (!producer lookup (strip d.value) &&
    (d.value.find? fun e => e.isApp && producer lookup e).isSome)

private def expose (lookup : Lookup) (e : Expr) : MetaM Expr := do
  -- A call in a callback executes at a different frequency. Opening it
  -- can move an invariant producer into every turn of an inner loop.
  -- The callee is still independently eligible for discovery.
  Meta.transform e (pre := fun a => return if a.isLambda then .done a else .continue)
    (post := fun a => do
      if a.isApp && producer lookup a then
        if let some body ← unfoldDefinition? a then return .done body.headBeta
      return .done a)

/-- Count only directly nested, strict Nat operations. A second use of
    a parent need not charge its children twice. Never float an operation
    out of a branch, a lambda or the loop that guards its evaluation. -/
private structure Sharing where
  ordered : Array Expr := #[]
  reused : Array Expr := #[]

private partial def countUses (a : Sharing) (e : Expr) : MetaM Sharing := do
  let some n := e.getAppFn.constName? | return a
  unless [``HAdd.hAdd,``HMul.hMul,``HSub.hSub,``HMod.hMod,``HDiv.hDiv,
      ``Nat.add,``Nat.mul,``Nat.sub,``Nat.mod,``Nat.div].contains n &&
      e.getAppNumArgs ≥ 2 && (← inferType e).isConstOf ``Nat do return a
  if a.ordered.contains e then
    return {a with reused := a.reused.push e}
  if a.ordered.size ≥ 128 then return a
  let a ← countUses a e.appFn!.appArg!
  let a ← countUses a e.appArg!
  return {a with ordered := a.ordered.push e}

private partial def bindShared (e : Expr) : List Expr → MetaM Expr
  | [] => pure e
  | v :: vs => withLetDecl `part (mkConst ``Nat) v fun x => do
    let sub := fun (t : Expr) => t.replace fun a => if a == v then some x else none
    mkLetFVars #[x] (← bindShared (sub e) (vs.map sub))

private def share (e : Expr) : MetaM Expr := do
  let a ← countUses {} e
  bindShared e ((a.ordered.filter a.reused.contains).take 32).toList

private def inside (d : DefinitionVal) (body : Expr) : MetaM (Expr × Expr) := do
    let original := body
    let body ← zetaReduce body (zetaDelta := false)
    let found ← IO.mkRef (#[] : Array Expr)
    body.forEach fun e => do
      if isLoop e && !e.hasLooseBVars then found.modify (·.push e)
    let loops := (← found.get).reverse
    if loops.isEmpty then throwError "no visible fold or iteration"
    let ctx ← context
    let mut chosen := none
    for loop in loops.take 12 do
      try
        chosen := some (← compile ctx body loop)
        break
      catch ex =>
        if let .internal .. := ex then throw ex
        trace[Sinter.observation] "{d.name} cannot project {loop} · {ex.toMessageData}"
    -- A consumer can already have its best state representation and
    -- still consume an unnecessarily materialized input stream.
    if chosen.isNone then
      -- Projection above explicitly shares its result. Input transport
      -- constructs no such binding, so preserve the source lets even
      -- across binders. Inlining a shared producer here can turn one
      -- table construction into a construction per element.
      let keep ← ctx.setConfig {ctx.config with zeta := false, zetaDelta := false}
      let (r,stats) ← Meta.simp original keep
      let fired := [``indexed,``List.foldl_map,``List.foldr_map,``List.foldl_filter,
        ``List.foldr_filter,``List.foldl_reverse,``List.foldr_reverse,
        ``List.foldl_add_const,``List.foldr_add_const,``repeatAdd]
      if stats.usedTheorems.toArray.any (fun id => match id with
          | .decl n .. => fired.contains n
          | _ => false) then
        if (r.expr.find? fun e => e.isConstOf ``List.foldr).isSome then
          throwError "input transport would retain a right fold"
        if let some (out,cert) ← ObservationAffine.factorWeighted? r.expr then
          logInfo "compressed weighted sum"
          chosen := some (out,← mkEqTrans (← r.getProof) cert)
        else
          logInfo "fold input transported"
          chosen := some (← share r.expr,← r.getProof)
    let some (value,eq) := chosen | throwError "no closed summary for {loops.size} loop sites"
    return (value,eq)

/-- Retain strict let bindings outside the transformed producer. Enter
    an if arm at its original execution point and lift its certificate
    by congruence. Never require the projected loop on the other arm. -/
private partial def region (d : DefinitionVal) (body : Expr) : MetaM (Expr × Expr) := do
  let body := body.consumeMData
  if let .letE n ty v b nd := body then
    if !containsLoop v then
      return ← withLocalDeclD n ty fun x => do
        let (out,proof) ← region d (b.instantiate1 x)
        return (.letE n ty v (out.abstract #[x]) nd,mkApp (← mkLambdaFVars #[x] proof) v)
  if body.isAppOfArity ``ite 5 then
    let args := body.getAppArgs
    let i := if containsLoop args[3]! then 3 else 4
    let (out,eq) ← region d args[i]!
    let app := fun x => mkAppN body.getAppFn (args.set! i x)
    let fn ← withLocalDeclD `arm args[0]! fun x => mkLambdaFVars #[x] (app x)
    return (app out,← mkCongrArg fn eq)
  inside d body

private def planWith (lookup : Lookup) (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless d.levelParams.isEmpty do throwError "expected a monomorphic definition"
  forallTelescope d.type fun xs _ => do
    let body ← expose lookup (mkAppN d.value xs).headBeta
    let (value,eq) ← region d body
    let mut proof := eq
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs value,proof)

def candidate (env : Environment) := candidateWith (direct env)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  planWith (direct (← getEnv)) d

def strategy : ObservationSynthesis.Strategy := ⟨"_recurrence",candidate,plan⟩

/-- Frozen for this one discovery traversal. Absence in the index
    means the name was already screened and was not a producer. -/
def indexedStrategy (env : Environment) (names : NameSet) : ObservationSynthesis.Strategy := Id.run do
  let mut arities : NameMap Nat := {}
  for n in names do
    if let some k := classify env n then
      arities := arities.insert n k
  let lookup : Lookup := fun n arity => arities.find? n == some arity
  return ⟨"_recurrence",fun _ => candidateWith lookup,planWith lookup⟩

elab "synthesize_recurrence " source:ident " as " target:ident : command =>
  strategy.named source target

end Sinter.Elab.ObservationRecurrence
