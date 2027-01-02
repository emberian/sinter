-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDischarge
import Sinter.Elab.ObservationSynthesis

/-! Find conditional implementations in a caller. Only theorem parameters
are flexible. The program's inputs are rigid. A missing condition may
become a new theorem premise, never a free compiler assumption. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationAbduction
open Lean Meta Elab Command ObservationLibrary

structure Route where
  rule : Name
  site : Expr
  residual : Expr
  conditions : Array Expr
  missing : Array Expr
  used : Array Name
  /-- Abstracted over exactly the missing premises. -/
  proof : Expr
  guards : Array Expr := #[]

structure Search where
  left : Nat
  visited : Nat := 0
  attempts : Nat := 0
  matched : Nat := 0
  refuted : Nat := 0
  best : Option Route := none
  /-- Other checked implications. The shortest missing list at one site
      need not be the one a subsequent caller can prove. -/
  alternatives : Array Route := #[]
  exhausted : Bool := false

def Search.status (s : Search) : String :=
  if s.exhausted then "exhausted" else
  match s.best with
  | none => if s.refuted > 0 && s.refuted == s.matched then "refuted" else "no_match"
  | some r => if r.missing.isEmpty then "solved" else "conditional"

/-- A negative result is about a particular closed premise. Try direct
    decidability and one transparent defining equation, under the scan's
    heartbeat cap. Any missing instance or stuck reduction is inconclusive. -/
private def disproved (p : Expr) : MetaM Bool := withoutModifyingState do
  if p.hasFVar || p.hasMVar || p.hasLooseBVars then return false
  try
    let test (q : Expr) : MetaM Bool := do
      let neg := mkApp (mkConst ``Not) q
      let dec ← mkDecide neg
      unless ← isDefEq dec (mkConst ``Bool.true) do return false
      let pf ← instantiateMVars (← mkDecideProof neg)
      if pf.hasMVar || pf.hasFVar then return false
      check pf
      isDefEq (← inferType pf) (mkApp (mkConst ``Not) p)
    if let some answer ← observing? (test p) then return answer
    let some body ← unfoldDefinition? p | return false
    test body
  catch ex =>
    if ex.isRuntime then throw ex
    if let .internal .. := ex then throw ex
    return false

/-- Keep a nontrivial call argument shared at the original call site.
    Restrict this pass to a bounded strict application tree. Decline to
    move computations across delayed branches, binders or existing lets. -/
private def repeatArg (arg rhs : Expr) : MetaM Bool := do
  let mut todo := [rhs]
  let mut hit := false
  let env ← getEnv
  for _ in [:256] do
    let t::rest := todo | return false
    todo := rest
    if t == arg then
      if hit then return true
      hit := true
      continue
    match t with
    | .app f x =>
      if let some c := t.getAppFn.constName? then
        if [``ite,``dite,``Bool.and,``Bool.or].contains c ||
            (env.find? c).any (· matches .recInfo ..) || (← isMatcher c) then continue
      todo := f :: x :: todo
    | .mdata _ v | .proj _ _ v => todo := v :: todo
    | _ => pure ()
  return false

private def shareArgs (args : List Expr) (rhs : Expr) : MetaM Expr := do
  match args with
  | [] => return rhs
  | arg::rest =>
    if !arg.isApp then return ← shareArgs rest rhs
    if ← repeatArg arg rhs then
      unless (← isType arg) || (← isProof arg) do
        return ← withLetDecl `shared (← inferType arg) arg fun x => do
          let body := rhs.replace (fun t => if t == arg then some x else none)
          mkLetFVars #[x] (← shareArgs rest body)
    shareArgs rest rhs

private def liftSite (body site rhs proof : Expr) : MetaM (Expr × Expr) := do
  if body == site then return (rhs,proof)
  let replace := fun x => body.replace (fun e => if e == site then some x else none)
  let context ← withLocalDeclD `result (← inferType site) fun x => mkLambdaFVars #[x] (replace x)
  return (replace rhs,← mkCongrArg context proof)

/-- A conditional candidate has to replay with its inferred hypotheses.
    This checks that the missing list really suffices, even for an
    intermediate premise pulled through several supply rules. -/
private def certify (st : Search) (body site thm rhs : Expr) (name : Name)
    (args : Array Expr) (holes : Array (Expr × Expr)) (goals missing : Array Expr)
    (used : Array Name) (hs : Array Expr := #[]) : MetaM Search := do
  if h : hs.size < missing.size then
    withLocalDeclD (.str .anonymous s!"need{hs.size}") missing[hs.size] fun x =>
      certify st body site thm rhs name args holes goals missing used (hs.push x)
  else
    let mut left := st.left
    for (arg,premise) in holes do
      let ans ← ObservationDischarge.solve premise left
      left := ans.remaining
      if ans.exhausted then return {st with left,exhausted := true}
      let some pf := ans.proof | return {st with left}
      arg.mvarId!.assign pf
    let pf ← instantiateMVars (mkAppN thm args)
    if pf.hasMVar then return {st with left}
    let rhs ← shareArgs (site.getAppArgs.take 16).toList rhs
    unless ← isDefEq (← inferType pf) (← mkEq site rhs) do return {st with left}
    let (out,eq) ← liftSite body site rhs pf
    let closed ← mkLambdaFVars hs eq
    if out.hasMVar || closed.hasMVar || hs.any (fun x => out.containsFVar x.fvarId!) then
      return {st with left}
    check closed
    let r : Route := ⟨name,site,out,goals,missing,used,closed,#[]⟩
    if missing.isEmpty then return {st with left,best := some r,alternatives := #[]}
    let some prev := st.best | return {st with left,best := some r}
    let (best,other) := if missing.size < prev.missing.size then (r,prev) else (prev,r)
    return {st with left,best := some best,alternatives := st.alternatives.push other}
termination_by missing.size - hs.size

/-- One checked implication, closed over the original arguments followed
    by exactly the premises needed for this implementation. -/
structure LocalLaw where
  law : Expr
  proof : Expr
  deriving Inhabited

/-- The primary route supplies the existing diagnostic. Alternatives are
    independent implications, never additional conjuncts or global rules. -/
structure LocalOffer extends LocalLaw where
  head : Name
  arity : Nat
  missing : Array String
  alternatives : Array LocalLaw := #[]
  deriving Inhabited

private def attempt (extra : Option LocalLaw) (st : Search) (body site : Expr) (name : Name) : MetaM Search := do
  let (thm,ty) ← match extra with
    | none => do
      let thm ← mkConstWithFreshMVarLevels name
      pure (thm,← inferType thm)
    | some o => pure (o.proof,o.law)
  let (args,_,type) ← forallMetaTelescope ty
  let some (_,lhs,rhs) := type.consumeMData.eq? | return st
  unless ← withReducible (isDefEq lhs site) do return st
  let st := {st with matched := st.matched+1}
  let rhs ← instantiateMVars rhs
  if rhs.hasMVar || rhs == site then return st
  let mut left := st.left
  let mut holes := #[]
  let mut goals := #[]
  let mut needed : Array Expr := #[]
  let mut used := #[]
  for arg in args do
    if ← arg.mvarId!.isAssigned then continue
    let premise ← instantiateMVars (← inferType arg)
    if premise.hasMVar || !(← isProp premise) then return {st with left}
    goals := goals.push premise
    let ans ← ObservationDischarge.solve premise left
    left := ans.remaining
    if ans.exhausted then return {st with left,exhausted := true}
    used := used ++ ans.used
    if let some pf := ans.proof then arg.mvarId!.assign pf
    else
      if ans.missing.isEmpty then return {st with left}
      holes := holes.push (arg,premise)
      -- Refuting a supplier's hypothesis cannot refute the goal it
      -- would establish. In that case request the original premise.
      if !premise.hasFVar then
        if left == 0 then return {st with left,exhausted := true}
        left := left-1
        if ← disproved premise then return {st with left,refuted := st.refuted+1}
      let mut leaves := ans.missing
      for e in leaves do
        if e == premise || e.hasFVar then continue
        if left == 0 then return {st with left,exhausted := true}
        left := left-1
        if ← disproved e then
          leaves := #[premise]
          break
      for e in leaves do
        unless needed.contains e do needed := needed.push e
  certify {st with left} body site thm rhs name args holes goals needed used

private def children (e : Expr) (rest : List Expr) :=
  match e with
  | .app f x => f::x::rest
  | .letE _ _ v b _ => v::b::rest
  | .mdata _ a | .proj _ _ a | .lam _ _ a _ => a::rest
  | _ => rest

/-- One budget for syntax visits, indexed alternatives, proof search
    and conditional replay. Never store a unification assignment in
    the library. Rewriting does not evaluate a branch or unfold a call. -/
private def scan (extra : Option LocalOffer) (body : Expr) (budget : Nat) : MetaM Search := do
  let mut todo := [body]
  let mut seen : ExprSet := {}
  let mut st : Search := {left := budget}
  let env ← getEnv
  while !todo.isEmpty do
    let e::rest := todo | break
    todo := rest
    if seen.contains e then continue
    if st.left == 0 then return {st with exhausted := true}
    seen := seen.insert e
    st := {st with left := st.left-1, visited := st.visited+1}
    todo := children e todo
    if e.hasLooseBVars || e.isMData then continue
    let some head := head? e | continue
    -- Index either source lazily. A short budget must not copy a whole
    -- registry bucket or instantiate every possible local theorem.
    let rules := if extra.isNone then offersAt env head e.getAppNumArgs else #[]
    let count := match extra with
      | none => rules.size
      | some o => if o.head == head && o.arity == e.getAppNumArgs then 1 + o.alternatives.size else 0
    for i in [:count] do
      if st.left == 0 then return {st with exhausted := true}
      st := {st with left := st.left-1,attempts := st.attempts+1}
      let current := st
      let (name,law) := match extra with
        | none => (rules[i]!,none)
        | some o => (head,some (if i == 0 then o.toLocalLaw else o.alternatives[i-1]!))
      -- Each retry instantiates its own theorem in the actual calling
      -- context. A refuted or stuck route cannot poison the next one.
      st ← withoutModifyingState <| withNewMCtxDepth <| attempt law current body e name
      if st.exhausted || st.best.any (·.missing.isEmpty) then return st
  return st

/-- A hypothesis from one arm is available only in that arm. Rebuild
    the original guard with ite_congr, preserving its Decidable instance.
    Local facts never enter the environment or escape into code. If no
    arm solves, try ordinary unconditional search with the remaining budget. -/
private def scopedScan (extra : Option LocalOffer) (body : Expr) (budget : Nat) : MetaM Search := do
  if !body.isAppOfArity ``ite 5 then return ← scan extra body budget
  let a := body.getAppArgs
  let yes := a[1]!
  let no := mkApp (mkConst ``Not) yes
  let mut st : Search := {left := budget}
  for i in [3,4] do
    if st.left == 0 then return {st with exhausted := true}
    let fact := if i == 3 then yes else no
    let remaining := st.left-1
    let arm ← withLocalDeclD `guard fact fun h => do
      let trial ← scan extra a[i]! remaining
      let skip := {trial with best := none,alternatives := #[]}
      let some r := trial.best | return skip
      unless !trial.exhausted && r.missing.isEmpty &&
        !r.residual.containsFVar h.fvarId! do return skip
      let changed ← mkLambdaFVars #[h] r.proof
      let same ← withLocalDeclD `other (if i == 3 then no else yes) fun g => do
        mkLambdaFVars #[g] (← mkEqRefl a[7-i]!)
      let (l,u) := if i == 3 then (changed,same) else (same,changed)
      let out := a.set! i r.residual
      let law ← mkConstWithFreshMVarLevels ``ite_congr
      let pf := mkAppN law #[a[0]!,yes,yes,a[3]!,a[4]!,out[3]!,out[4]!,
        a[2]!,a[2]!,← mkEqRefl yes,l,u]
      let rhs := mkAppN body.getAppFn out
      unless ← isDefEq (← inferType pf) (← mkEq body rhs) do return skip
      let pf ← instantiateMVars pf
      if pf.hasMVar || pf.containsFVar h.fvarId! then return skip
      check pf
      return {trial with best := some {r with residual := rhs, proof := pf, guards := #[fact]}}
    st := {arm with
      visited := st.visited + arm.visited + 1,
      attempts := st.attempts + arm.attempts, matched := st.matched + arm.matched,
      refuted := st.refuted + arm.refuted}
    if st.exhausted || st.best.isSome then return st
  let rest ← scan extra body st.left
  return {rest with
    visited := rest.visited + st.visited, attempts := rest.attempts + st.attempts,
    matched := rest.matched + st.matched, refuted := rest.refuted + st.refuted}

private def limited (extra : Option LocalOffer) (body : Expr) (budget : Nat) : MetaM Search := do
  let used := (← IO.getNumHeartbeats) - (← getInitHeartbeats)
  let limit ← getMaxHeartbeats
  let localLimit := used + 5000000
  let cap := if limit == 0 then localLimit else min limit localLimit
  tryCatchRuntimeEx (controlAt CoreM fun run =>
    withReader (fun (ctx : Core.Context) => {ctx with maxHeartbeats := cap}) (run (scopedScan extra body budget)))
    fun ex => do
      if ex.isMaxHeartbeat || ex.isMaxRecDepth then return {left := 0, exhausted := true}
      throw ex

private def run {α : Type} (d : DefinitionVal) (budget : Nat)
    (k : Array Expr → Search → MetaM α) (extra : Option LocalOffer := none) : MetaM α := do
  unless d.safety == .safe && d.levelParams.isEmpty do
    throwError "expected a safe monomorphic definition"
  if budget > 4096 then throwError "budget exceeds 4096"
  forallTelescope d.type fun xs _ => do
    let body := (mkAppN d.value xs).headBeta
    let s ← limited extra body budget
    k xs s

private def display (e : Expr) : MetaM String := do
  return (← ppExpr e).pretty

/-- A read-only query. The strings are for display. Replay uses the
    actual declarations and never parses the reported goal as a proof. -/
def inspect (name : Name) (budget : Nat := 128) : MetaM Json := do
  let .defnInfo d ← getConstInfo name | throwError "expected a definition"
  run d budget fun _ st => do
    let mut fields := [("source",toJson name.toString),("status",toJson st.status),
      ("budget",toJson budget),("spent",toJson (budget-st.left)),
      ("matched",toJson st.matched),("refuted",toJson st.refuted),
      ("visited",toJson st.visited),("attempts",toJson st.attempts)]
    if let some r := st.best then
      fields := fields ++ [("offer",toJson r.rule.toString),("site",toJson (← display r.site)),
        ("residual",toJson (← display r.residual)),("premises",toJson (← r.conditions.mapM display)),
        ("guards",toJson (← r.guards.mapM display)),("missing",toJson (← r.missing.mapM display)),("supplies",toJson (r.used.map Name.toString))]
    unless st.alternatives.isEmpty do
      let rows ← (st.alternatives.take 4).mapM fun r => do
        return Json.mkObj [("offer",toJson r.rule),("missing",toJson (← r.missing.mapM display))]
      fields := fields ++ [("alternatives",.arr rows),("alternativeCount",toJson st.alternatives.size)]
    return Json.mkObj fields

private def closeLaw (d : DefinitionVal) (xs : Array Expr) (r : Route) : MetaM LocalLaw := do
  let eq ← mkEq (mkAppN (mkConst d.name) xs) r.residual
  let ty ← mkForallFVars xs (r.missing.foldr (fun c b => .forallE `need c b .default) eq)
  let pf ← mkLambdaFVars xs r.proof
  unless !ty.hasFVar && !pf.hasFVar && !ty.hasMVar && !pf.hasMVar &&
      !ty.hasLooseBVars && !pf.hasLooseBVars do throwError "unscoped local offer"
  check pf
  unless ← isDefEq (← inferType pf) ty do throwError "unexpected local offer type"
  return ⟨ty,pf⟩

/-- Construct either a closed implementation or a checked implication on the
    caller's original argument telescope. No helper declaration is minted.
    Output terms mentioning locals or holes are ineligible for another site. -/
def project (d : DefinitionVal) (extra : Option LocalOffer := none) (budget : Nat := 128) :
    MetaM (LocalOffer ⊕ (Expr × Expr)) :=
  run d budget (fun xs st => do
    if st.exhausted then throwError "search budget exhausted"
    let some r := st.best | throwError "no applicable offer ({st.refuted} refuted)"
    if r.missing.isEmpty then
      let mut eq := r.proof
      for x in xs.reverse do eq ← mkFunExt (← mkLambdaFVars #[x] eq)
      return .inr (← mkLambdaFVars xs r.residual,eq)
    let primary ← closeLaw d xs r
    let alternatives ← st.alternatives.mapM (closeLaw d xs)
    return .inl {
      toLocalLaw := primary, head := d.name, arity := xs.size
      missing := ← r.missing.mapM display, alternatives }) extra

def plan (d : DefinitionVal) (budget : Nat := 128) : MetaM (Expr × Expr) := do
  match ← project d none budget with
  | .inl o => throwError "missing premises {o.missing.toList}"
  | .inr p => return p

def strategy : ObservationSynthesis.Strategy :=
  ⟨"_abduced", fun env d => count env .offer > 0 &&
    d.value.getUsedConstants.any (fun n => !(offers env n).isEmpty), fun d => plan d⟩

private def query (source : Ident) (b : Nat) : CommandElabM Unit := do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let answer ← liftTermElabM <| inspect src b
  logInfo answer.compress

elab "#sinter_search " source:ident : command => query source 128
elab "#sinter_search " source:ident " with_budget " units:num : command => query source units.getNat

elab "synthesize_abductively " source:ident " as " target:ident : command =>
  strategy.named source target

/-- Export a conditional equality for other callers. Nothing registers as
    a global csimp replacement for the original, unconstrained source. -/
elab "abduce_observation " source:ident " as " target:ident : command => do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let dst := (← getCurrNamespace) ++ target.getId
  let witness := dst.appendAfter "_sufficient"
  liftTermElabM do
    let .defnInfo d ← getConstInfo src | throwError "expected a definition"
    run d 128 fun xs st => do
      if st.exhausted then throwError "search budget exhausted"
      let some r := st.best | throwError "no applicable offer ({st.refuted} refuted)"
      if r.missing.isEmpty then throwError "already solved, use synthesize_abductively"
      let value ← mkLambdaFVars xs r.residual
      let proof ← mkLambdaFVars xs r.proof
      addAndCompile (.defnDecl {name := dst,levelParams := [],type := d.type,value,hints := .abbrev, safety := .safe})
      let eq ← mkEq (mkAppN (mkConst src) xs) (mkAppN (mkConst dst) xs)
      let type ← mkForallFVars xs (r.missing.foldr (fun p b => .forallE `need p b .default) eq)
      addDecl (.thmDecl {name := witness,levelParams := [],type,value := proof})
      registerOffer witness
      logInfo m!"{witness} requires {r.missing.toList}"

end Sinter.Elab.ObservationAbduction
