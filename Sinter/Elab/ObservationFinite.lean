-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationFinite
import Sinter.Elab.ObservationAbduction
import Sinter.Elab.ObservationSelector
import Sinter.Elab.ObservationRecurrence

/-! Synthesize a pure source observation from the behavior of its entire
Boolean continuation. The layout generator can change freely. The kernel
checks the emitted expression against the original function before csimp
registration. No use of native_decide or unchecked reflection. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationFinite
open Lean Meta Elab Command Sinter.Core.Observation.Finite

deriving instance Lean.ToExpr for Question
deriving instance Lean.ToExpr for Layout

structure Choice where
  layout : Layout := .done
  cost : Nat := 0
  points : Nat := 0
  words : Nat := 0
  deriving Inhabited, Repr

/-- Price a comparison at one and a guarded mask at four. For each
    suffix, try peeling a point or consuming a 64-wide window. The
    search never scans the distance between sparse exceptions. -/
def synthesize (q : Question) : Choice := Id.run do
  let xs := (q.keys.eraseDups.filter (fun n => q.ask n != q.outside)).mergeSort
  let mut rest := []
  let mut best := #[({} : Choice)]
  for n in xs.reverse do
    let next := best.back!
    let near := rest.takeWhile (· < n+64)
    let suffix := best[rest.length - near.length]!
    let point : Choice := ⟨.point n next.layout,next.cost+1,next.points+1,next.words⟩
    let bits := near.foldl (fun b i => b + 2^(i-n)) 1
    let word : Choice := ⟨.word n bits.toUInt64 suffix.layout,suffix.cost+4,suffix.points,suffix.words+1⟩
    best := best.push (if word.cost < point.cost then word else point)
    rest := n :: rest
  return best.back!

private def values (xs : Expr) : MetaM (List Nat) := do
  let mut tail := xs
  let mut ns := #[]
  for _ in [:257] do
    let e ← whnf tail
    if e.isAppOf ``List.nil then return ns.toList
    unless e.isAppOfArity ``List.cons 3 do throwError "expected a closed list of naturals"
    let some n ← getNatValue? e.getAppArgs[1]! | throwError "expected a natural literal"
    ns := ns.push n
    tail := e.appArg!
  throwError "observation exceeds 256 list entries"

private def reflect (x : Expr) : Nat → Expr → MetaM Question
  | 0, _ => throwError "observation expansion limit exceeded"
  | k+1, e => do
    let e := e.headBeta.consumeMData
    let go := reflect x k
    if e.isConstOf ``Bool.true then return .const true
    if e.isConstOf ``Bool.false then return .const false
    if e.isAppOfArity ``Bool.not 1 then return .neg (← go e.appArg!)
    if e.isAppOfArity ``Bool.and 2 then return .conj (← go e.appFn!.appArg!) (← go e.appArg!)
    if e.isAppOfArity ``Bool.or 2 then return .disj (← go e.appFn!.appArg!) (← go e.appArg!)
    if e.isAppOfArity ``List.contains 4 && e.appArg! == x then
      return .member (← values e.appFn!.appArg!)
    if e.isLet then return ← go (e.letBody!.instantiate1 e.letValue!)
    if let some v ← unfoldDefinition? e then return ← go v
    throwError "unsupported observation {e}"

private def emit (x : Expr) : Layout → Expr
  | .done => toExpr false
  | .point n r => mkApp2 (mkConst ``Bool.or) (mkApp2 (mkConst ``equal) x (toExpr n)) (emit x r)
  | .word lo bits r => mkApp2 (mkConst ``Bool.or)
      (mkApp3 (mkConst ``bit) (toExpr lo) (toExpr bits) x) (emit x r)

private def derive (source x : Expr) : MetaM (Expr × Expr) := do
  let q ← reflect x 32 (mkApp source x)
  -- Check reflection against the actual source before attempting search.
  -- A custom equality instance can make a syntactic membership test
  -- behave differently from membership in the standard Nat instance.
  unless ← isDefEq source (mkApp (mkConst ``Question.ask) (toExpr q)) do
    throwError "the source has nonstandard membership semantics"
  if q.keys.isEmpty then throwError "no static membership observations"
  if q.keys.length > 256 then throwError "observation exceeds 256 source entries"
  let t := synthesize q
  if t.points + t.words > 16 then
    throwError "observation exceeds the synthesis budget"
  let code := emit x t.layout
  let out := if q.outside then mkApp (mkConst ``Bool.not) code else code
  let cert := mkApp3 (mkConst ``sound) (toExpr q) (toExpr t.layout) (← mkEqRefl (toExpr true))
  logInfo m!"{q.keys.length} source entries → {t.points} points, {t.words} words, default {q.outside}"
  return (out,cert)

private def plan (d : DefinitionVal) : MetaM (Expr × Expr) :=
  forallTelescope d.type fun args result => do
    unless d.levelParams.isEmpty do throwError "expected a monomorphic definition"
    let f := mkConst d.name
    unless result.isConstOf ``Bool &&
        (args.size == 1 || args.size == 2) && (← inferType args.back!).isConstOf ``Nat do
      throwError "expected Nat → Bool, optionally preceded by a nullary enumeration"
    if args.size == 1 then
      let (out,cert) ← derive f args[0]!
      return (← mkLambdaFVars args out,cert)
    let p := args[0]!
    let ty ← inferType p
    let some name := ty.constName? | throwError "expected an enumeration"
    let .inductInfo info ← getConstInfo name | throwError "expected an enumeration"
    unless !info.ctors.isEmpty && info.ctors.length ≤ 16 && info.levelParams.isEmpty do
      throwError "expected one to sixteen nullary constructors"
    let mut branches := #[]
    let mut certs := #[]
    for c in info.ctors do
      unless (← inferType (mkConst c)) == ty do throwError "expected a nullary constructor"
      let (out,cert) ← derive (mkApp f (mkConst c)) args[1]!
      branches := branches.push out
      certs := certs.push cert
    let cases := mkCasesOnName name
    let body := mkAppN (mkApp2 (mkConst cases [1]) (← mkLambdaFVars #[p] result) p) branches
    let value ← mkLambdaFVars args body
    let motive ← mkLambdaFVars #[p] (← mkEq (mkApp f p) (mkApp value p))
    let proof := mkAppN (mkApp2 (mkConst cases [0]) motive p) certs
    return (value,← mkAppM ``funext #[← mkLambdaFVars #[p] proof])

def strategy : ObservationSynthesis.Strategy :=
  ⟨"_finite",fun _ d => d.type.getForallBody.isConstOf ``Bool,plan⟩

elab "synthesize_observation " source:ident " as " target:ident : command =>
  strategy.named source target

private def portfolio (env : Environment) (names : NameSet) : List ObservationSynthesis.Strategy :=
  [ObservationAbduction.strategy, ObservationRecurrence.indexedStrategy env names,
    strategy, ObservationSelector.strategy]

elab "synthesize_observations_for " entry:ident : command =>
  ObservationSynthesis.discoverWith portfolio entry

elab "trial_observations " source:ident " as " target:ident : command =>
  ObservationSynthesis.trials portfolio source target

end Sinter.Elab.ObservationFinite
