-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Elab.BuiltinEvalCommand
import Lean.Elab.Deriving
import Lean.Meta.Tactic.Simp
import Lean.Meta.Tactic.Simp.BuiltinSimprocs
import Lean.Util.CollectAxioms
import Lean.Util.Heartbeats

/-! Shared source discovery and certification for observation strategies.
A strategy proposes a typed replacement and equality proof. Rejection in
the proposal phase may fall through to another strategy. Kernel checking
and publication errors always propagate. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSynthesis
open Lean Meta Elab Command

initialize registerTraceClass `Sinter.observation

/-- A source equation alone cannot justify bypassing an operational
    replacement. Strategies that unfold an application check this first. -/
def ordinary (env : Environment) (n : Name) : Bool :=
  !isExtern env n && (Compiler.getImplementedBy? env n).isNone &&
    ((Compiler.CSimp.ext.getState env).map.find? n).isNone

/-- Explain one dependency of a rejected source. Follow only declarations
    which Lean reports as depending on the requested axiom. Imported
    summaries may expose more than the available bodies, so no visible
    path is inconclusive. This diagnostic never authorizes a rewrite. -/
def axiomPath? (root ax : Name) (limit : Nat := 65536) : MetaM (Option (List Name)) := do
  let env ← getEnv
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut todo := #[[root]]
  let mut cursor := 0
  let mut remaining := limit
  while cursor < todo.size do
    let path := todo[cursor]!
    cursor := cursor + 1
    let n := path.head!
    if n == ax then return some path.reverse
    let some info := env.find? n | continue
    for child in info.getUsedConstantsAsSet do
      if remaining == 0 then break
      remaining := remaining - 1
      if seen.contains child then continue
      seen := seen.insert child
      if (← collectAxioms child).contains ax then
        todo := todo.push (child :: path)
  return none

elab "#sinter_axiom_path " source:ident " to " target:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let ax ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  liftTermElabM do
    unless (← getConstInfo ax).isAxiom do throwError "expected an axiom"
    unless (← collectAxioms root).contains ax do
      logInfo m!"{root} does not depend on {ax}"
      return
    match ← axiomPath? root ax with
    | some path => logInfo m!"{String.intercalate " → " (path.map toString)}"
    | none => logInfo m!"{root} depends on {ax}, path unavailable or search budget exhausted"

structure Strategy where
  suffix : String
  candidate : Environment → DefinitionVal → Bool
  plan : DefinitionVal → MetaM (Expr × Expr)

private def publish (d : DefinitionVal) (dst witness : Name) (value proof : Expr)
    (install : Bool := true) : MetaM Unit := do
  addAndCompile (.defnDecl {name := dst, levelParams := [], type := d.type, value, hints := .abbrev, safety := .safe})
  let type ← mkEq (mkConst d.name) (mkConst dst)
  addDecl (.thmDecl {name := witness, levelParams := [], type, value := proof})
  for ax in ← collectAxioms witness do
    unless ax == ``propext || ax == ``Quot.sound do
      throwError "observation depends on {ax}"
  if install then Lean.Compiler.CSimp.add witness .global
  logInfo m!"{d.name} → {dst} via {witness}"

private def attempt (t : Strategy) (d : DefinitionVal) : MetaM (Option (Expr × Expr)) := do
  try
    return some (← t.plan d)
  catch ex =>
    if let .internal .. := ex then throw ex
    trace[Sinter.observation] "{d.name} {t.suffix} declined · {ex.toMessageData}"
    return none

/-- Show distinct implementations of one source contract. Each strategy
    proposes at most one body. The trials expose named, independently
    checked definitions, with no change to the default implementation.
    A caller can use an individual implementation, or explicitly select a
    theorem with the ordinary csimp attribute after inspecting the result. -/
def trials (prepare : Environment → NameSet → List Strategy)
    (source target : Ident) : CommandElabM Unit := do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let base := (← getCurrNamespace) ++ target.getId
  liftTermElabM do
    let env ← getEnv
    let .defnInfo d ← getConstInfo src | throwError "expected a definition"
    unless d.safety == .safe && d.levelParams.isEmpty do
      throwError "expected a safe monomorphic definition"
    let names := d.value.getUsedConstants.foldl (fun (s : NameSet) n => s.insert n) {}
    let mut results := #[]
    for t in prepare env names do
      unless t.candidate env d do continue
      if let some p ← attempt t d then results := results.push (base.appendAfter t.suffix,p)
    -- No earlier candidate's generated declarations are visible during search.
    for (dst,value,proof) in results do
      publish d dst (dst.appendAfter "_correct") value proof false
    logInfo m!"{src} · {results.size} checked alternatives, original selection unchanged"

def Strategy.named (strategy : Strategy) (source target : Ident) : CommandElabM Unit := do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let dst := (← getCurrNamespace) ++ target.getId
  liftTermElabM do
    let .defnInfo d ← getConstInfo src | throwError "expected a definition"
    unless d.safety == .safe do throwError "expected a safe definition"
    let (value,proof) ← strategy.plan d
    publish d dst (dst.appendAfter "_correct") value proof

/-- Walk the entry's definitions before erasure. Restrict discovery to
    project code, leave existing csimp choices alone, and do not enter
    freshly emitted implementations. The bound is on distinct declarations.
    An unsupported shape is a miss. A certificate failure is an error. -/
def discoverWith (prepare : Environment → NameSet → List Strategy) (entry : Ident) : CommandElabM Unit := do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo entry
  let ns ← getCurrNamespace
  liftTermElabM do
    let env ← getEnv
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut cursor : Nat := 0
    let mut tried : Nat := 0
    let mut accepted : Nat := 0
    let mut blocked : Nat := 0
    let mut defs := #[]
    while cursor < todo.size && defs.size < 512 do
      let n := todo[cursor]!
      cursor := cursor + 1
      if seen.contains n then continue
      seen := seen.insert n
      if let some i := env.getModuleIdxFor? n then
        let base := env.header.moduleNames[i.toNat]!.getRoot
        if [`Init,`Std,`Lean].contains base then continue
      let some (.defnInfo d) := env.find? n | continue
      defs := defs.push d
      if ((Lean.Compiler.CSimp.ext.getState env).map.find? n).isSome then continue
      todo := todo ++ d.value.getUsedConstants
    let strategies := prepare env (todo.foldl (fun acc n => acc.insert n) seen)
    for d in defs do
      let n := d.name
      if ((Lean.Compiler.CSimp.ext.getState env).map.find? n).isSome then continue
      unless d.safety == .safe do continue
      let matchesHere := strategies.filter (fun t => t.candidate env d)
      if matchesHere.isEmpty then continue
      tried := tried + 1
      for t in matchesHere do
        let some (value,proof) ← attempt t d | continue
        if let some ax := (← collectAxioms n).find? (fun ax => ax != ``propext && ax != ``Quot.sound) then
          blocked := blocked + 1
          logInfo m!"{n} declined by the source proof policy · {t.suffix} on source using {ax}"
          break
        let dst := (if ns.isPrefixOf n then n else ns ++ n).appendAfter t.suffix
        publish d dst (dst.appendAfter "_correct") value proof
        accepted := accepted + 1
        break
    logInfo m!"{root} · {defs.size} definitions, {tried} definitions tried, {accepted} installed, truncated={decide (cursor < todo.size)}, {blocked} blocked by source policy, {tried-accepted-blocked} without a proposal"

def discover (strategies : List Strategy) := discoverWith fun _ _ => strategies

end Sinter.Elab.ObservationSynthesis
