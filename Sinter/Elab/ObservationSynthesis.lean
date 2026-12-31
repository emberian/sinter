-- SPDX-License-Identifier: AGPL-3.0-only
import Lean

/-! Shared source discovery and certification for observation strategies.
A strategy proposes a typed replacement and equality proof. Rejection in
the proposal phase may fall through to another strategy. Kernel checking
and publication errors always propagate. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSynthesis
open Lean Meta Elab Command

initialize registerTraceClass `Sinter.observation

structure Strategy where
  suffix : String
  candidate : Environment → DefinitionVal → Bool
  plan : DefinitionVal → MetaM (Expr × Expr)

private def publish (d : DefinitionVal) (dst witness : Name) (value proof : Expr) : MetaM Unit := do
  addAndCompile (.defnDecl {name := dst, levelParams := [], type := d.type, value, hints := .abbrev, safety := .safe})
  let type ← mkEq (mkConst d.name) (mkConst dst)
  addDecl (.thmDecl {name := witness, levelParams := [], type, value := proof})
  for ax in ← collectAxioms witness do
    unless ax == ``propext || ax == ``Quot.sound do
      throwError "observation depends on {ax}"
  Lean.Compiler.CSimp.add witness .global
  logInfo m!"{d.name} → {dst} via {witness}"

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
        let proposed ← try
            some <$> t.plan d
          catch ex =>
            if let .internal .. := ex then throw ex
            trace[Sinter.observation] "{n} {t.suffix} declined · {ex.toMessageData}"
            pure none
        let some (value,proof) := proposed | continue
        if (← collectAxioms n).any (fun ax => ax != ``propext && ax != ``Quot.sound) then
          logInfo m!"{n} declined by the source proof policy"
          break
        let dst := (if ns.isPrefixOf n then n else ns ++ n).appendAfter t.suffix
        publish d dst (dst.appendAfter "_correct") value proof
        accepted := accepted + 1
        break
    logInfo m!"{root} · {defs.size} definitions, {tried} definitions tried, {accepted} installed, truncated={decide (cursor < todo.size)}"

def discover (strategies : List Strategy) := discoverWith fun _ _ => strategies

end Sinter.Elab.ObservationSynthesis
