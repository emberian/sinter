-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
namespace Sinter.Elab.ObservationBuild
open Lean

-- Lean initializers can retain objects in the mapped module regions.
-- Share the planner's immutable imports across calls, never a finalized
-- environment carrying the application, its law tables or generated code.
private initialize sharedImports : IO.Ref (Option ImportState) ← IO.mkRef none

private def load (app : Name) (laws : Array Name) (opts : Options) : IO Environment := do
  if (← searchPathRef.get).isEmpty then initSearchPath (← findSysroot)
  -- Share the registration machinery only. Loading the entire optimizer
  -- here would put its runtime helpers ahead of the app in native inputs.
  let core : Array Import := #[{module := `Init}, {module := `Sinter.Elab.ObservationLibrary}]
  let extra := ((#[app] ++ laws).push `Sinter.Elab.ObservationAuto).map fun n => {module := n : Import}
  if extra.any (·.module.isAnonymous) then throw <| IO.userError "expected a named module"
  withImporting do
    let base ← match ← sharedImports.get with
      | some base => pure base
      | none => do
        let (_,base) ← (importModulesCore core).run
        sharedImports.set (some base)
        pure base
    let (_,state) ← (importModulesCore extra).run base
    finalizeImport state (core ++ extra) opts (leakEnv := false) (loadExts := true)

structure Prepared where
  manifest : ObservationAuto.Manifest
  dispatch : Name → Name → Nat → IO (Name × Array String)

/-- Use a finalized import snapshot. It must describe the exact application
    and requested law set, with no local declarations. -/
def prepareIn (env : Environment) (app root : Name)
    (olean : Option System.FilePath) (limit : ObservationAuto.Limits)
    (alternatives : Nat) (writeOnMiss := true) : IO Prepared := do
  let ctx : Core.Context := {
    fileName := "<SinterPlan>", fileMap := default, options := ObservationDriver.options,
    maxRecDepth := 8192}
  let run := ObservationAuto.manifest app root `sinterOptimized limit alternatives
  let (result, state, _) ← run.toIO ctx {env := env.setMainModule `SinterPlan}
  for msg in state.messages.toList do
    if msg.severity == .error then throw <| IO.userError (← msg.toString)
  -- Native fallback reads the original inputs directly. A caller that
  -- requested an explicit module still receives one even on a miss.
  if let some path := olean then
    if writeOnMiss || result.plan.selected != root then writeModule state.env path
  return ⟨result,fun left right threshold => do
    let some path := olean | throw (IO.userError "dispatch requires a compiled module")
    let switch := result.switch app left right threshold
    let (variant, next, _) ← switch.toIO ctx {env := state.env}
    for msg in next.messages.toList do
      if msg.severity == .error then throw (IO.userError (← msg.toString))
    writeModule next.env path
    return variant⟩

/-- The repeated-call API needs a fresh environment per law set. The
    trusted host calls `Lean.enableInitializersExecution` before each
    invocation. Load serially from a single build. -/
def prepare (app root : Name) (laws : Array Name)
    (olean : Option System.FilePath) (limit : ObservationAuto.Limits)
    (alternatives : Nat) (writeOnMiss := true) : IO Prepared := do
  let env ← IO.withStdout (← IO.getStderr) (load app laws ObservationDriver.options)
  prepareIn env app root olean limit alternatives writeOnMiss

def plan (app root : Name) (laws : Array Name)
    (olean : Option System.FilePath) (limit : ObservationAuto.Limits)
    (alternatives : Nat) : IO ObservationAuto.Manifest :=
  return (← prepare app root laws olean limit alternatives).manifest

end Sinter.Elab.ObservationBuild
