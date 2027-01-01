-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Elab.Frontend
import tools.SinterTerminal

/-! Run with lean --run after building tools.SinterTerminal. The test
    application has no Lean metaprogram imports, so its ordinary runtime
    groups really take the deferred path. -/
set_option autoImplicit false
open Lean Compiler LCNF

private def application := r#"
structure Cell where
  value : Nat
def twice (n : Nat) : Cell := ⟨2*n⟩
def project (n : Nat) := (twice n).value + 1
#guard project 4 == 9
example : project 9 = 19 := by native_decide
def seed (n : Nat) := n + 1
initialize recorded : IO.Ref Nat ← IO.mkRef (seed 9)
def runtimeOnly (n : Nat) := (List.range n).foldl Nat.add 0
"#

def main : IO Unit := do
  initSearchPath (← findSysroot)
  IO.FS.withTempDir fun dir => do
    let path := dir / "Example.olean"
    let some env ← Sinter.Terminal.withDeferred `Example {} fun opts => do
      unsafe enableInitializersExecution
      Elab.runFrontend application opts "Example.lean" `Example 0 (some path)
      | throw <| IO.userError "failed to elaborate terminal application"
    unless (postponedCompileDeclsExt.getState env).contains `runtimeOnly &&
        (IR.findEnvDecl env `runtimeOnly).isNone do
      throw <| IO.userError "runtime-only declaration was compiled"
    let some action := getInitFnNameFor? env `recorded
      | throw <| IO.userError "missing initializer"
    unless (IR.findEnvDecl env action).isSome && (IR.findEnvDecl env `seed).isSome do
      throw <| IO.userError "initializer or a dependency lacks code"
    let (image,_) ← readModuleData path
    unless image.constNames.contains `runtimeOnly do
      throw <| IO.userError "missing kernel declaration in serialized module"
    -- A failed build must not leave the hook installed. The stock option
    -- alone never postpones a legacy declaration.
    let failed ← try
      Sinter.Terminal.withDeferred `Example {} fun _ =>
        throw (IO.userError "intentional stop")
      pure false
    catch _ => pure true
    unless failed do throw <| IO.userError "unexpected success"
    unsafe enableInitializersExecution
    let some next ← Elab.runFrontend "def ordinary (x : Nat) := x + 1"
        (compiler.postponeCompile.set {} true) "Example.lean" `Example
      | throw <| IO.userError "failed to elaborate control"
    unless (IR.findEnvDecl next `ordinary).isSome do
      throw <| IO.userError "deferred compilation leaked to a later build"
    IO.println "PASS terminal declarations, compile-time evaluation and initializer dependencies"
