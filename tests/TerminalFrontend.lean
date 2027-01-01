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

private def eligibility (dir : System.FilePath) : IO Unit := do
  let root := dir / "Work.lean"
  let dep := dir / "Library.lean"
  let check := fun (expected : Bool) (reason : String) => do
    unless (← Sinter.Terminal.canDeferImports dir `Work) == expected do
      throw (IO.userError s!"wrong import policy for {reason}")
  let basic := "module\npublic def twice (n : Nat) := n*2\n"
  let top := "import Library\ndef consume (n : Nat) := twice n + 1\n"
  IO.FS.writeFile root top
  IO.FS.writeFile dep basic
  check true "ordinary consumer"
  IO.FS.writeFile dep "def twice (n : Nat) := n*2\n"
  check false "legacy dependency"
  IO.FS.writeFile dep (basic ++ "initialize ready : IO.Ref Nat ← IO.mkRef 3\n")
  check false "unobserved initializer"
  IO.FS.writeFile (dir / "Other.lean") "module\npublic def value := 1\n"
  IO.FS.writeFile dep "module\npublic import Other\n"
  check true "ordinary transitive dependency"
  IO.FS.writeFile dep "module\nmeta import Other\n"
  check false "meta import"
  IO.FS.writeFile dep "module\nimport all Other\n"
  check false "private implementation access"
  IO.FS.writeFile dep "module\npublic import Other\n"
  IO.FS.writeFile (dir / "Other.lean") "module\ninitialize x : IO.Ref Nat ← IO.mkRef 0\n"
  check false "initializer in a transitive dependency"
  IO.FS.writeFile dep basic
  for extra in ["#eval twice 5", "example : twice 0 = 0 := by native_decide",
      "run_cmd pure ()", "#guard twice 4 == 8"] do
    IO.FS.writeFile root (top ++ extra ++ "\n")
    check false extra
  IO.FS.writeFile root "import Library\nimport Lean\n"
  check false "opaque external extension"
  let rejected ← try
    discard <| Sinter.Terminal.localPath dir (Name.mkSimple "..") "lean"
    pure false
  catch _ => pure true
  unless rejected do throw (IO.userError "accepted a parent path")

private def modern (dir : System.FilePath) : IO Unit := do
  let source := "module\npublic def pending (n : Nat) := n + 1\npublic meta def helper (n : Nat) := n + 2\n"
  let path := dir / "Group.olean"
  unsafe enableInitializersExecution
  let some env ← Elab.runFrontend source (compiler.postponeCompile.set {} true)
      "Group.lean" `Group 0 (some path)
    | throw (IO.userError "modern group did not elaborate")
  unless Sinter.Terminal.deferredCount env == 1 &&
      (IR.findEnvDecl env `pending).isNone && (IR.findEnvDecl env `helper).isSome do
    throw (IO.userError "module deferral failed to preserve compile-time code")
  if ← (path.withExtension "ir").pathExists then throw (IO.userError "unexpected runtime IR")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  IO.FS.withTempDir fun dir => do
    eligibility dir
    modern dir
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
