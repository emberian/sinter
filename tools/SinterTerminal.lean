-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.ToDecl
import Lean.Compiler.LCNF.Visibility
import Lean.Compiler.InitAttr
import Lean.Compiler.Options

/-!
A private application image for Sinter. The kernel and the Lean frontend
still run on every declaration. Only the terminal module can dispense
with interpreter code for ordinary runtime declarations. Lean does not
resume postponed declarations across imports of legacy modules.
-/
set_option autoImplicit false
namespace Sinter.Terminal
open Lean Compiler LCNF

private abbrev Backend := Array Name → Options → CoreM Unit

private def eager (env : Environment) (n : Name) : Bool :=
  isMarkedMeta env n || hasInitAttr env n || isIOUnitInitFn env n ||
  (Compiler.getImplementedBy? env n).isSome || (env.find? n).any fun ci =>
    -- The initialization attribute can be attached after compilation.
    -- Its auxiliary action and its transitive dependencies need IR.
    let result := ci.type.getForallBody.getAppFn
    (ci matches .inductInfo ..) || (n != `main &&
      (result.isConstOf ``IO || result.isConstOf ``BaseIO || result.isConstOf ``EIO))

private def defer (backend : Backend) (terminal : Name) (names : Array Name) (base : Options) :
    CoreM Unit := do
  let env ← getEnv
  -- #eval, native_decide and resumeCompilation all unset this option.
  -- Keep full compilation for modules with elaborator extensions that
  -- can request interpreter code directly by name.
  if env.mainModule != terminal || env.header.isModule ||
      !(← compiler.postponeCompile.getM) || (env.getModuleIdx? `Lean.Elab.Command).isSome ||
      names.any (eager env) then
    return ← backend names base
  -- Preserve the input checks preceding the postponement point in
  -- Lean 4.37's Compiler.LCNF.PassManager.run, including noncomputability.
  let names ← names.filterM shouldGenerateCode
  if names.isEmpty then return
  if names.contains `main then
    if let some info ← LCNF.getDeclInfo? `main then
      unless isValidMainType info.type do
        throwError "`main` function must have type `(List String →)? IO (UInt32 | Unit | PUnit)`"
  let declNames ← CompilerM.run do
    let decls ← names.mapM toDecl
    for d in decls do checkMeta d
    return decls.map (·.name)
  modifyEnv (postponedCompileDeclsExt.addEntry · {declNames, options := ← getOptions})

/-- For the final legacy application only. Keep the resulting olean private
    to the Sinter build. No later Lean source may import it for execution.
    The compiler hook is process-wide. Use in the serial launcher and
    complete all frontend tasks within the action. -/
def withDeferred {α : Type} (terminal : Name) (opts : Options) (act : Options → IO α) : IO α := do
  let backend ← compileDeclsRef.get
  compileDeclsRef.set (defer backend terminal)
  try
    act (compiler.postponeCompile.set opts true)
  finally
    compileDeclsRef.set backend

end Sinter.Terminal
