-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
import Sinter.Core.CountedArray

/-! Emit a separate counted word-slice adapter for a pure Lean map.
The original function and its managed callers are unchanged. -/
set_option autoImplicit false
namespace Sinter.Elab.CountedArray
open Lean Meta Elab Command Sinter.Core.Counted Sinter.Core.CountedArray

private def ops := [``Op.xor,``Op.and,``Op.or,``Op.add,``Op.sub]

/-- Require conversion of the full function, including operand order
    and its typeclass dictionaries. A matching type alone is insufficient. -/
def infer? (src : Name) : MetaM (Option Expr) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? src | return none
  if d.safety != .safe || !d.levelParams.isEmpty || isExtern env src ||
      (Compiler.getImplementedBy? env src).isSome then return none
  -- Restrict extraction to the actual Array.map surface. Do not
  -- discard traces or unfold user-supplied operational overrides.
  let .lam _ _ (.lam _ _ body _) _ := d.value | return none
  unless body.isAppOfArity ``Array.map 4 do return none
  for name in body.getUsedConstants do
    if [`dbgTrace,`dbgTraceVal,`dbgTraceIfShared,`dbgSleep,`panic,`panicWithPos,
        `panicWithPosWithDecl,`unsafeCast,`unsafeIO].contains name then return none
    let some i := env.getModuleIdxFor? name | return none
    unless env.header.moduleNames[i.toNat]!.getRoot == `Init do return none
  -- Bitwise primitives can inherit choice from Init. This is an
  -- ordinary typed adapter and never installs a csimp replacement.
  unless (← collectAxioms src).all (fun n => n == ``propext || n == ``Quot.sound || n == ``Classical.choice) do return none
  unless ← isDefEq d.type (mkConst ``Source) do return none
  let f := mkConst src
  for n in ops do
    let op := mkConst n
    match Kernel.isDefEq env {} f (mkApp (mkConst ``source) op) with
    | .ok true => return some (mkApp3 (mkConst ``Adapter.mk) f op (← mkEqRefl f))
    | .error .interrupted => throwInterruptException
    | _ => continue
  return none

elab "derive_counted_map " src:ident " as " dst:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let name := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let some value ← infer? root | throwError "expected a supported Array UInt64 word map"
    let type := mkApp (mkConst ``Adapter) (mkConst root)
    addAndCompile (.defnDecl {name,levelParams := [],type,value,hints := .abbrev,safety := .safe})

end Sinter.Elab.CountedArray
