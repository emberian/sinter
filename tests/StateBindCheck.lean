-- SPDX-License-Identifier: AGPL-3.0-only
import tests.StateBind
import Sinter.Frontend.Dictionary
import Sinter.Elab.Cone

set_option maxRecDepth 16384
namespace StateBindTest.Replay
open Lean Sinter.Elab Sinter.Frontend StateBindTest
private def toName : KName → Lean.Name
  | .anonymous => .anonymous
  | .str p s => .str (toName p) s
  | .num p i => .num (toName p) i

private def toLevel : KLevel → Lean.Level
  | .zero => .zero
  | .succ u => .succ (toLevel u)
  | .max u v => .max (toLevel u) (toLevel v)
  | .imax u v => .imax (toLevel u) (toLevel v)
  | .param n => .param (toName n)

private def kernelTerm : KExpr → Lean.Expr
  | .fvar id => .fvar ⟨toName id⟩
  | .bvar i => .bvar i
  | .lit (.natVal n) => .lit (.natVal n)
  | .lit (.strVal s) => .lit (.strVal s)
  | .sort u => .sort (toLevel u)
  | .const c us => .const (toName c) (us.map toLevel)
  | .proj s i e => .proj (toName s) i (kernelTerm e)
  | .app f a => .app (kernelTerm f) (kernelTerm a)
  | .lam n a b => .lam (toName n) (kernelTerm a) (kernelTerm b) .default
  | .forallE n a b => .forallE (toName n) (kernelTerm a) (kernelTerm b) .default
  | .letE n a v b => .letE (toName n) (kernelTerm a) (kernelTerm v) (kernelTerm b) false


run_cmd do
  for (n,expect) in [(``chain,true),(``changed,false),(``narrow,true),(``wide,false)] do
    let .ok ke := extractEnvConeToKEnv (← getEnv) n | throwError "missing cone"
    let env := CompileEnv.indexed ke
    let some (.defn _ _ _ body _) := env.findDecl? (kernelName n) | throwError "missing step"
    let out := OleanLower.prepareWith env (fun _ => true) body
    let key := kernelName ``Bind.bind
    unless (exprUsedConsts body).contains key do throwError "expected bind in {n}"
    if (exprUsedConsts out).contains key == expect then throwError "unexpected binder decision for {n}"
    let target := kernelTerm out
    let .ok _ := Kernel.check (← getEnv) {} target | throwError "ill-typed rewrite of {n}: {target}"
    let .ok true := Kernel.isDefEq (← getEnv) {} (mkConst n) target
      | throwError "kernel conversion rejected {n}"

run_cmd do
  let .ok ke := extractEnvConeToKEnv (← getEnv) ``chain | throwError "missing cone"
  let some (.defn _ _ ty body _) := ke.findDecl? (kernelName ``chain) | throwError "missing chain"
  let bind := kernelName ``Bind.bind
  let inst := kernelName ``instMonadAction
  let run := kernelName ``Action.run
  let prepare := fun (ops : OperationalBodies) => do
    let .ok (env,_,_) := Dictionary.compilerInputs ke true true ops |
      throwError "invalid synthetic environment"
    return env.prepareBody ty body
  let original := OleanLower.prepareBody (CompileEnv.indexed ke) body
  for n in [bind, inst, run, kernelName ``Monad.toBind] do
    let out ← prepare {implementedBy := [(n, .mkSimple "other")]}
    unless out == original do throwError "ignored implementation override {n}"
  let hidden := KDecl.defn (.str run "_unsafe_rec") [] (.sort .zero) (.sort .zero)
  unless (← prepare {bodies := [hidden]}) == original do throwError "ignored companion"
  let .lam _ _ (.letE _ _ first _) := (← prepare {}) | throwError "first action must be strict"
  unless (exprUsedConsts first).contains (kernelName ``StateBindTest.read) do
    throwError "delayed the action under the state lambda"

end StateBindTest.Replay
