-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Sinter.Core.ObservationLookup
import Sinter.Elab.ObservationSynthesis

/-! Specialize raw character lookup at a closed literal table. A bounded
syntactic filter avoids evaluating arbitrary user functions. The candidate
still has to discharge the exact table check in the kernel. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationLookup
open Lean Meta Sinter.Core.Observation

private def rule? : Name → Option (Name × Name)
  | ``String.Pos.Raw.get => some (``Lookup.get, ``Lookup.get_eq)
  | ``String.Pos.Raw.get! => some (``Lookup.bang, ``Lookup.bang_eq)
  | ``String.Pos.Raw.get? => some (``Lookup.optional, ``Lookup.optional_eq)
  | _ => none

-- Kernel reduction of an alias need not describe an external runtime table.
private def ordinary (env : Environment) (n : Name) : Bool :=
  !isExtern env n && (Compiler.getImplementedBy? env n).isNone &&
    ((Compiler.CSimp.ext.getState env).map.find? n).isNone

private def literal? (env : Environment) : Nat → Expr → Option String
  | 0, _ => none
  | depth+1, e => do
    match e.consumeMData with
    | .lit (.strVal s) =>
      guard (0 < s.utf8ByteSize && s.utf8ByteSize ≤ 128 && s.length == s.utf8ByteSize)
      return s
    | .const n [] =>
      let some (.defnInfo d) := env.find? n | none
      guard (d.safety == .safe && d.levelParams.isEmpty && ordinary env n && d.type.isConstOf ``String)
      literal? env depth d.value
    | _ => none

private def site (env : Environment) : Expr → Bool
  | .app (.const n []) s => (rule? n).isSome && (literal? env 5 s).isSome
  | _ => false

private def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless d.safety == .safe && d.levelParams.isEmpty && ordinary env d.name do
    throwError "expected ordinary monomorphic definition"
  let mut value := d.value
  let mut proof := none
  -- Each congruence changes every use of a single partial application.
  -- Bound the number of distinct tables and operations in one body.
  for _ in [:4] do
    let some e := value.find? (site env) | break
    let some (worker,law) := rule? e.appFn!.constName! | unreachable!
    let s := e.appArg!
    let some str := literal? env 5 s | unreachable!
    let cs := toExpr str.toList
    match Kernel.isDefEq env {} (mkApp (mkConst ``Lookup.check) cs) (mkConst ``Bool.true) with
    | .ok true => pure ()
    | .error .interrupted => throwInterruptException
    | _ => throwError "unverified lookup table"
    let eq := mkApp4 (mkConst law) s cs (← mkEqRefl s) (← mkEqRefl (mkConst ``Bool.true))
    let replace := fun f => value.replace fun t => if t == e then some f else none
    let ctx ← withLocalDeclD `lookup (← inferType e) fun f => mkLambdaFVars #[f] (replace f)
    let h ← mkCongrArg ctx eq
    proof ← match proof with
      | some prev => some <$> mkEqTrans prev h
      | none => pure (some h)
    value := replace (mkApp (mkConst worker) s)
  let some h := proof | throwError "no constant character lookup"
  return (value,h)

def strategy : ObservationSynthesis.Strategy :=
  ⟨"_lookup", fun env d => d.safety == .safe && d.levelParams.isEmpty &&
    (d.value.find? (site env)).isSome && ordinary env d.name, plan⟩

end Sinter.Elab.ObservationLookup
