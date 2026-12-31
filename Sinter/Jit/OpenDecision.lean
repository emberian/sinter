/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.SinterDecide
import Sinter.Refine.InternTable
import Sinter.Jit.OpenNbe

/-! Exact conversion frames have their own declaration table. Only the two
ephemeral operands can contain free variables or ambient universe parameters.
The kernel audits the original expressions and local context before export. -/

set_option autoImplicit false
namespace Sinter.Jit.OpenDecision
open Frontend Cert

structure Session where
  symbols : InternTable := {}
  env : KEnv := {}

private def operandScoped (t : InternTable) (depth : Nat) : KExpr → Bool
  | .bvar i => i < depth
  | .const n _ => t.contains n
  | .proj n _ e => t.contains n && operandScoped t depth e
  | .app f x => operandScoped t depth f && operandScoped t depth x
  | .lam _ a b | .forallE _ a b => operandScoped t depth a && operandScoped t (depth+1) b
  | .letE _ a v b => operandScoped t depth a && operandScoped t depth v && operandScoped t (depth+1) b
  | .sort _ | .fvar _ | .lit _ => true

private def closedRec (r : KRecVal) : Bool :=
  CicErasureSim.wellScoped r.levelParams 0 r.type &&
    r.rules.all (fun q => CicErasureSim.wellScoped r.levelParams 0 q.rhs)

private def closedBlock : KDecl → Bool
  | .indBlock ts cs rs =>
    ts.all (fun v => CicErasureSim.wellScoped v.levelParams 0 v.type) &&
    cs.all (fun v => CicErasureSim.wellScoped v.levelParams 0 v.type) && rs.all closedRec
  | .auxRec r => closedRec r
  | .quotDecl _ ps ty _ => CicErasureSim.wellScoped ps 0 ty
  | _ => true -- ConePure.edges checks definitions and theorems.

/-- No erased entries, externs, overrides or duplicate names. The session
never stores a local context, a root, or an answer to a previous query. -/
def extend (old : Session) (delta : List KDecl) (lhs rhs : KExpr) : Except String Session := do
  let mut t := old.symbols
  for d in delta do
    for n in CicErasureSim.declaredNames d do
      if t.contains n then throw s!"duplicate declaration {n}"
      t := (t.intern n).2
  for d in delta do
    let n::_ := CicErasureSim.declaredNames d | throw "empty declaration"
    let .ok refs := ConePure.edges ⟨[d],[]⟩ n | throw s!"ineligible declaration {n}"
    unless closedBlock d && refs.all t.contains do throw s!"open dependency of {n}"
  unless operandScoped t 0 lhs && operandScoped t 0 rhs do throw "invalid conversion operand"
  return ⟨t, ⟨delta ++ old.env.decls, []⟩⟩

end Sinter.Jit.OpenDecision
