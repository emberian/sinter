-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Elab.BuiltinEvalCommand
import Lean.Elab.Deriving
import Lean.Meta.Check
import Lean.Util.CollectAxioms
import Lean.Util.Heartbeats

/-!
Conditional implementations and the facts that can make them applicable.
`@[sinter_offer]` indexes an equation by the source expression's head.
`@[sinter_supply]` indexes a fact or implication by its conclusion's head.
An index hit is a hint. Consumers still have to instantiate the actual
declaration, prove every premise and check the resulting replacement.

Only declaration names and signature summaries cross a module boundary.
Lean's scoped environment extension restores local and scoped visibility.
No successful instantiation, failed search or metavariable is persistent.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationLibrary
open Lean Meta

inductive Kind where
  | offer
  | supply
  deriving Repr, Inhabited, DecidableEq

structure Entry where
  kind : Kind
  decl : Name
  head : Name
  arity : Nat
  premises : Nat
  inputs : Nat
  deriving Repr, Inhabited, DecidableEq

/-- Query keys are syntactic. Delta reduction here would lose the
    distinction between an abstract operation and its implementation. -/
def head? (e : Expr) : Option Name := e.getAppFn'.constName?

private structure Index where
  byHead : NameMap (Array Name) := {}
  byDecl : NameMap Entry := {}
  byArity : NameMap (Std.HashMap Nat (Array Name)) := {}
  count : Nat := 0
  deriving Inhabited

private def Index.insert (idx : Index) (entry : Entry) : Index :=
  if idx.byDecl.contains entry.decl then idx else
    let bucket := (idx.byHead.find? entry.head).getD #[]
    let arities := (idx.byArity.find? entry.head).getD {}
    let exact := (arities.getD entry.inputs #[]).binInsert Name.lt entry.decl
    { byArity := idx.byArity.insert entry.head (arities.insert entry.inputs exact)
      byHead := idx.byHead.insert entry.head (bucket.binInsert Name.lt entry.decl)
      byDecl := idx.byDecl.insert entry.decl entry
      count := idx.count + 1 }

private structure Registry where
  offer : Index := {}
  supply : Index := {}
  deriving Inhabited

private def Registry.insert (s : Registry) (e : Entry) : Registry :=
  match e.kind with
  | .offer => {s with offer := s.offer.insert e}
  | .supply => {s with supply := s.supply.insert e}

private initialize library : SimpleScopedEnvExtension Entry Registry ←
  registerSimpleScopedEnvExtension {initial := {}, addEntry := Registry.insert}

private def index (env : Environment) (kind : Kind) : Index :=
  match kind with
  | .offer => (library.getState env).offer
  | .supply => (library.getState env).supply

/-- Direct lookup in the current snapshot. Each bucket is sorted by
    declaration name so an import-order change cannot affect truncation. -/
def offers (env : Environment) (head : Name) : Array Name :=
  ((index env .offer).byHead.find? head).getD #[]

/-- Distinguish arity in the application from the number of proof
    and data binders in the theorem telescope. -/
def offersAt (env : Environment) (head : Name) (inputs : Nat) : Array Name :=
  ((index env .offer).byArity.find? head).bind (·[inputs]?) |>.getD #[]

def supplies (env : Environment) (head : Name) : Array Name :=
  ((index env .supply).byHead.find? head).getD #[]

def count (env : Environment) (kind : Kind) : Nat := (index env kind).count

def metadata? (env : Environment) (decl : Name) (kind : Kind := .offer) : Option Entry :=
  (index env kind).byDecl.find? decl

private def inspect (kind : Kind) (decl : Name) : MetaM Entry := do
  let .thmInfo thm ← getConstInfo decl | throwError "Sinter requires a theorem for {decl}"
  for ax in ← collectAxioms decl do
    unless ax == ``propext || ax == ``Quot.sound do
      throwError "Sinter rejected {decl} due to forbidden axiom {ax}"
  forallTelescope thm.type fun params c => do
    let target ← match kind with
      | .offer => do
        let some (_, lhs, _) := c.consumeMData.eq? |
          throwError "Sinter offer {decl} must conclude with an equality"
        pure lhs
      | .supply => pure c
    let some head := head? target |
      throwError "Sinter rule {decl} needs a constant at the head of its pattern"
    let mut premises := 0
    for x in params do
      if ← isProof x then
        premises := premises + 1
      else if !target.containsFVar x.fvarId! then
        let b ← x.fvarId!.getDecl
        throwError "Sinter rule {decl} cannot infer parameter {b.userName} from its pattern"
    return ⟨kind,decl,head,params.size,premises,target.getAppNumArgs⟩

/-- Both generated and source-authored rules go through the same checks. -/
private def install (kind : Kind) (decl : Name) (scope : AttributeKind) : CoreM Unit :=
  do library.add (← (inspect kind decl).run') scope

def registerOffer (name : Name) : CoreM Unit := install .offer name .global

def registerSupply (name : Name) : CoreM Unit := install .supply name .global

private def register (name : Name) (kind : Kind) (descr : String) : IO Unit :=
  registerBuiltinAttribute {
    name, descr
    add := fun decl stx scope => do
      Attribute.Builtin.ensureNoArgs stx
      install kind decl scope
  }

initialize register `sinter_offer .offer "Candidate implementation justified by a conditional equality"
initialize register `sinter_supply .supply "Proof rule for discharging Sinter implementation premises"

end Sinter.Elab.ObservationLibrary
