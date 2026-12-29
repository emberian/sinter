/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.Cone
import Sinter.Hints.RuleLaws

/-!
Import this module to register and inspect rules. For example,

```lean
@[sinter_inline_phase 1] def via (g : Nat → Nat) (x : Nat) := g x
def compose (g f : Nat → Nat) (x : Nat) := g (f x)
@[sinter_rule 2] theorem fuse (g f : Nat → Nat) (x : Nat) :
    via g (via f x) = via (compose g f) x := rfl
def pipeline (g f : Nat → Nat) (x : Nat) := via g (via f x)
#sinter_rules pipeline
```

An equation fires only in its declared phase (default 2). An inline tag
opens a saturated call in that phase and remains enabled in later phases.
Use local attributes for experiments. Registration inspects checked
declarations, including proof bodies. Only names and phases persist.

The preview includes kernel equations for which no computational model
is installed. The compiler requires a Certified program before lowering.
A library can supply a Provider via certifyWith and pass the result to
eraseEntry. See RuleFusion for an example of deriving an operator law.
-/
set_option autoImplicit false
namespace Sinter.Elab.Rules
open Lean Lean.Elab Command Sinter.Frontend Sinter.Hints Sinter.Hints.VerifiedRules

structure Entry where
  name : Name
  phase : RulePhase
  inlineBody : Bool
  head : Name := .anonymous
  deriving Inhabited

def Entry.directive (e : Entry) : Directive := ⟨kernelName e.name,e.phase,e.inlineBody⟩

private initialize registry : SimpleScopedEnvExtension Entry (List Entry) ←
  registerSimpleScopedEnvExtension {
    initial := []
    addEntry := fun es e => e :: es
  }

syntax (name := sinter_rule) "sinter_rule" (ppSpace num)? : attr
syntax (name := sinter_inline_phase) "sinter_inline_phase" ppSpace num : attr

private def phaseOf (n : Nat) : CoreM RulePhase :=
  match n with
  | 2 => pure .high
  | 1 => pure .inlineDefs
  | 0 => pure .final
  | _ => throwError "Sinter expects phase 2, 1 or 0"

private def toName : KName → Name
  | .anonymous => .anonymous
  | .str p s => .str (toName p) s
  | .num p i => .num (toName p) i

private def register (e : Entry) (kind : AttributeKind) : CoreM Unit := do
  let env ← getEnv
  if (registry.getState env).any (·.name == e.name) then
    throwError "Sinter already has a phase for {e.name}"
  -- Imported axiom summaries cover dependencies hidden by module visibility.
  for ax in ← collectAxioms e.name do
    unless ax == ``propext || ax == ``Quot.sound do
      throwError "Sinter rejected {e.name} due to forbidden axiom {ax}"
  let kenv ← match Cone.proof env e.name with
    | .ok k => pure k
    | .error msg => throwError "Sinter rejected {e.name} due to {msg}"
  match verifyExprRule kenv e.directive with
  | .error why => throwError "Sinter rejected {e.name} ({reprStr why})"
  | .ok rule => registry.add {e with head := toName rule.templates.head} kind

initialize
  registerBuiltinAttribute {
    name := `sinter_rule
    descr := "Phase-controlled Sinter equality (default phase 2)"
    add := fun name stx kind => do
      let n := stx[1].getOptional?.bind Syntax.isNatLit?
      register ⟨name, ← phaseOf (n.getD 2), false,.anonymous⟩ kind
  }

initialize
  registerBuiltinAttribute {
    name := `sinter_inline_phase
    descr := "First phase in which Sinter can unfold a saturated call"
    add := fun name stx kind => do
      let some n := stx[1].isNatLit? | throwError "expected phase number"
      register ⟨name, ← phaseOf n, true,.anonymous⟩ kind
  }

structure Input where
  env : KEnv
  count : Nat
  prg : Program env

def reflect (env : Environment) (entry : Name) (preview := false) : Except String Input := do
  let es := (registry.getState env).reverse
  let roots := es.map fun e => (if preview then entry else e.head, e.name)
  let (k,count,seen) ← Cone.extractWith env entry roots
  let rules ← (es.filter fun e => preview || seen.contains e.head).mapM fun e =>
    (verifyExprRule k e.directive).mapError fun why => s!"rejected {e.name} ({reprStr why})"
  let prg ← (program rules).mapError fun why => s!"conflicting Sinter phases ({reprStr why})"
  return ⟨k,count,prg⟩

/-- Keep outer binder types and names intact. In particular a matched
slot is substituted in exactly the same frame in which it was bound. -/
def prepare {E : KEnv} (prg : Program E) (trace : Bool) : KExpr → Result
  | .lam n t b =>
    let body := prepare prg trace b
    { body with expr := .lam n t body.expr }
  | b => runPhasedRules prg b trace

def rewrite {E : KEnv} (c : Certified E) (body : KExpr) : KExpr :=
  if c.prg.rules.isEmpty then body else (prepare c.prg false body).expr

/-- Remove exactly the original parameters. The result of a rule can
itself be a lambda, and must not be mistaken for another parameter. -/
def openParams : Nat → KExpr → KExpr
  | n+1, .lam _ _ b => openParams n b
  | _, t => t

theorem prepare_body {E : KEnv} (prg : Program E) (trace : Bool) (v : KExpr) :
    openParams (peelBody v).1 (prepare prg trace v).expr =
    (runPhasedRules prg (peelBody v).2 trace).expr := by
  induction v with
  | lam n t b _ ih => exact ih
  | _ => rfl

#trjitt_verify_axioms prepare_body

theorem rewrite_sound {E : KEnv} (c : Certified E) (v : KExpr)
    (ρ : List CicErasureSim.CicVal) (y : CicErasureSim.CicVal) :
    (∃ k, CicErasureSim.evalCic k E ρ (peelBody v).2 = some y) ↔
    (∃ k, CicErasureSim.evalCic k E ρ
      (openParams (peelBody v).1 (rewrite c v)) = some y) := by
  unfold rewrite
  split
  · have h : openParams (peelBody v).1 v = (peelBody v).2 := by
      induction v with
      | lam _ _ _ _ ih => exact ih
      | _ => rfl
    rw [h]
  · rw [prepare_body]
    exact c.sound _ ρ y

#trjitt_verify_axioms rewrite_sound

private def reason : Miss → String
  | .phase => "inactive phase"
  | .head => "no matching head"
  | .arity => "different number of arguments"
  | .shape => "nested application, literal or constant differs"
  | .universe => "universe levels differ"
  | .repeatedSlot i => s!"different arguments for repeated variable #{i}"

/-- Trace only when requested. Summarize unsuccessful attempts at the
most specific point reached, without dumping the whole expression DAG. -/
def explain (i : Input) (e : KExpr) : String := Id.run do
  let out := prepare i.prg true e
  let missing := i.prg.rules.filter fun r => (law? i.env r.templates).isNone
  let mut lines := #[]
  if !missing.isEmpty then
    let names := missing.map fun r => r.directive.name.toString
    lines := lines.push s!"Kernel preview. Missing evaluator laws for {String.intercalate ", " names}"
  for p in [RulePhase.high,.inlineDefs,.final] do
    let mut entries := #[]
    for r in i.prg.rules do
      let d := r.directive
      let title := if d.unfoldDef then s!"inline {d.name}" else d.name.toString
      if !active d p then
        if d.unfoldDef && p.number > d.phase.number then
          entries := entries.push s!"  {title} held until phase {d.phase.number}"
        continue
      let tried := out.events.filter fun ev => ev.phase == p && ev.rule == d
      let count := tried.countP (·.miss.isNone)
      if count > 0 then
        entries := entries.push s!"  {title} fired {count}"
      else
        let reasons := (tried.filterMap (·.miss)).eraseDups
        let close := reasons.filter (· != .head)
        let misses := if close.isEmpty then reasons else close
        let why := if misses.isEmpty then "shadowed by an earlier rule" else
          String.intercalate ", " (misses.map reason)
        entries := entries.push s!"  {title} skipped ({why})"
    lines := (lines.push s!"phase {p.number}") ++ entries
  return String.intercalate "\n" lines.toList

elab "#sinter_rules " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let i ← match reflect (← getEnv) name true with
    | .ok i => pure i
    | .error msg => throwErrorAt id "{msg}"
  let some (.defn _ _ _ v none) := i.env.findDecl? (kernelName name)
    | throwErrorAt id "expected a transparent definition"
  logInfo m!"{name}\n{explain i v}"

end Sinter.Elab.Rules
