/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CicErasureSim
import Sinter.Frontend.LeanExpr

/-!
Rules are extracted from theorem types in a checked kernel export. Phase 2
preserves library calls, phase 1 can open implementations, and phase 0 is
the last traversal before the frontend prepares a worker for erasure.
A phase visits each input site once per kind of directive.

The algebra in this file proves the substitution and traversal theorems
for arbitrary operator laws. RuleLaws builds the proof-carrying program
used by the interactive compiler. A law quantifies over semantic values,
independent of the expression being compiled. In particular, the pass
never runs a source or target interpreter to decide whether to commit a
rewrite. Success is compared over all fuel budgets because a removed
delta step can turn a timeout into a value.
-/

set_option autoImplicit false
namespace Sinter.Hints
open Sinter.Frontend Sinter.Frontend.CicErasureSim

/-- Descending phases. A tag denotes the first phase where inlining is allowed.
An equation runs only in its own phase. -/
inductive RulePhase where
  | high | inlineDefs | final
  deriving DecidableEq, Repr, Inhabited

def RulePhase.number : RulePhase → Nat
  | .high => 2
  | .inlineDefs => 1
  | .final => 0

namespace VerifiedRules

/-- No substitution under a binder. A closed lambda can be an atom, and a
slot can match a function or an open expression in the caller's context. -/
inductive Pat where
  | slot (index : Nat)
  | atom (value : KExpr)
  | closed (body : KExpr)
  | app (fn arg : Pat)
  deriving Repr, DecidableEq

abbrev Levels := List (KName × KLevel)
abbrev Slots := List (Nat × KExpr)

def Pat.inst (ls : Levels) (σ : Nat → KExpr) : Pat → KExpr
  | .slot i => σ i
  | .atom a => a.instLevels ls
  | .closed a => a
  | .app f x => .app (f.inst ls σ) (x.inst ls σ)

def pattern (ps : List KName) : KExpr → Option Pat
  | .bvar i => some (.slot i)
  | .app f x => return .app (← pattern ps f) (← pattern ps x)
  | a => if wellScoped ps 0 a then some (.atom a) else none

/-- Every variable is determined by the left side, including implicit
types, dictionaries and proof arguments. Exclude flexible heads on the
left (matching `f x` against `g y` need not determine the type of x). -/
def rigid : Pat → Bool
  | .app (.slot _) _ => false
  | .app f x => rigid f && rigid x
  | .atom (.const ..) | .atom (.lit ..) | .atom (.sort ..) | .slot _ => true
  | _ => false

def occurs (i : Nat) : Pat → Bool
  | .slot j => i == j
  | .atom _ | .closed _ => false
  | .app f x => occurs i f || occurs i x

def levelVars : KLevel → List KName
  | .param p => [p]
  | .succ u => levelVars u
  | .max u v | .imax u v => levelVars u ++ levelVars v
  | .zero => []

def params : Pat → List KName
  | .atom (.const _ us) => us.flatMap levelVars
  | .atom (.sort u) => levelVars u
  | .app f x => params f ++ params x
  | _ => []

structure Directive where
  name : KName
  phase : RulePhase
  unfoldDef : Bool := false
  deriving Repr, DecidableEq

structure Templates where
  head : KName
  lhs : Pat
  rhs : Pat
  deriving Repr, DecidableEq

inductive Refusal where
  | theoremRequired | unsafeCone | badEquation | unboundSlot
  | unboundUniverse | unsupportedPattern | transparentDefRequired
  | prematureInline (target : KName)
  deriving Repr, DecidableEq

def peel : KExpr → Nat × KExpr
  | .forallE _ _ b => let (k, t) := peel b; (k+1, t)
  | t => (0, t)

def peelBody : KExpr → Nat × KExpr
  | .lam _ _ b => let (k, t) := peelBody b; (k+1, t)
  | t => (0, t)

/-- Work on a kernel-checked export. An arbitrary parsed KEnv is syntax
and does not on its own attest that Lean checked a proof. -/
def readEquation (ps : List KName) (ty : KExpr) : Except Refusal Templates := do
  let (arity, conclusion) := peel ty
  let (.const eq [_], [_, l, r]) := conclusion.getAppFnArgs | throw .badEquation
  unless eq == .mkSimple "Eq" do throw .badEquation
  let .const head _ := l.getAppFnArgs.1 | throw .unsupportedPattern
  unless wellScoped ps 0 ty do throw .badEquation
  let some lhs := pattern ps l | throw .unsupportedPattern
  let some rhs := pattern ps r | throw .unsupportedPattern
  unless rigid lhs do throw .unsupportedPattern
  unless (List.range arity).all (fun i => occurs i lhs) do throw .unboundSlot
  unless ps.all (params lhs).contains && decide ps.Nodup do throw .unboundUniverse
  return ⟨head, lhs, rhs⟩

/-- Saturated delta/beta expansion. If the body contains binders around
slots, expose the original lambda with its arguments. The existing
capture-avoiding beta reducer in lowerExprCps handles that case. -/
def readInline (n : KName) (ps : List KName) (v : KExpr) : Except Refusal Templates := do
  unless wellScoped ps 0 v && decide ps.Nodup do throw .unsupportedPattern
  let (k,b) := peelBody v
  let args := (List.range k).reverse.map Pat.slot
  let lhs := args.foldl Pat.app (.atom (.const n (ps.map KLevel.param)))
  -- Keep the redex for strict calls. The decoder reads argument masks
  -- from the original binder types, including higher-order parameters.
  let rhs := if ps.isEmpty && k > 0 && !(k == 1 && b == .bvar 0) then
      args.foldl Pat.app (.closed ((alpha v).instLevels []))
    else (pattern ps b).getD (args.foldl Pat.app (.atom v))
  return ⟨n, lhs, rhs⟩

/-- Projections also depend on the record declaration. -/
private def edges : KExpr → List KName
  | .const n _ => [n]
  | .app f x | .lam _ f x | .forallE _ f x => edges f ++ edges x
  | .letE _ a v b => edges a ++ edges v ++ edges b
  | .proj n _ e => n :: edges e
  | _ => []

private def recEdges (r : KRecVal) :=
  r.all ++ edges r.type ++ r.rules.flatMap fun eq => eq.ctor :: edges eq.rhs

/-- Sinter's csimp check treats inductive blocks and recursors as leaves.
Supply the missing edges as roots of that check. A kernel export has no
separate partiality bit, so also refuse the opaque inhabitant of a
partial definition, even when an opaque value was exported. -/
private def roots (env : KEnv) : Nat → List KName → List KName → Option (List KName)
  | 0, _, _ => none
  | _+1, seen, [] => some seen
  | k+1, seen, n::ns =>
    if seen.contains n then roots env k seen ns else do
      let more ← match env.findDecl? n with
        | some (.opaqueDecl ..) => none
        | some (.axiomDecl a _ ty) =>
          if a == .mkSimple "propext" || a == .mkStr2 "Quot" "sound" then some (edges ty)
          else none
        | some (.indBlock ts cs rs) =>
          some (ts.flatMap (fun t => edges t.type) ++ cs.flatMap (fun c => edges c.type) ++
            rs.flatMap recEdges)
        | some (.auxRec r) => some (recEdges r)
        | some (.quotDecl _ _ ty _) => some (edges ty)
        | some (.thm _ _ ty v) | some (.defn _ _ ty v _) => some (edges ty ++ edges v)
        | none => some []
      roots env k (n::seen) (more ++ ns)

def transparentCone (env : KEnv) (root : KName) : Bool :=
  match roots env 65536 [] [root] with
  | none => false
  | some deps => checkProofConeAxiomFree 131072 env [] deps

/-- The existing checker follows types and proof bodies. Seed it at the
declaration itself, never just at the constants on the two sides. -/
def load (env : KEnv) (d : Directive) : Except Refusal Templates := do
  if d.unfoldDef then
    let some (.defn _ ps _ v none) := env.findDecl? d.name | throw .transparentDefRequired
    unless transparentCone env d.name do throw .unsafeCone
    readInline d.name ps v
  else
    let some (.thm _ ps ty _) := env.findDecl? d.name | throw .theoremRequired
    unless transparentCone env d.name do throw .unsafeCone
    readEquation ps ty

end VerifiedRules
open VerifiedRules

/-- The environment index prevents mixing a checked rule with a different
definition of its head. There is no separate, caller-supplied RHS. -/
structure VerifiedExprRule (env : KEnv) where
  directive : Directive
  templates : Templates
  admission : load env directive = .ok templates

def verifyExprRule (env : KEnv) (d : Directive) : Except Refusal (VerifiedExprRule env) :=
  match h : load env d with
  | .ok t => .ok ⟨d,t,h⟩
  | .error e => .error e

namespace VerifiedRules
variable {env : KEnv}

def mentions (n : KName) : Pat → Bool
  | .atom (.const c _) => c == n
  | .app f a => mentions n f || mentions n a
  | _ => false

/-- A protected occurrence may be nested (for example the inner map).
Reject conflicting schedules before any expression is visited. -/
def checkSchedule (rs : List (VerifiedExprRule env)) : Except Refusal Unit := do
  for i in rs do
    if i.directive.unfoldDef then
      for r in rs do
        if !r.directive.unfoldDef && r.directive.phase.number ≤ i.directive.phase.number &&
            mentions i.directive.name r.templates.lhs then
          throw (.prematureInline i.directive.name)

inductive Miss where
  | phase | head | arity | shape | universe | repeatedSlot (i : Nat)
  deriving Repr, DecidableEq

def bindLevel (ls : Levels) : KLevel → KLevel → Except Miss Levels
  | .param p, u =>
    match ls.lookup p with
    | none => .ok ((p,u)::ls)
    | some v => if v == u then .ok ls else .error .universe
  | .zero, .zero => .ok ls
  | .succ u, .succ v => bindLevel ls u v
  | .max a b, .max c d | .imax a b, .imax c d => do bindLevel (← bindLevel ls a c) b d
  | _, _ => .error .universe

def bindLevels : Levels → List KLevel → List KLevel → Except Miss Levels
  | ls, [], [] => .ok ls
  | ls, u::us, v::vs => do bindLevels (← bindLevel ls u v) us vs
  | _, _, _ => .error .universe

structure Bindings where
  ls : Levels := []
  slots : Slots := []

def Bindings.get (b : Bindings) (i : Nat) : KExpr :=
  (b.slots.lookup i).getD (.bvar i)

def inferBindings (s : Bindings) : Pat → KExpr → Except Miss Bindings
  | .slot i, a =>
    match s.slots.lookup i with
    | none => .ok { s with slots := (i,a) :: s.slots }
    | some v => if v == a then .ok s else .error (.repeatedSlot i)
  | .app f a, .app g b => do inferBindings (← inferBindings s f g) a b
  | .atom (.const n us), .const m vs => do
    unless n == m do throw .shape
    return { s with ls := ← bindLevels s.ls us vs }
  | .atom (.sort u), .sort v => do return { s with ls := ← bindLevel s.ls u v }
  | .atom (.lit l), .lit k => if l == k then .ok s else .error .shape
  | _, _ => .error .shape

def arity : Pat → Nat
  | .app f _ => arity f + 1
  | _ => 0

def active (d : Directive) (p : RulePhase) : Bool :=
  if d.unfoldDef then p.number ≤ d.phase.number else p == d.phase

/-- Matching is solely on the input. The reconstruction test witnesses
the simultaneous substitution including every level and repeated slot. -/
def matchRule (p : RulePhase) (r : VerifiedExprRule env) (e : KExpr) :
    Except Miss { s : Bindings // r.templates.lhs.inst s.ls s.get = e } := do
  unless active r.directive p do throw .phase
  let (.const n _, args) := e.getAppFnArgs | throw .head
  unless n == r.templates.head do throw .head
  unless args.length == arity r.templates.lhs do throw .arity
  let s ← inferBindings {} r.templates.lhs e
  if h : r.templates.lhs.inst s.ls s.get = e then return ⟨s,h⟩
  else throw .shape

end VerifiedRules
variable {env : KEnv}

def applyVerifiedRule (p : RulePhase) (r : VerifiedExprRule env) (e : KExpr) :
    Except Miss KExpr :=
  (matchRule p r e).map fun s => r.templates.rhs.inst s.val.ls s.val.get

namespace VerifiedRules

/-- A partial value represented by its graph. Distinguish decode failure
from a well-formed divergent expression at live argument sites. -/
structure Meaning where
  mask : Mask
  yields : CicVal → Prop

abbrev Den := Option Meaning

def succeeds (ρ : List CicVal) (t : Term) (v : CicVal) : Prop :=
  ∃ k, reduce k ρ t = some v

def meaning (ρ : List CicVal) (s : Source) : Meaning :=
  ⟨s.mask, succeeds ρ s.term⟩

def denote (E : KEnv) (ρ : List CicVal) (e : KExpr) : Den :=
  (decode E e).toOption.map (meaning ρ)

def observe (d : Den) := d.map Meaning.yields

/-- Application in the semantic algebra. The argument's *residual*
calling convention is irrelevant. The function's is essential. -/
def call (f : Den) (a : Option (CicVal → Prop)) : Den := do
  let g ← f
  let z := g.mask.headD false
  -- The reader skips erased operands. Their graph is never consulted.
  let arg ← a <|> if z then some (fun _ => False) else none
  return ⟨g.mask.drop 1, fun v => ∃ b σ x,
    g.yields (.closure z b σ) ∧ (if z then x = .erasedTypeOrProp else arg x) ∧
    succeeds (x :: σ) b v⟩

theorem succeeds_app (ρ : List CicVal) (z : Bool) (f a : Term) (v : CicVal) :
    succeeds ρ (.app z f a) v ↔ ∃ b σ x,
      succeeds ρ f (.closure z b σ) ∧
      (if z then x = .erasedTypeOrProp else succeeds ρ a x) ∧
      succeeds (x :: σ) b v := by
  constructor
  · rintro ⟨_ | k, h⟩
    · contradiction
    obtain ⟨b,σ,x,hf,hx,hb⟩ := app_inv h
    refine ⟨b,σ,x,⟨k,hf⟩,?_,⟨k,hb⟩⟩
    cases z
    · exact ⟨k,hx⟩
    · exact (Option.some.inj hx).symm
  · rintro ⟨b,σ,x,⟨i,hf⟩,hx,⟨j,hb⟩⟩
    cases z with
    | true =>
      change x = .erasedTypeOrProp at hx
      subst x
      refine ⟨max i j + 1, ?_⟩
      rw [reduce]
      simp [reduce_mono hf (Nat.le_max_left i j), reduce_mono hb (Nat.le_max_right i j)]
    | false =>
      obtain ⟨k,ha⟩ : succeeds ρ a x := hx
      let n := max (max i j) k
      have hi : i ≤ n := by unfold n; omega
      have hj : j ≤ n := by unfold n; omega
      have hk : k ≤ n := by unfold n; omega
      refine ⟨n+1, ?_⟩
      rw [reduce]
      simp [reduce_mono hf hi, reduce_mono ha hk, reduce_mono hb hj]

theorem denote_app (E : KEnv) (ρ : List CicVal) (f a : KExpr) :
    denote E ρ (.app f a) = call (denote E ρ f) (observe (denote E ρ a)) := by
  unfold denote decode
  rw [readExpr]
  cases readExpr E (resolveBase E) none [] f with
  | error => rfl
  | ok fn =>
    cases hz : fn.mask.headD false with
    | false =>
      cases readExpr E (resolveBase E) none [] a with
      | error =>
        simp at hz
        simp [call,observe,meaning,hz,Except.bind,Bind.bind,Except.toOption]
        rfl
      | ok arg =>
        simp only [Except.bind,Bind.bind,hz,Bool.false_eq_true,ite_false]
        apply congrArg some
        apply congrArg (Meaning.mk (fn.mask.drop 1))
        exact funext fun v => propext (succeeds_app ρ _ _ _ v)
    | true =>
      simp at hz
      cases readExpr E (resolveBase E) none [] a <;>
        simp [call,observe,meaning,hz,Except.bind,Bind.bind,Except.toOption,Source.call,
          Pure.pure,Except.pure,funext_iff,succeeds_app]

/-- Interpret templates in an arbitrary valuation of semantic slots.
No compiler functions, syntax substitution or matcher in the law. -/
def Pat.eval (E : KEnv) (ρ : List CicVal) (ls : Levels) (σ : Nat → Den) : Pat → Den
  | .slot i => σ i
  | .atom a => denote E ρ (a.instLevels ls)
  | .closed a => denote E ρ a
  | .app f x => call (f.eval E ρ ls σ) (observe (x.eval E ρ ls σ))

theorem inst_eval (E : KEnv) (ρ : List CicVal) (ls : Levels) (σ : Nat → KExpr) (t : Pat) :
    denote E ρ (t.inst ls σ) = t.eval E ρ ls (fun i => denote E ρ (σ i)) := by
  induction t with
  | slot | atom | closed => rfl
  | app _ _ ihf iha => rw [Pat.inst, denote_app, ihf, iha, Pat.eval]

/-- The operator law needed in this particular computational model.
A kernel theorem alone does not imply it. Unsupported arguments may
fail and this evaluator is strict. Like a library implementation law,
this is a proof obligation once per schema, never a test on pass output. -/
def Models (E : KEnv) (t : Templates) : Prop :=
  ∀ ρ ls σ, observe (t.lhs.eval E ρ ls σ) = observe (t.rhs.eval E ρ ls σ)

def Same (E : KEnv) (a b : KExpr) : Prop :=
  ∀ ρ, observe (denote E ρ a) = observe (denote E ρ b)

theorem Same.results {a b : KExpr} (h : Same env a b) (ρ : List CicVal) (v : CicVal) :
    (∃ k, evalCic k env ρ a = some v) ↔ (∃ k, evalCic k env ρ b = some v) := by
  specialize h ρ
  unfold observe denote at h
  unfold evalCic
  cases ha : decode env a <;> cases hb : decode env b <;>
    simp [ha,hb,meaning,Except.toOption] at h ⊢
  exact Iff.of_eq (congrFun h v)

theorem apply_same {p : RulePhase} {r : VerifiedExprRule env} {e out : KExpr}
    (law : Models env r.templates) (fire : applyVerifiedRule p r e = .ok out) :
    Same env e out := by
  unfold applyVerifiedRule at fire
  cases h : matchRule p r e with
  | error => rw [h] at fire; contradiction
  | ok s =>
    rw [h] at fire
    cases fire
    intro ρ
    obtain ⟨s,hs⟩ := s
    subst e
    simp only [inst_eval]
    exact law _ _ _

end VerifiedRules

theorem applyVerifiedRule_sound {p : RulePhase} {r : VerifiedExprRule env} {e out : KExpr}
    (law : Models env r.templates) (fire : applyVerifiedRule p r e = .ok out)
    (ρ : List CicVal) (v : CicVal) :
    (∃ k, evalCic k env ρ e = some v) ↔ (∃ k, evalCic k env ρ out = some v) :=
  (apply_same law fire).results ρ v

namespace VerifiedRules

structure Event where
  rule : Directive
  phase : RulePhase
  miss : Option Miss
  deriving Repr

structure Result where
  expr : KExpr
  events : List Event := []

def recordAt (trace : Bool) (r : Directive) (p : RulePhase) (why : Option Miss)
    (result : Result) : Result :=
  if trace then { result with events := ⟨r,p,why⟩ :: result.events } else result

/-- Ordered choice at one site. No rewrite iteration on generated terms:
even symmetric user equations have a finite, deterministic schedule. -/
def choose (trace : Bool) (p : RulePhase) (e : KExpr) :
    List (VerifiedExprRule env) → Result
  | [] => ⟨e,[]⟩
  | r::rs =>
    match applyVerifiedRule p r e with
    | .ok out => recordAt trace r.directive p none ⟨out,[]⟩
    | .error m => recordAt trace r.directive p (some m) (choose trace p e rs)

/-- Visit arguments inside out, rewriting complete spines only. Rewriting
partial heads could change which successive arguments the decoder erases.
A lambda boundary starts a different frame. The frontend opens the
entry's leading binders before handing us its computational body. -/
def visit (trace : Bool) (p : RulePhase) (rs : List (VerifiedExprRule env))
    (asFn : Bool) (e : KExpr) : Result :=
  let inner := match e with
    | .app f a =>
      let fn := visit trace p rs true f
      let arg := visit trace p rs false a
      Result.mk (.app fn.expr arg.expr) (fn.events ++ arg.events)
    | _ => ⟨e,[]⟩
  if asFn then inner else
    let root := choose trace p inner.expr rs
    ⟨root.expr, inner.events ++ root.events⟩

def sweep (trace : Bool) (p : RulePhase) (rs : List (VerifiedExprRule env))
    (input : Result) : Result :=
  if rs.isEmpty then input else
    let out := visit trace p rs false input.expr
    ⟨out.expr, input.events ++ out.events⟩

structure Program (E : KEnv) where
  rules : List (VerifiedExprRule E)
  ordered : checkSchedule rules = .ok ()

def program (rs : List (VerifiedExprRule env)) : Except Refusal (Program env) :=
  match h : checkSchedule rs with
  | .ok () => .ok ⟨rs,h⟩
  | .error m => .error m

def Program.valid (prg : Program env) : Prop :=
  ∀ r ∈ prg.rules, Models env r.templates

def phase (trace : Bool) (prg : Program env) (p : RulePhase) (input : Result) : Result :=
  let eqs := prg.rules.filter fun r => !r.directive.unfoldDef && active r.directive p
  let defs := prg.rules.filter fun r => r.directive.unfoldDef && active r.directive p
  sweep trace p defs (sweep trace p eqs input)

end VerifiedRules

def runPhasedRules (prg : Program env) (e : KExpr) (trace := false) : Result :=
  phase trace prg .final (phase trace prg .inlineDefs (phase trace prg .high ⟨e,[]⟩))

namespace VerifiedRules

theorem choose_same (trace : Bool) (p : RulePhase) (e : KExpr)
    (rs : List (VerifiedExprRule env)) (laws : ∀ r ∈ rs, Models env r.templates) :
    Same env e (choose trace p e rs).expr := by
  induction rs with
  | nil => intro; rfl
  | cons r rs ih =>
    rw [choose]
    split
    next out h =>
      have same := apply_same (laws r (.head _)) h
      cases trace <;> exact same
    next m h =>
      have same := ih (fun a ha => laws a (.tail _ ha))
      cases trace <;> exact same

def Respects (E : KEnv) (fn : Bool) (a b : KExpr) : Prop :=
  if fn then ∀ ρ, denote E ρ a = denote E ρ b else Same E a b

theorem visit_same (trace : Bool) (p : RulePhase) (rs : List (VerifiedExprRule env))
    (laws : ∀ r ∈ rs, Models env r.templates) (fn : Bool) (e : KExpr) :
    Respects env fn e (visit trace p rs fn e).expr := by
  induction e generalizing fn with
  | app f a ihf iha =>
    have hf : ∀ ρ, denote env ρ f = denote env ρ (visit trace p rs true f).expr := ihf true
    have ha : Same env a (visit trace p rs false a).expr := iha false
    have eq : ∀ ρ, denote env ρ (.app f a) =
        denote env ρ (.app (visit trace p rs true f).expr (visit trace p rs false a).expr) := by
      intro ρ
      rw [denote_app, denote_app, hf ρ, ha ρ]
    cases fn with
    | true => exact eq
    | false =>
      change Same env _ _
      intro ρ
      rw [eq ρ]
      exact choose_same trace p _ rs laws ρ
  | _ =>
    cases fn
    · exact choose_same trace p _ rs laws
    · change ∀ ρ, _ = _
      intro; rfl

theorem sweep_same (trace : Bool) (p : RulePhase) (rs : List (VerifiedExprRule env))
    (laws : ∀ r ∈ rs, Models env r.templates) (i : Result) :
    Same env i.expr (sweep trace p rs i).expr := by
  unfold sweep
  split
  · intro; rfl
  · exact visit_same trace p rs laws false i.expr

theorem phase_same (trace : Bool) (prg : Program env) (h : prg.valid)
    (p : RulePhase) (i : Result) : Same env i.expr (phase trace prg p i).expr := by
  have ok (f : VerifiedExprRule env → Bool) (j : Result) :=
    sweep_same trace p (prg.rules.filter f) (fun r hr => h r (List.mem_filter.mp hr).1) j
  intro ρ
  exact (ok (fun r => !r.directive.unfoldDef && active r.directive p) i ρ).trans
    (ok (fun r => r.directive.unfoldDef && active r.directive p) _ ρ)

end VerifiedRules

theorem runPhasedRules_sound (prg : Program env) (h : prg.valid) (e : KExpr)
    (trace : Bool) (ρ : List CicVal) (v : CicVal) :
    (∃ k, evalCic k env ρ e = some v) ↔
    (∃ k, evalCic k env ρ (runPhasedRules prg e trace).expr = some v) := by
  apply Same.results
  intro σ
  exact (phase_same trace prg h .high ⟨e,[]⟩ σ).trans
    ((phase_same trace prg h .inlineDefs _ σ).trans (phase_same trace prg h .final _ σ))

end Sinter.Hints
