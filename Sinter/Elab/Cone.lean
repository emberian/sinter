/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean
import Sinter.Frontend.LeanExport

set_option autoImplicit false
namespace Sinter.Elab
open Lean Sinter.Frontend

def kernelName : Name → KName
  | .anonymous => .anonymous
  | .str p s => .str (kernelName p) s
  | .num p i => .num (kernelName p) i

namespace Cone

private def level : Level → Except String KLevel
  | .zero => pure .zero
  | .succ u => .succ <$> level u
  | .max a b => return .max (← level a) (← level b)
  | .imax a b => return .imax (← level a) (← level b)
  | .param n => pure (.param (kernelName n))
  | .mvar _ => throw "unresolved universe metavariable"

private structure Cursor where
  strict : Bool := false
  seen : NameSet := {}
  todo : List Name := []
  memo : Std.HashMap ExprStructEq KExpr := {}
  decls : List KDecl := []
  rules : List KCsimpRule := []
  deriving Inhabited

private abbrev M := StateT Cursor (Except String)

private def visit (n : Name) : M Unit :=
  modify fun s => if s.seen.contains n then s else
    { s with seen := s.seen.insert n, todo := n :: s.todo }

/-- Collect references during conversion. Memoization preserves kernel DAG
sharing, including shared subterms in proofs and generated recursor rules. -/
private def expr (e : Expr) : M KExpr := do
  if let some t := (← get).memo[ExprStructEq.mk e]? then return t
  let t ← match e with
    | .bvar i => pure (KExpr.bvar i)
    | .fvar _ | .mvar _ => throw "open expression in kernel declaration"
    | .sort u => return .sort (← level u)
    | .const n us => do
      visit n
      return .const (kernelName n) (← liftM (us.mapM level : Except String (List KLevel)))
    | .app f a => return .app (← expr f) (← expr a)
    | .lam n ty b _ => return .lam (kernelName n) (← expr ty) (← expr b)
    | .forallE n ty b _ => return .forallE (kernelName n) (← expr ty) (← expr b)
    | .letE n ty v b _ => return .letE (kernelName n) (← expr ty) (← expr v) (← expr b)
    | .lit (.natVal x) => pure (.lit (.natVal x))
    | .lit (.strVal x) => pure (.lit (.strVal x))
    | .mdata _ b => expr b
    | .proj n i b => do
      visit n
      return .proj (kernelName n) i (← expr b)
  modify fun s => { s with memo := s.memo.insert ⟨e⟩ t }
  return t

private def add (d : KDecl) : M Unit :=
  modify fun s => { s with decls := d :: s.decls }

private def recursor (r : RecursorVal) : M KRecVal := do
  r.all.forM visit
  let rules ← r.rules.mapM fun rule => do
    visit rule.ctor
    return KRecRule.mk (kernelName rule.ctor) rule.nfields (← expr rule.rhs)
  return ⟨kernelName r.name, r.levelParams.map kernelName, ← expr r.type,
    r.all.map kernelName, r.numParams, r.numIndices, r.numMotives, r.numMinors, rules, r.k⟩

/-- Group all members with their constructors. Auxiliary recursors reached
through reduction rules are also visited, once each. -/
private def inductives (env : Environment) (ind : InductiveVal) : M Unit := do
  let mut types := []
  let mut ctors := []
  for n in ind.all do
    visit n
    let some (.inductInfo i) := env.find? n | throw s!"missing inductive {n}"
    types := KIndTypeVal.mk (kernelName n) (i.levelParams.map kernelName) (← expr i.type)
      (i.all.map kernelName) (i.ctors.map kernelName) i.numParams i.numIndices i.isRec i.numNested :: types
    for c in i.ctors do
      visit c
      let some (.ctorInfo v) := env.find? c | throw s!"missing constructor {c}"
      ctors := KCtorVal.mk (kernelName c) (v.levelParams.map kernelName) (← expr v.type)
        (kernelName v.induct) v.cidx v.numParams v.numFields :: ctors
    visit (mkRecName n)
  add (.indBlock types.reverse ctors.reverse [])

private def one (env : Environment) (cs : Compiler.CSimp.State) (n : Name) : M Unit := do
  let some info := env.find? n | throw s!"missing declaration {n}"
  if (← get).strict then
    -- Recursive partial definitions appear as opaque inhabitants with a
    -- separate executable implementation. Neither entry is admissible.
    if info.isUnsafe || info.isPartial || (info matches .opaqueInfo _) then
      throw s!"opaque, partial or unsafe dependency {n}"
    if info.isAxiom && n != ``propext && n != ``Quot.sound then
      throw s!"forbidden axiom {n}"
  let k := kernelName n
  let ps := info.levelParams.map kernelName
  if let some r := cs.map.find? n then
    visit r.toDeclName
    visit r.thmName
    -- Retain proof and implementation declarations for primitive eliminators
    -- (notably Nat.rec). Sinter lowers these recursors directly, so do not
    -- install Lean's executable wrappers as replacement directives.
    unless info matches .recInfo _ do
      modify fun s => { s with rules := ⟨k,kernelName r.toDeclName,kernelName r.thmName⟩ :: s.rules }
  match info with
  | .defnInfo v =>
    if v.safety == .safe then
      let ext := if isExtern env n then some ((getExternNameFor env `c n).getD n.toString) else none
      add (.defn k ps (← expr v.type) (← expr v.value) ext)
    else
      add (.opaqueDecl k ps (← expr v.type) none)
  | .thmInfo v => add (.thm k ps (← expr v.type) (← expr v.value))
  | .opaqueInfo v =>
    if isExtern env n then
      let ext := some ((getExternNameFor env `c n).getD n.toString)
      add (.defn k ps (← expr v.type) (← expr v.value) ext)
    else if env.contains (.str n "_unsafe_rec") then
      add (.opaqueDecl k ps (← expr v.type) none)
    else
      add (.opaqueDecl k ps (← expr v.type) (some (← expr v.value)))
  | .axiomInfo v => add (.axiomDecl k ps (← expr v.type))
  | .quotInfo v => add (.quotDecl k ps (← expr v.type) (match v.kind with
    | .type => .type | .ctor => .ctor | .lift => .lift | .ind => .ind))
  | .inductInfo v =>
    if v.all.head? == some n then inductives env v
    else v.all.forM visit
  | .ctorInfo v => visit v.induct
  | .recInfo r => add (.auxRec (← recursor r))

/-- Each visit enqueues a name once. Bound the worklist by the size of
the imported and local declaration maps, failing closed on a broken edge. -/
private def drain (env : Environment) (cs : Compiler.CSimp.State) : M Unit :=
  go (env.constants.map₁.size + env.constants.map₂.toList.length + 1)
where
  go : Nat → M Unit
    | 0 => throw "declaration cone exceeds environment size"
    | k+1 => do
      let n :: todo := (← get).todo | return
      modify fun s => { s with todo }
      one env cs n
      go k

/-- Reflect the proof alone, ignoring unrelated compiler redirections. -/
def proof (env : Environment) (n : Name) : Except String KEnv := do
  let (_,s) ← (visit n *> drain env {}).run {strict := true}
  return {decls := s.decls}

/-- Include proof declarations for reachable heads to a fixed point.
This also covers heads introduced by right sides. Do not activate
compiler redirections found only in proofs. -/
private def extend (env : Environment) (roots : List (Name × Name)) : Nat → M Unit
  | 0 => pure ()
  | fuel+1 => do
    let s ← get
    let next := roots.filter fun (head,n) => s.seen.contains head && !s.seen.contains n
    if next.isEmpty then return
    next.forM fun (_,n) => visit n
    drain env {}
    extend env roots fuel

def extractWith (env : Environment) (n : Name) (roots : List (Name × Name)) :
    Except String (KEnv × Nat × NameSet) := do
  let (_,s) ← (visit n *> drain env (Compiler.CSimp.ext.getState env) *>
    extend env roots roots.length).run {}
  return (⟨s.decls,s.rules⟩,s.seen.size,s.seen)

def extract (env : Environment) (n : Name) : Except String (KEnv × Nat) := do
  let (k,count,_) ← extractWith env n []
  return (k,count)

end Cone

def extractEnvConeToKEnv (env : Lean.Environment) (n : Lean.Name) : Except String KEnv :=
  Prod.fst <$> Cone.extract env n

end Sinter.Elab
