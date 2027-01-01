/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.SinterDecide
import Sinter.Refine.InternTable
import Sinter.Jit.OpenResume
import Sinter.Jit.OpenSpine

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

private def resultLevel? : KExpr → Option KLevel
  | .forallE _ _ body => resultLevel? body
  | .sort u => some u
  | _ => none

/-- A constructor separates data only at a definitely positive universe.
All level operations are monotone, so assigning zero gives a lower bound. -/
private def dataHead? (env : KEnv) (c : KName) (us : List KLevel) (args : List KExpr) :
    Option KName := do
  let ctor ← env.findCtor? c
  guard (args.length == ctor.numParams + ctor.numFields)
  let family ← env.findIndType? ctor.induct
  guard (us.length == family.levelParams.length && family.ctors[ctor.cidx]? == some c)
  let u ← resultLevel? family.type
  guard ((u.substParams (family.levelParams.zip us)).eval (fun _ => 0) > 0)
  return ctor.induct

private def disjoint (env : KEnv) : NbeVal → NbeVal → Bool
  | .inl (.nat x), .inl (.nat y) => x != y
  | .inl (.scalar x), .inl (.scalar y) => x != y
  | .inl (.ctor _ c us xs), .inl (.ctor _ d vs ys) =>
    c != d && (dataHead? env c us xs).any fun f => dataHead? env d vs ys == some f
  | _, _ => false

private structure Prior (env : KEnv) extends OpenNbe.Solved env where
  memo : Option (OpenNbe.NatPrefix.Memo env)

-- Reuse exact pairs first. If another argument asks a different question
-- of the same named prefix, keep one preparation local to this spine.
private structure Compared (env : KEnv) (lhs rhs : KExpr) where
  down : CicDefEq env lhs rhs
  last : Option (Prior env)

-- Compare suspended arguments only after establishing congruence of their
-- heads. Carry a solved pair outward only when another argument can use it.
private def congruent? {env : KEnv} (fuel : Nat) (depth : Nat) (lhs rhs : KExpr)
    (share : Bool := false) : Option (Compared env lhs rhs) :=
  if h : lhs = rhs then some ⟨h ▸ .refl, none⟩ else
  match depth, lhs, rhs with
  | k+1, .proj s i x, .proj t j y => do
    if hs : s = t then
      if hi : i = j then
        let inner ← congruent? (env := env) fuel k x y share
        return ⟨by subst t; subst j; exact (Frame.proj s i).congr inner.down, inner.last⟩
    none
  | k+1, .app f x, .app g y => do
    let hf ← congruent? (env := env) fuel k f g true
    if h : x = y then return ⟨by subst y; exact (Frame.app x).congr hf.down, hf.last⟩
    if let some arg := hf.last.bind (·.replay? x y) then
      return ⟨.app hf.down arg.down, hf.last⟩
    if let some arg := OpenNbe.Spine.prove? env fuel x y then
      let last : Option (Prior env) :=
        if share then some ⟨⟨x,y,arg.down⟩,hf.last.bind (·.memo)⟩ else none
      return ⟨.app hf.down arg.down, last⟩
    let (a,m) := OpenNbe.evalWithMemo env fuel share (hf.last.bind (·.memo)) x
    let (b,m) := OpenNbe.evalWithMemo env fuel share m y
    let h ← congruent? (env := env) fuel k (reifyNbe a.val) (reifyNbe b.val) false
    let arg : CicDefEq env x y := .trans a.sound (.trans h.down (.symm b.sound))
    return ⟨.app hf.down arg, if share then some ⟨⟨x, y, arg⟩,m⟩ else none⟩
  | _, _, _ => none

/-- A positive answer requires a source conversion, either directly or
through readbacks. An inconclusive segment comparison falls through to
ordinary evaluation. Distinct neutrals remain undecided. -/
def compareValues (env : KEnv) (fuel : Nat) (lhs rhs : KExpr) : Option Bool :=
  if (OpenNbe.Spine.prove? env fuel lhs rhs).isSome then some true else
  let a := openNbe env fuel lhs
  let b := openNbe env fuel rhs
  if (congruent? (env := env) fuel (min fuel 1024) (reifyNbe a) (reifyNbe b)).isSome then some true
  else if disjoint env a b then some false
  else none

theorem compareValues_sound (env : KEnv) (fuel : Nat) (lhs rhs : KExpr)
    (h : compareValues env fuel lhs rhs = some true) : CicDefEq env lhs rhs := by
  unfold compareValues at h
  split at h
  · obtain ⟨p, _⟩ := Option.isSome_iff_exists.mp ‹_›
    exact p.down
  dsimp only at h
  split at h
  · obtain ⟨p, _⟩ := Option.isSome_iff_exists.mp ‹_›
    exact .trans (openNbe_defEq_sound env fuel lhs)
      (.trans p.down (.symm (openNbe_defEq_sound env fuel rhs)))
  · split at h <;> contradiction

end Sinter.Jit.OpenDecision
