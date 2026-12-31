/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.SinterDecide
import Sinter.Refine.InternTable
import Sinter.Frontend.ConePrune

/-!
A second lowering for large, mostly dormant decisions. Preserve argument
positions (including proof slots), constructor identity and the kernel's
actual iota rules. Generate native code only when a declaration is demanded.
No operational body, native symbol, or answer is part of this interface.
-/
set_option autoImplicit false
namespace Sinter.Frontend.DecisionGraph
open Sinter.Cert

-- Compact kernel exports retain the position of every argument, even
-- when its type and value have already been erased by the sender.
inductive Term where
  | bound (i : Nat)
  | global (i : Nat)
  | lit (n : Nat)
  | app (fn : Term) (args : Array Term)
  | lam (arity : Nat) (body : Term)
  | bind (value body : Term)
  | proj (i : Nat) (obj : Term)
  | erased
  | str (s : String)
  deriving Inhabited, BEq, Hashable

structure Row where
  id : Nat
  name : String
  arity : Nat := 0
  params : Nat := 0
  induct : Nat := 0
  body : Term := .erased
  rules : Array (Nat × Term) := #[]
  -- 0 definition or type, 1 constructor, 2 recursor, 3 intrinsic,
  -- 4 inductive whose result universe is identically Prop.
  kind : Nat := 0
  deriving Inhabited

private def propFamily : KExpr → Bool
  | .forallE _ _ body => propFamily body
  | .sort u => u.isAlwaysZero
  | _ => false

private def graphOnly : List KName :=
  [.mkSimple "panic", .mkSimple "panicCore", .mkSimple "panicWithPos",
   .mkSimple "panicWithPosWithDecl", .mkSimple "lcUnreachable", ConePure.platformBits]

private def intrinsics : List KName :=
  [KName.mkStr2 "Nat" "shiftLeft", .mkStr2 "Nat" "shiftRight", .mkStr2 "Nat" "land",
   .mkStr2 "Nat" "lor", .mkStr2 "Nat" "xor", .mkStr2 "Nat" "mod", .mkStr2 "Nat" "div",
   ConePure.internalAppend] ++ graphOnly

def forbidden (n : KName) : Bool :=
  let s := n.toString
  s.startsWith "IO." || s.startsWith "BaseIO." || s.startsWith "ST." ||
    s.startsWith "Sinter.Builtins." || s.startsWith "Sinter.Domain." ||
    s == "Sinter.Effect.perform" || s == "Sinter.promoteShared"

private def resolve (t : InternTable) (n : KName) : Except String Nat := do
  let some i := t.find? n | throw s!"unresolved {n}"
  return i.toNat

private abbrev Headers := Std.HashMap KName ConePrune.Header

private def lower (t : InternTable) (hs : Headers) : Nat → KExpr → Except String Term
  | 0, _ => .error "graph depth"
  | k+1, e => do
    match e with
    | .bvar i => return .bound i
    | .const n _ => return .global (← resolve t n)
    | .lit (.natVal n) => return .lit n
    | .app .. =>
      let (fn,args) := e.getAppFnArgs
      -- An absent telescope (compact format) has no slots to prune.
      -- Unknown domains stay live. Keep de Bruijn indices unchanged.
      let mask := match fn with
        | .const n _ => hs[n]?
        | _ => none
      let mut xs := #[]
      for a in args do
        if mask.any (fun h => h.argument xs.size == .erased) then
          xs := xs.push Term.erased
        else xs := xs.push (← lower t hs k a)
      return .app (← lower t hs k fn) xs
    | .lam _ _ b =>
      let mut count := 1
      let mut body := b
      for _ in [:k] do
        let .lam _ _ b' := body | break
        body := b'
        count := count + 1
      return .lam count (← lower t hs k body)
    | .letE _ _ v b => return .bind (← lower t hs k v) (← lower t hs k b)
    | .proj _ i obj => return .proj i (← lower t hs k obj)
    | .sort .. | .forallE .. => return .erased
    | .lit (.strVal s) => return .str s
    | .fvar _ => throw "free variable"

private def recRow (t : InternTable) (hs : Headers) (r : KRecVal) : Except String Row := do
  let pre := r.numParams + r.numMotives + r.numMinors
  let rules ← r.rules.toArray.mapM fun q => do
    return (← resolve t q.ctor, ← lower t hs 4096 q.rhs)
  return {id := ← resolve t r.name, name := r.name.toString, kind := 2,
          arity := pre + r.numIndices + 1, params := pre, rules}

/-- Check the entire new slab, including types and recursor rules. Previously
    admitted rows are immutable and closed. Unlike a standalone KEnv this
    protocol has neither directives nor theorem bodies. Reuse the same
    per-declaration purity check without repeated linear environment walks. -/
private def checkConePureDelta (t : InternTable) (ds : List KDecl) : Except String Unit := do
  for d in ds do
    let n::_ := CicErasureSim.declaredNames d | throw "empty block"
    let .ok refs := ConePure.edges ⟨[d],[]⟩ n | throw s!"impure declaration {n}"
    for dep in refs do
      unless t.contains dep do throw s!"unadmitted {dep}"

-- Primitive selection uses the dotted spelling of an admitted name.
private def validName : KName → Bool
  | .anonymous => true
  | .num p _ => validName p
  | .str p s => !s.contains '.' && !s.contains (Char.ofNat 0) && validName p

def prepare (old : InternTable) (delta : List KDecl) (body : KExpr) :
    Except String (InternTable × Array Row × Term) := do
  let mut t := old
  let mut rows := #[]
  if old.names.isEmpty then
    for n in intrinsics do
      let (id,t') := t.intern n
      t := t'
      rows := rows.push ({id := id.toNat, name := n.toString, kind := 3} : Row)
  let mut hs : Headers := {}
  for d in delta do
    match d with
    | .defn n _ ty .. => hs := hs.insert n (ConePrune.header ty)
    | .indBlock _ cs _ =>
      for c in cs do hs := hs.insert c.name (ConePrune.header c.type true)
    | _ => pure ()
    for n in CicErasureSim.declaredNames d do
      if !validName n || forbidden n || t.contains n || n == .mkSimple "_sinterKernelGoal" ||
          n == .mkSimple "_sinterKernelGraph" ||
          n == .mkStr2 "Classical" "choice" then
        throw s!"ineligible {n}"
      t := (t.intern n).2
  if t.names.size > 65535 then throw "too many decision declarations"
  unless CicErasureSim.wellScoped [] 0 body do throw "open root"
  for n in ConePure.refs body do
    unless t.contains n do throw s!"unadmitted root dependency {n}"
  checkConePureDelta t delta
  for d in delta do
    match d with
    | .defn n _ _ v none =>
      rows := rows.push {id := ← resolve t n, name := n.toString, body := ← lower t hs 4096 v}
    | .indBlock ts cs rs =>
      for i in ts do
        rows := rows.push {id := ← resolve t i.name, name := i.name.toString, kind := if propFamily i.type then 4 else 0}
      for c in cs do
        rows := rows.push {id := ← resolve t c.name, name := c.name.toString, kind := 1,
                             arity := c.numParams + c.numFields, params := c.numParams,
                             induct := ← resolve t c.induct}
      for r in rs do rows := rows.push (← recRow t hs r)
    | .auxRec r => rows := rows.push (← recRow t hs r)
    | .quotDecl n _ _ _ => rows := rows.push {id := ← resolve t n, name := n.toString, kind := 3}
    | _ => throw "unexpected declaration in computational graph"
  return (t,rows,← lower t hs 4096 body)

def useGraph (delta : List KDecl) (body : KExpr) : Bool :=
    (body :: delta.filterMap (fun | .defn _ _ _ v _ => some v | _ => none)).any fun e =>
      (ConePure.refs e).any fun n => graphOnly.contains n

end Sinter.Frontend.DecisionGraph
