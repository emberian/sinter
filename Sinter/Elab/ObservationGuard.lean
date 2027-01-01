-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector

/-!
# Observations of a bounded family

A caller can determine an entire callback by a single residue. For
example `fun i => (i+x)%7` is independent of all but `x%7`. Move that
observation outside the lambda by a proved rewrite. Evaluate the actual
source on each joint case and cover the results by affine runs and a
bounded decision tree. Kernel conversion at each leaf checks even rows
that suggested neither an endpoint nor a slope.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationGuard
open Lean Meta ObservationSelector Sinter.Core.Observation.Selector

private def mod? (e : Expr) : Bool :=
  e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``Nat.mod 2

private def arithmetic (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 ||
  e.isAppOfArity ``Nat.add 2 || e.isAppOfArity ``Nat.mul 2

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    (d.value.find? mod?).isSome

private structure Axis where
  term : Expr
  param : Expr
  size : Nat

/-- Expose an input under addition or multiplication. Only the proof
    obtained by simplifying the resulting callback may justify this. -/
private def expose (body : Expr) : MetaM (Expr × Expr × Array Axis) := do
  let oc ← IO.mkRef (#[] : Array Expr)
  let count ← IO.mkRef 0
  body.forEach fun e => do
    count.modify (·+1)
    if (← count.get) > 2048 then throwError "guard source exceeds 2048 subexpressions"
    if mod? e && !e.appArg!.hasLooseBVars then oc.modify (·.push e)
  if (← oc.get).size > 12 then throwError "too many modular positions"
  let mut hidden := #[]
  let mut bindings := #[]
  let mut axes : Array Axis := #[]
  for t in ← oc.get do
    let some width ← getNatValue? t.appArg! | continue
    if width < 2 || width > 128 then continue
    let a := t.appFn!.appArg!
    let x := if arithmetic a then
        if a.appArg!.isFVar then a.appArg! else a.appFn!.appArg!
      else a
    if !x.isFVar then continue
    unless (← inferType x).isConstOf ``Nat do continue
    let key := mkApp2 t.appFn!.appFn! x t.appArg!
    if key.hasLooseBVars then continue
    unless (← isDefEq key (mkApp2 (mkConst ``Nat.mod) x (mkNatLit width))) do
      continue
    if !axes.any (fun k => k.term == key) then axes := axes.push ⟨key,x,width⟩
    if a != x then
      hidden := hidden.push key
      -- This is a subterm under binders. Substitution that first
      -- abstracts the free parameter could capture the nearby index.
      let rhs := mkApp2 t.appFn!.appFn! (a.replace fun t => if t == x then some key else none) t.appArg!
      bindings := bindings.push (t,rhs)
  if axes.isEmpty || axes.size > 5 then throwError "unsupported guard family"
  let mut cur := body
  let mut pf ← mkEqRefl body
  unless bindings.isEmpty do
    cur := body.replace fun t => (bindings.find? (·.1 == t)).map Prod.snd
    let mut laws : SimpTheorems := {}
    for n in [``Nat.mod_add_mod,``Nat.add_mod_mod,``Nat.mod_mul_mod,``Nat.mul_mod_mod] do
      laws ← laws.addConst n
    let ctx ← Simp.mkContext (config := {maxSteps := 2000})
      (simpTheorems := #[laws]) (congrTheorems := ← getSimpCongrTheorems)
    let (r,_) ← Meta.simp cur ctx
    unless ← isDefEq r.expr body do throwError "guard did not preserve the original callback"
    pf ← mkEqSymm (← r.getProof)
  let mut chosen := #[]
  let mut n := 1
  axes := axes.qsort (·.size > ·.size)
  for k in axes do
    let some b := axes.find? (fun a => k.param == a.param && k.size < a.size && a.size % k.size == 0)
      | do
        n := n*k.size
        if n > 128 then throwError "guard family exceeds 128 cases"
        chosen := chosen.push k
        continue
    let m := mkNatLit k.size
    let big := mkNatLit b.size
    let dvd := mkApp3 (mkConst ``Nat.dvd_of_mod_eq_zero) m big (← mkEqRefl (mkNatLit 0))
    let eq := mkApp4 (mkConst ``Nat.mod_mod_of_dvd) m big k.param dvd
    let use := fun v => cur.replace fun t => if t == k.term then some v else none
    let ctx ← withLocalDeclD `slot (mkConst ``Nat) fun i => mkLambdaFVars #[i] (use i)
    pf ← mkEqTrans pf (← mkCongrArg ctx (← mkEqSymm eq))
    cur := use (mkApp2 (mkConst ``Nat.mod) b.term m)
  -- Specialize a captured guard first. Often it determines whether
  -- the enclosing computation even observes the remaining arguments.
  let priority := fun (k : Axis) => (if hidden.contains k.term then 0 else 128) + k.size
  return (cur,pf,chosen.qsort (fun a b => priority a < priority b))

private structure Run where
  start : Nat
  value : Expr
  deriving Inhabited

private def offset (x : Expr) (n : Nat) : Expr :=
  if n == 0 then x else mkApp2 (mkConst ``Nat.add) x (mkNatLit n)

/-- Fit a counter with an optional wrap. Values used to infer a
    modulus are only a proposal. Each row must agree, and the
    dependent proof checks the selected expression independently. -/
private def counter? (x : Expr) (ys : Array Nat) : Option Expr := do
  guard (ys.size >= 4 && ys[1]! > ys[0]!)
  let a := ys[0]!
  let step := ys[1]!-a
  let aff := offset (if step == 1 then x else mkApp2 (mkConst ``Nat.mul) x (mkNatLit step)) a
  for i in [:ys.size] do
    let raw := i*step+a
    if raw != ys[i]! then
      let modulus := raw-ys[i]!
      guard (modulus != 0)
      for k in [:ys.size] do
        guard ((k*step+a)%modulus == ys[k]!)
      return mkApp2 (mkConst ``Nat.mod) aff (mkNatLit modulus)
  return aff

private def runs (x : Expr) (values : Array Expr) (limit : Nat := 24) : MetaM (Array Run) := do
  let mut groups := #[]
  let mut i := 0
  for _ in [:values.size] do
    if i >= values.size then break
    let mut j := i+1
    while j < values.size && values[j]! == values[i]! do j := j+1
    if j == i+1 && i+2 < values.size then
      if let some a ← getNatValue? values[i]! then
        if let some b ← getNatValue? values[i+1]! then
          if b != a then
            let step := if b > a then b-a else a-b
            while j < values.size do
              let q := step*(j-i)
              let expected := if b > a then a+q else a-q
              if (← getNatValue? values[j]!) != some expected then break
              j := j+1
            if j >= i+3 then
              let scale := fun v =>
                if step == 1 then v else mkApp2 (mkConst ``Nat.mul) v (mkNatLit step)
              let val := if b < a then
                  mkApp2 (mkConst ``Nat.sub) (mkNatLit (a+i*step)) (scale x)
                else if i*step <= a then offset (scale x) (a-i*step)
                else offset (scale (mkApp2 (mkConst ``Nat.sub) x (mkNatLit i))) a
              groups := groups.push (Run.mk i val)
              i := j
              continue
            j := i+1
    groups := groups.push (Run.mk i values[i]!)
    i := j
  if groups.size > limit then throwError "irregular table"
  return groups

private def tree (x : Expr) (rows : Array Run) (lo hi : Nat) : Nat → MetaM Expr
  | 0 => throwError "guard tree exceeds limit"
  | d+1 => do
    if hi <= lo+1 then return rows[lo]!.value
    let mid := (lo+hi)/2
    -- Use the standard Nat ordering even inside an environment with a
    -- shadowing local ordering instance.
    let j := mkNatLit rows[mid]!.start
    let nat := mkConst ``Nat
    let p := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) x j
    let dec := mkApp2 (mkConst ``Nat.decLt) x j
    return mkApp5 (mkConst ``ite [1]) nat p dec (← tree x rows lo mid d) (← tree x rows mid hi d)

/-- Recognize interleaved columns that either return a constant or
    forward the selector with a fixed offset. This can avoid an
    entire axis of tests without assuming unobserved cases. -/
private def columns? (x : Expr) (ys : Array Nat) : Option (Nat × Array Expr) := do
  for d in [2:17] do
    if ys.size < 3*d || ys.size % d != 0 then continue
    let mut cells := #[]
    for i in [:d] do
      let mut same := true
      let mut shifted := decide (ys[i]! >= i)
      for j in [:ys.size/d] do
        let k := i+j*d
        if ys[k]! != ys[i]! then same := false
        if ys[k]! != ys[i]! + j*d then shifted := false
      if !same && !shifted then break
      cells := cells.push (if same then mkNatLit ys[i]! else offset x (ys[i]!-i))
    if cells.size == d then return (d,cells)
  none

def dispatch (x : Expr) (values : Array Expr) (limit : Nat := 24) : MetaM Expr := do
  let ys ← values.filterMapM getNatValue?
  if values.size >= 16 && ys.size == values.size then
    if let some v := counter? x ys then return v
    if let some (d,cells) := columns? x ys then
      return ← withLocalDeclD `col (mkConst ``Nat) fun col => do
        let rows ← runs col cells
        let out ← tree col rows 0 rows.size 6
        if !out.containsFVar col.fvarId! then return out
        return Expr.letE `column (mkConst ``Nat) (mkApp2 (mkConst ``Nat.mod) x (mkNatLit d)) (out.abstract #[col]) false
  let rows ← runs x values limit
  tree x rows 0 rows.size (if limit > 24 then 8 else 6)

private def split (body : Expr) : List Axis → MetaM (Expr × Expr)
  | [] => literal body
  | k::ks => withLocalDeclD `residue (mkConst ``Nat) fun x => do
    let gen := body.replace fun t => if t == k.term then some x else none
    let mut values := #[]
    let mut pf := mkConst ``True.intro
    for i in [:k.size] do
      let (v,h) ← split (gen.replaceFVar x (mkNatLit i)) ks
      values := values.push v
      pf ← mkAppM ``And.intro #[pf,h]
    let out ← dispatch x values
    let src ← mkLambdaFVars #[x] gen
    let dst ← mkLambdaFVars #[x] out
    let proof := mkAppN (mkConst ``onMod) #[src,dst,mkNatLit (k.size-1),k.param,pf]
    let value := if !out.containsFVar x.fvarId! then out else
      Expr.letE `residue (mkConst ``Nat) k.term (out.abstract #[x]) false
    return (value,proof)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := bounded do
  unless candidate (← getEnv) d && d.safety == .safe do throwError "expected a safe Nat client"
  forallTelescope d.type fun xs _ => do
    if xs.size > 16 then throwError "too many guard parameters"
    let body ← zetaReduce (mkAppN d.value xs).headBeta
    let (exposed,eq,axes) ← expose body
    let (v,h) ← split exposed axes.toList
    let mut pf ← mkEqTrans eq h
    for x in xs.reverse do pf ← mkFunExt (← mkLambdaFVars #[x] pf)
    let value ← mkLambdaFVars xs v
    if value == d.value || value == (← mkLambdaFVars xs body) then
      throwError "unchanged guard"
    -- Reject unsupported residuals before they can reach callers of
    -- this strategy. Publication checks the closed equality again.
    if value.hasFVar || value.hasMVar || value.hasLooseBVars ||
        pf.hasFVar || pf.hasMVar || pf.hasLooseBVars then
      throwError "guard plan is not closed"
    return (value,pf)

def strategy : ObservationSynthesis.Strategy := ⟨"_guard",candidate,plan⟩
end Sinter.Elab.ObservationGuard
