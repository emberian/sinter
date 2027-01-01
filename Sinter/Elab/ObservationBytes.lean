-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationGuard
import Sinter.Elab.ObservationDigits

/-!
# Fold closed spines over symbolic values

The shape of a short serialized list can be known before its payloads.
Unroll a scalar fold through exposed constructors. A conditional producer
may choose a different spine in each branch. Prove each branch separately,
preserving the producer's actual decision and consumer order.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationBytes
open Lean Meta

private theorem branch {α β : Type} (k : List α → β) (p : Prop) [d : Decidable p]
    (l r : List α) (x y : β) (hl : k l = x) (hr : k r = y) :
    k (if p then l else r) = if p then x else y := by
  rw [apply_ite k p,hl,hr]

/-- A full left-to-right traversal of the packed representation. The
    loop invariant keeps the suffix beginning at the current index. -/
private theorem fullFold (f : Nat → UInt8 → Nat) (z : Nat) (xs : ByteArray) :
    xs.foldl f z = xs.data.toList.foldl f z := by
  have step (remaining start acc : Nat) (eqn : start + remaining = xs.size) :
      ByteArray.foldlM.loop (m := Id) (fun x y => pure (f x y)) xs xs.size (Nat.le_refl _) remaining start acc =
        (xs.data.toList.drop start).foldl f acc := by
    induction remaining generalizing start acc with
    | zero =>
      have e : xs.data.toList.length = start := by simpa using eqn.symm
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq e), List.foldl_nil]
      have h : ¬start < xs.size := by rw [← eqn,Nat.add_zero]; exact Nat.lt_irrefl _
      rw [ByteArray.foldlM.loop,dite_eq_right h]
      rfl
    | succ k ih =>
      have h : start < xs.size := by
        rw [← eqn,Nat.add_succ]
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      have a : start < xs.data.toList.length := by simpa using h
      rw [List.drop_eq_getElem_cons a, List.foldl_cons, Array.getElem_toList]
      rw [ByteArray.foldlM.loop,dite_eq_left h]
      exact ih (start+1) (f acc xs[start]) (by rw [Nat.succ_add]; exact eqn)
  unfold ByteArray.foldl ByteArray.foldlM
  simp only [dite_eq_left (Nat.le_refl xs.size),Nat.sub_zero]
  simpa only [Id.run,List.drop_zero] using step xs.size 0 z (Nat.zero_add _)


/-- A consumer of a big-endian byte projection can recover exactly the
    low digits. Do not assume the original value fits in the buffer. -/
def bigEndian (k w : Nat) : ByteArray :=
  ⟨((List.range k).map fun i =>
    UInt8.ofNat ((w / 256^(k-1-i)) % 256)).toArray⟩

private def accumulate (s : Nat) (b : UInt8) := s*256 + b.toNat

theorem readBack (k w : Nat) :
    (bigEndian k w).foldl accumulate 0 = w % (256^k) := by
  rw [fullFold]
  simp only [bigEndian,List.toList_toArray]
  induction k generalizing w with
  | zero => exact (Nat.mod_one w).symm
  | succ k ih =>
    have prefixEq :
        (List.range k).map (fun i => UInt8.ofNat ((w / 256^(k+1-1-i)) % 256)) =
        (List.range k).map (fun i => UInt8.ofNat (((w/256) / 256^(k-1-i)) % 256)) := by
      apply List.map_congr_left
      intro i hi
      have h := List.mem_range.mp hi
      have e : (k-1-i).succ = k-i := by
        change k-1-i+1 = k-i
        rw [Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
      simp only [Nat.add_sub_cancel,Nat.div_div_eq_div_mul,← Nat.pow_succ',e]
    rw [List.range_succ,List.map_append,prefixEq,List.foldl_append,ih]
    have octet : (UInt8.ofNat (w%256)).toNat = w%256 := by
      change w%256%256 = w%256
      exact Nat.mod_mod _ _
    simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
      Nat.add_sub_cancel,Nat.sub_self,Nat.pow_zero,Nat.div_one,accumulate,octet]
    rw [Nat.add_comm,Nat.mul_comm _ 256,Nat.pow_succ']
    exact ObservationDigits.combine _ _ _ (by decide) (Nat.pow_pos (by decide))


/-- Eliminate serialization followed by a full big-endian read. The
    outer wrapper may hide either operation. Conversion checks both
    bodies at the symbolic input, including byte order and digit width.
    The result contains only bounded powers computed at compile time. -/
private def roundTrip (d : DefinitionVal) : MetaM (Expr × Expr) := do
  forallTelescope d.type fun xs _ => do
    let e ← zetaReduce (mkAppN d.value xs).headBeta
    unless e.isApp do throwError "no byte consumer"
    let input := e.appArg!
    let #[k,w] := input.getAppArgs | throwError "no two-input producer"
    unless (← inferType input).isConstOf ``ByteArray ||
      (← whnf (← inferType input)).isConstOf ``ByteArray do throwError "expected bytes"
    let eq := mkApp2 (mkConst ``readBack) k w
    let rhs := mkApp2 (mkConst ``Nat.mod) w (mkApp2 (mkConst ``Nat.pow) (mkNatLit 256) k)
    let leaf := fun (row : Expr) => do
      let .ok v := Kernel.whnf (← getEnv) (← getLCtx) row.appArg!.appArg! |
        throwError "unresolved digit count"
      let some width ← getNatValue? v | throwError "dynamic digit count"
      if width > 16 then throwError "byte count too wide"
      let answer := mkApp2 (mkConst ``Nat.mod) row.appFn!.appArg! (mkNatLit (256^width))
      return (answer,← mkEqRefl answer)
    let mut keys := []
    if let some t := k.find? fun a => a.isAppOfArity ``HMod.hMod 6 || a.isAppOfArity ``Nat.mod 2 then
      let some m ← getNatValue? t.appArg! | throwError "unbounded byte count"
      unless 1 < m && m ≤ 8 && t.appFn!.appArg!.isFVar do throwError "expected a small modulus"
      keys := [⟨t,t.appFn!.appArg!,m⟩]
    let (value,h) ← ObservationSelector.splitBoolWith leaf rhs keys
    let mut proof ← mkEqTrans eq h
    unless ← isDefEq (← inferType proof) (← mkEq e value) do throwError "byte round trip mismatch"
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs value,proof)

def roundTripStrategy : ObservationSynthesis.Strategy :=
  ⟨"_roundTrip",fun _ d => d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    d.value.isLambda && (d.value.find? (fun e => e.isApp && e.getAppNumArgs == 1 &&
      (e.appArg!.getAppNumArgs == 2 || e.appArg!.isBVar))).isSome,
    roundTrip⟩

private theorem viaSpine {α : Type} (k : List α → Nat) (xs ys : List α) (v : Nat)
    (h : xs = ys) (done : k ys = v) : k xs = v :=
  (congrArg k h).trans done

private def norm (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v => return v
  | .error .interrupted => throwInterruptException
  | _ => throwError "unable to normalize"

open Sinter.Core.Observation.Selector

/-- Fast paths for finite character maps use the same checked dispatch
    synthesis as modular guards. No alphabet or encoding is built in. -/
private theorem mapFin (n : Nat) (g : Fin (n+1) → Char) (f : Nat → Nat)
    (agree : Agreement (fun i => (g (Fin.ofNat (n+1) i)).toNat) f (n+1)) :
    (fun i => (g (Fin.ofNat (n+1) i)).toNat) = fun i => f (i%(n+1)) := by
  funext i
  have same : Fin.ofNat (n+1) (i % (n+1)) = Fin.ofNat (n+1) i :=
    Fin.ext (Nat.mod_mod _ _)
  have h := onMod _ _ n i agree
  simpa only [same] using h

private def alphabet? (e : Expr) : Option (Expr × Expr × Expr) := do
  guard (e.isAppOfArity ``Char.toNat 1)
  let .app f x := e.appArg! | none
  guard (!f.hasFVar && !f.hasLooseBVars && x.isAppOfArity ``Fin.ofNat 3)
  return (f,x.appFn!,x.appArg!)

private def alphabet (answer : Expr) : MetaM (Expr × Expr) := do
  let some seed := answer.find? (fun e => (alphabet? e).isSome)
    | return (answer,← mkEqRefl answer)
  let some (g,key,_) := alphabet? seed | unreachable!
  let some n ← getNatValue? key.appFn!.appArg! | throwError "open alphabet"
  if n == 0 || n > 128 then throwError "unbounded alphabet"
  let mut rows := #[]
  let mut agree := mkConst ``True.intro
  for j in [:n] do
    let t := mkApp (mkConst ``Char.toNat) (mkApp g (mkApp key (mkNatLit j)))
    let .lit (.natVal y) ← norm t | throwError "nonliteral alphabet"
    rows := rows.push (mkNatLit y)
    agree ← mkAppM ``And.intro #[agree,← mkEqRefl (mkNatLit y)]
  let f ← withLocalDeclD `digit (mkConst ``Nat) fun i => do
    mkLambdaFVars #[i] (← ObservationGuard.dispatch i rows)
  let h := mkApp4 (mkConst ``mapFin) (mkNatLit (n-1)) g f agree
  let replace := fun fn => answer.replace fun t => do
    let (o,k,x) ← alphabet? t
    guard (o == g && k == key)
    return mkApp fn x
  let ctx ← withLocalDeclD `lookup (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) fun i => do
    mkLambdaFVars #[i] (replace i)
  let lookup ← withLocalDeclD `byte (mkConst ``Nat) fun i => do
    withLetDecl `digit (mkConst ``Nat) (mkApp2 (mkConst ``Nat.mod) i (mkNatLit n)) fun x => do
      mkLambdaFVars #[i] (← mkLetFVars #[x] (mkApp f x).headBeta)
  -- Keep a single conversion function. Duplicating an entire decision
  -- tree at each application can cause exponential native expansion.
  let value ← withLetDecl `convert (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) lookup fun u => do
    mkLetFVars #[u] (replace u)
  return (value,← mkCongrArg ctx h)

private def arithmetic (e : Expr) : Bool :=
  e.getAppFn.constName?.any fun n =>
    [``HAdd.hAdd,``HMul.hMul,``HMod.hMod,``HDiv.hDiv,``HPow.hPow,
     ``Nat.add,``Nat.mul,``Nat.mod,``Nat.div,``Nat.pow,``UInt8.toNat].contains n

/-- Share repeated pieces of strict arithmetic only within one branch.
    Subexpressions of a common parent need not be counted again. -/
private def selectParts (items : Array Expr) : MetaM (List Expr) := do
  let mut parts := #[]
  let mut seen := #[]
  let mut todo := items.toList
  for _ in [:512] do
    let t::ts := todo | break
    todo := ts
    if !t.isApp || !t.hasFVar || t.hasLooseBVars then continue
    if t.isAppOf ``ite || t.isAppOf ``dite then continue
    if arithmetic t && (← inferType t).isConstOf ``Nat then
      if seen.contains t then
        unless parts.contains t do parts := parts.push t
        continue
      seen := seen.push t
    todo := t.getAppArgs.toList ++ todo
  return ((parts.qsort (·.approxDepth < ·.approxDepth)).take 24).toList

private partial def bindParts (e : Expr) : List Expr → MetaM Expr
  | [] => pure e
  | t::ts => withLetDecl `part (mkConst ``Nat) t fun x => do
    let sub := fun y : Expr => y.replace fun v => if t == v then some x else none
    mkLetFVars #[x] (← bindParts (sub e) (ts.map sub))

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    (d.value.find? (fun t => t.isAppOfArity ``List.foldl 5 || t.isAppOfArity ``ByteArray.foldl 6)).isSome

private def expose (e : Expr) : MetaM Expr := do
  let mut v := e
  for _ in [:6] do
    if v.isAppOfArity ``ite 5 then return v
    let some h ← unfoldDefinition? v | break
    v := h.headBeta
  return e

private def spine (xs : Expr) : MetaM (Array Expr) := do
  let mut items := #[]
  let mut cur := xs
  for _ in [:257] do
    match Kernel.whnf (← getEnv) (← getLCtx) cur with
    | .ok h =>
      if h.isAppOfArity ``List.nil 1 then return items
      if !h.isAppOfArity ``List.cons 3 then throwError "open spine {h.getAppFn}"
      items := items.push h.appFn!.appArg!
      cur := h.appArg!
    | .error .interrupted => throwInterruptException
    | _ => throwError "cannot expose constructor"
  throwError "long producer"

private def steps (op acc : Expr) : List Expr → MetaM Expr
  | [] => pure acc
  | x::xs => do
    let v := (mkApp2 op acc x).headBeta
    withLetDecl `next (mkConst ``Nat) v fun y => do
      mkLetFVars #[y] (← steps op y xs)

/-- The kernel only needs the shape of the accumulator body, not the
    payloads that the producer computes. Check the fold under fresh
    variables before supplying the values at this occurrence. -/
private def stage (op init α : Expr) (items : Array Expr) : MetaM (Expr × Expr) := do
  withLocalDeclsDND (items.map fun _ => (`value,α)) fun ys => do
    let body ← steps op init ys.toList
    let lhs ← mkAppM ``List.foldl #[op,init,← mkListLit α ys.toList]
    let eq ← mkEq lhs body
    let pf := mkApp2 (mkConst ``id [0]) eq (← mkEqRefl body)
    let f ← mkLambdaFVars ys body
    let pr ← mkLambdaFVars ys pf
    return ((mkAppN f items).headBeta,mkAppN pr items)

private def compile (ops : Array Expr) (budget : IO.Ref Nat) (xs : Expr) :
    Nat → MetaM (Expr × Expr)
  | 0 => throwError "deep branch"
  | fuel+1 => do
    if (← budget.get) == 0 then throwError "many branches"
    budget.modify (· - 1)
    let split ← expose xs
    if split.isAppOfArity ``ite 5 then
      let a := split.getAppArgs
      let (l,hl) ← compile ops budget a[3]! fuel
      let (r,hr) ← compile ops budget a[4]! fuel
      let answer := mkApp5 (mkConst ``ite [1]) (mkConst ``Nat) a[1]! a[2]! l r
      let k := mkAppN (mkConst ``List.foldl [0,0]) (ops.take 4)
      let proof := mkAppN (mkConst ``branch)
        #[ops[1]!,ops[0]!,k,a[1]!,a[2]!,a[3]!,a[4]!,l,r,hl,hr]
      return (answer,proof)
    let visible ← spine xs
    -- Static prefixes collapse to a literal. Map applications in a
    -- fixed header may contain a symbolic array whose size is known.
    let mut acc := ops[3]!
    let mut start := 0
    for v in visible do
      let next := (mkApp2 ops[2]! acc v).headBeta
      if next.hasFVar && !v.getAppFn.isLambda then break
      let .lit (.natVal n) ← norm next | break
      acc := mkNatLit n
      start := start+1
    let rest := visible.extract start visible.size
    if rest.size > 32 then throwError "many symbolic inputs"
    let (v,done) ← if start == 0 then stage ops[2]! acc ops[1]! rest else do
      let v ← steps ops[2]! acc rest.toList
      pure (v,← mkEqRefl v)
    let answer ← bindParts v (← selectParts rest)
    let k := mkAppN (mkConst ``List.foldl [0,0]) (ops.take 4)
    let all ← mkListLit ops[1]! visible.toList
    let pf := mkAppN (mkConst ``viaSpine) #[ops[1]!,k,xs,all,answer,← mkEqRefl all,done]
    if ops[1]!.isConstOf ``Char then
      let (v,p) ← alphabet answer
      return (v,← mkEqTrans pf p)
    return (answer,pf)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d do throwError "no fold"
  forallTelescope d.type fun xs _ => do
    unless d.safety == .safe && xs.size ≤ 8 && d.value.approxDepth ≤ 128 do
      throwError "unsupported producer"
    for x in xs do
      if (← whnf (← inferType x)).isForall then throwError "open callback"
    let body ← zetaReduce (mkAppN d.value xs).headBeta
    let (v,h) ← if body.isAppOfArity ``ByteArray.foldl 6 then do
      let a := body.getAppArgs
      unless ← isDefEq a[4]! (mkNatLit 0) do throwError "nonzero starting offset"
      unless ← isDefEq a[5]! (mkApp (mkConst ``ByteArray.size) a[3]!) do
        throwError "partial fold"
      let xs ← mkAppM ``Array.toList #[← mkAppM ``ByteArray.data #[a[3]!]]
      let ops := #[mkConst ``Nat,mkConst ``UInt8,a[1]!,a[2]!]
      let (v,h) ← compile ops (← IO.mkRef 31) xs 10
      pure (v, ← mkEqTrans (mkApp3 (mkConst ``fullFold) a[1]! a[2]! a[3]!) h)
    else do
      unless body.isAppOfArity ``List.foldl 5 do throwError "expected a terminal fold"
      let a := body.getAppArgs
      unless a[1]!.isConstOf ``UInt8 || a[1]!.isConstOf ``Char do
        throwError "expected bytes or characters"
      compile a (← IO.mkRef 31) a[4]! 10
    if v.approxDepth > 160 then throwError "residual depth limit"
    let mut proof := h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs v,proof)

def strategy : ObservationSynthesis.Strategy := ⟨"_bytes",candidate,plan⟩
end Sinter.Elab.ObservationBytes
