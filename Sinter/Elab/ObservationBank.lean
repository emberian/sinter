-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationPrepared
import Sinter.Elab.ObservationSynthesis

/-!
# Share a family of run observations across an enclosing fold

A question depends on a generator class and a stopping point.
Run the generator once per class, retaining an answer at every
possible stopping point, including zero. Small batches keep the
direct scan.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationBank
open Lean Meta Sinter.Core.Observation.Prepared

private def nat := mkConst ``Nat

private theorem residueBound (x n : Nat) : x % (n+1) ≤ n :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

private theorem dispatch (source scan prepared : Nat) (cost : Nat → Nat) (lo hi debt n : Nat)
    (bounds : ∀ i, lo ≤ cost i ∧ cost i ≤ hi)
    (a : source = scan) (b : source = prepared) :
    source = if worth cost lo hi debt n then prepared else scan := by
  have ok := worth_eq cost lo hi debt n bounds
  by_cases h : debt ≤ ((List.range n).map cost).sum
  · rw [ite_eq_left (ok.mpr h), b]
  · rw [ite_eq_right (mt ok.mp h), a]

private def op? (e : Expr) (over builtin : Name) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity over 6 || e.isAppOfArity builtin 2 do return none
  let a := e.appFn!.appArg!
  let b := e.appArg!
  unless ← isDefEq e (mkApp2 (mkConst builtin) a b) do return none
  return some (a,b)

/-- Inclusive bounds. A lower bound of zero is always valid.
    An unbounded upper endpoint rejects the family. -/
private def bound (upper : Bool) : Nat → Expr → MetaM (Nat × Expr)
  | 0, _ => throwError "prefix bound depth"
  | fuel+1,e => do
    if let some k ← getNatValue? e then
      return (k,mkApp (mkConst ``Nat.le_refl) (mkNatLit k))
    if let some (a,b) ← op? e ``HAdd.hAdd ``Nat.add then
      let (l,p) ← bound upper fuel a
      let (r,q) ← bound upper fuel b
      return (l+r,← mkAppM ``Nat.add_le_add #[p,q])
    if let some (a,b) ← op? e ``HMul.hMul ``Nat.mul then
      let (l,p) ← bound upper fuel a
      let (r,q) ← bound upper fuel b
      return (l*r,← mkAppM ``Nat.mul_le_mul #[p,q])
    if !upper then return (0,mkApp (mkConst ``Nat.zero_le) e)
    if let some (a,b) ← op? e ``HMod.hMod ``Nat.mod then
      if let some (k+1) ← getNatValue? b then
        return (k,mkApp2 (mkConst ``residueBound) a (mkNatLit k))
    throwError "cannot bound all prefix lengths"

private def maxPrefix (s : ObservationPrepared.Stream) : MetaM (Nat × Expr) := do
  let (hi,h) ← bound true 6 s.n
  let some w := s.width | return (hi,h)
  let (lo+1,l) ← bound false 6 w | throwError "bucket width may vanish"
  let cap := if hi == 0 then 0 else (hi-1)/(lo+1)+1
  let pf := mkAppN (mkConst ``bucketCount_bound)
    #[s.n,w,mkNatLit hi,mkNatLit (lo+1),h,l,mkApp (mkConst ``Nat.succ_pos) (mkNatLit lo)]
  return (cap,pf)

/-- For a lower endpoint, divide the smallest length by the largest
    width, still counting the last partial bucket. A missing upper
    bound on width only prevents the long-batch shortcut. -/
private def minPrefix (s : ObservationPrepared.Stream) : MetaM (Nat × Expr) := do
  let (low,h) ← bound false 6 s.n
  let some w := s.width | return (low,h)
  let upper ← try some <$> bound true 6 w catch ex =>
    if ex.isRuntime then throw ex
    if let .internal .. := ex then throw ex
    pure none
  let some (hi,p) := upper | return (0,mkApp (mkConst ``Nat.zero_le) s.extent)
  let (lo+1,l) ← bound false 6 w | throwError "bucket width may vanish"
  let pos ← mkAppM ``Nat.lt_of_lt_of_le #[mkApp (mkConst ``Nat.succ_pos) (mkNatLit lo),l]
  let proof := mkAppN (mkConst ``bucketCount_bound) #[mkNatLit low,mkNatLit hi,s.n,w,h,p,pos]
  return (bucketCount low hi,proof)

private def arithmetic? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  for (op,name) in [(``HAdd.hAdd,``Nat.add),(``HMul.hMul,``Nat.mul),(``HSub.hSub,``Nat.sub),
                     (``HDiv.hDiv,``Nat.div),(``HMod.hMod,``Nat.mod)] do
    if let some args ← op? e op name then return some args
  return none

/-- A modulus can hide an arbitrarily expensive numerator. Do not
    evaluate such a computation twice merely to estimate its cost. -/
private def cheap : Nat → Expr → MetaM Bool
  | 0,_ => return false
  | fuel+1,e => do
    if e.hasLooseBVars then return false
    if e.isFVar || (← getNatValue? e).isSome then return true
    let some (a,b) ← arithmetic? e | return false
    return (← cheap fuel a) && (← cheap fuel b)

/-- Preparing every prefix can evaluate otherwise unrequested entries.
    Permit only total scalar arithmetic on the two coordinates. -/
private def bits (x i : Expr) : Nat → Expr → MetaM Nat
  | 0,_ => throwError "generator depth"
  | fuel+1,e => do
    if e == x || e == i then return 11
    if let some n ← getNatValue? e then return n.log2+1
    for (op,name) in [(``HAdd.hAdd,``Nat.add),(``HMul.hMul,``Nat.mul),
                       (``HSub.hSub,``Nat.sub),(``HDiv.hDiv,``Nat.div),(``HMod.hMod,``Nat.mod)] do
      if let some (a,b) ← op? e op name then
        let l ← bits x i fuel a
        let r ← bits x i fuel b
        if l > 64 || r > 64 then throwError "large generator operand"
        if name == ``Nat.add then return max l r + 1
        if name == ``Nat.mul then return l+r
        return l
    throwError "generator not safe to prepare"

private theorem plus (a b c d k : Nat) (h : a%k = c%k) (g : b%k = d%k) :
    (a+b)%k = (c+d)%k := by rw [Nat.add_mod, Nat.add_mod c d, h,g]

private theorem times (a b c d k : Nat) (h : a%k = c%k) (g : b%k = d%k) :
    (a*b)%k = (c*d)%k := by rw [Nat.mul_mod, Nat.mul_mod c d, h,g]

/-- Transport a residue through sums and products. Other operations
    are admissible only when independent of the query. -/
private def project (x k : Expr) : Nat → Expr → MetaM Expr
  | 0,_ => throwError "residue proof depth"
  | fuel+1,e => do
    let rowId := mkApp2 (mkConst ``Nat.mod) x k
    if e == x then return ← mkEqSymm (mkApp2 (mkConst ``Nat.mod_mod) x k)
    unless e.containsFVar x.fvarId! do return ← mkEqRefl (mkApp2 (mkConst ``Nat.mod) e k)
    for (op,name,law) in [(``HAdd.hAdd,``Nat.add,``plus),(``HMul.hMul,``Nat.mul,``times)] do
      if let some (a,b) ← op? e op name then
        return mkAppN (mkConst law) #[a,b,a.replaceFVar x rowId,b.replaceFVar x rowId,k,
          ← project x k fuel a,← project x k fuel b]
    throwError "row is not determined by a proved residue"

private def classify (x g : Expr) : MetaM (Nat × Expr × Expr) := do
  withLocalDeclD `index nat fun i => do
    let v ← zetaReduce (mkApp g i).headBeta
    if (← bits x i 10 v) > 64 then throwError "large generated value"
    unless v.containsFVar x.fvarId! do
      return (1,mkApp2 (mkConst ``Nat.mod) x (mkNatLit 1),← mkEqRefl g)
    let some (a,b) ← op? v ``HMod.hMod ``Nat.mod | throwError "unknown question index"
    let some k ← getNatValue? b | throwError "dynamic number of generator classes"
    unless 0 < k && k ≤ 64 do throwError "generator class budget"
    let h ← project x (mkNatLit k) 10 a
    return (k,mkApp2 (mkConst ``Nat.mod) x (mkNatLit k),← mkFunExt (← mkLambdaFVars #[i] h))

private structure Family where
  table : Expr
  fast : Expr
  slow : Expr
  fastEq : Expr
  slowEq : Expr
  classes : Nat
  last : Nat
  first : Nat
  extent : Expr
  lower : Expr
  upper : Expr
  deriving Inhabited

/-- Common purity and size checks for evaluating a query. Storage
    budgets are additional obligations for a materialized table. -/
private def checkedStream (d : DefinitionVal) (x : Expr) : MetaM ObservationPrepared.Stream := do
  let s ← ObservationPrepared.extract (mkApp d.value x).headBeta
  let some b ← getNatValue? s.b | throwError "dynamic digest base"
  let some m ← getNatValue? s.m | throwError "dynamic digest modulus"
  unless b < 2^32 && 0 < m && m < 2^32 do throwError "digest word budget"
  unless (← cheap 6 s.n) && (← cheap 6 (s.width.getD (mkNatLit 1))) do
    throwError "cannot meter a non-scalar extent"
  return s

private def prepare (d : DefinitionVal) : MetaM Family :=
  withLocalDeclD `query nat fun x => do
    let s ← checkedStream d x
    let (cap,fits) ← maxPrefix s
    let (low,le) ← minPrefix s
    let (classes,id,eq) ← classify x s.g
    if cap < 2 || cap > 1024 || classes*(cap+1) > 8192 then throwError "prefix table size"
    let g ← mkLambdaFVars #[x] s.g
    let tbl := mkAppN (mkConst ``bank) #[s.b,s.m,g,mkNatLit classes,mkNatLit cap]
    if tbl.hasFVar then throwError "open table"
    let valid := mkApp3 (mkConst ``Nat.mod_lt) x (mkNatLit classes)
      (mkApp (mkConst ``Nat.succ_pos) (mkNatLit (classes-1)))
    let hit := mkAppN (mkConst ``lookup_eq)
      #[s.b,s.m,g,mkNatLit classes,mkNatLit cap,id,s.extent,valid,fits]
    let use ← withLocalDeclD `gen (← inferType s.g) fun y =>
      mkLambdaFVars #[y] (mkApp4 (mkConst ``one) s.b s.m y s.extent)
    let via ← mkEqTrans s.proof (← mkCongrArg use eq)
    let fastEq ← mkFunExt (← mkLambdaFVars #[x] (← mkEqTrans via hit))
    let fast ← withLocalDeclD `table (← inferType tbl) fun t =>
      mkLambdaFVars #[t,x] (mkApp3 (mkConst ``lookup) t id s.extent)
    return ⟨tbl,fast,← mkLambdaFVars #[x] s.value,fastEq,
      ← mkFunExt (← mkLambdaFVars #[x] s.proof),classes,cap,low,
      ← mkLambdaFVars #[x] s.extent,← mkLambdaFVars #[x] le,← mkLambdaFVars #[x] fits⟩

private def unary (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.type.isForall &&
  d.type.bindingDomain! == nat && d.type.bindingBody! == nat

private def producer? (env : Environment) (n : Name) : Option DefinitionVal := do
  let some (.defnInfo d) := env.find? n | none
  guard (unary d && ObservationPrepared.candidate env d)
  return d

def candidate (env : Environment) (d : DefinitionVal) : Bool := Id.run do
  unless unary d do return false
  let names := d.value.getUsedConstants
  return [``List.foldl,``List.foldr,``Array.foldl,``Nat.repeat].any names.contains &&
    names.any fun n => (producer? env n).isSome

/-- A partial array traversal may visit fewer elements than its capacity.
    Use the actual iteration count to select the prepared branch. -/
private def step? (n body : Expr) : MetaM (Option Expr) := do
  let a := body.getAppArgs
  if body.isAppOfArity ``List.foldl 5 || body.isAppOfArity ``List.foldr 5 then
    if a[4]!.isAppOfArity ``List.range 1 && a[4]!.appArg! == n then return some a[2]!
  if body.isAppOfArity ``Array.foldl 7 then
    let xs := a[4]!
    if xs.isAppOfArity ``Array.range 1 && xs.appArg! == n &&
        (← getNatValue? a[5]!) == some 0 && a[6]!.isAppOfArity ``Array.size 2 &&
        a[6]!.appArg! == xs then return some a[2]!
  if body.isAppOfArity ``Nat.repeat 4 && a[2]! == n then return some a[1]!
  return none

/-- A discarded, fully applied query is not evidence for amortization.
    Only erase a let after the caller passed the purity screen and the
    producer itself decomposed into bounded, total scalar arithmetic.
    The row cap is a storage restriction, irrelevant to this check. -/
private def discardable (env : Environment) (v : Expr) : MetaM Bool := do
  let .app (.const q []) arg := v | return false
  let some d := producer? env q | return false
  unless ← cheap 6 arg do return false
  let ok ← observing? <| withLocalDeclD `query nat fun x => do
    let s ← checkedStream d x
    let (hi,_) ← bound true 6 s.n
    unless hi ≤ 1024 do failure
    withLocalDeclD `index nat fun i => do
      unless (← bits x i 10 (← zetaReduce (mkApp s.g i).headBeta)) ≤ 64 do failure
  return ok.isSome

/-- A chain of aliases can separate the range binding from the fold.
    Do not move the range into a callback, or copy it into the seed. -/
private def soleRange (i : Nat) : Expr → Bool
  | .letE _ ty v b _ => !ty.hasLooseBVar i && !v.hasLooseBVar i && soleRange (i+1) b
  | .mdata _ e => soleRange i e
  | e => (e.isAppOfArity ``List.foldl 5 || e.isAppOfArity ``List.foldr 5) &&
         e.appArg! == .bvar i && !e.appFn!.hasLooseBVar i

/-- Expose simple aliases without zeta-reducing a shared query. An
    allocated range may be moved only to its sole immediate consumer. -/
private def expose (env : Environment) (body : Expr) : MetaM Expr := do
  let result ← Meta.transform body (pre := fun e => do
    if let .letE _ _ v b _ := e then
      let rhs := v.consumeMData
      if rhs.isFVar || rhs.constName?.any (fun n => (producer? env n).isSome) then
        return .visit (b.instantiate1 rhs)
      if rhs.isAppOfArity ``List.range 1 && soleRange 0 b then
        return .visit (b.instantiate1 rhs)
      if !b.hasLooseBVar 0 then
        if ← discardable env rhs then return .visit (b.instantiate1 rhs)
    return .continue)
  unless ← isDefEq result body do throwError "caller exposure failed conversion"
  return result

/-- Charge total strict nodes rather than the longest association path.
    The eight-level binary traversal used at most 255 nodes. A deep sum
    may be cheap while a nested conditional must still be opaque. -/
private def requests (env : Environment) (next : Expr) : MetaM (NameMap (Array Expr)) := do
  let mut todo := [next]
  let mut found : NameMap (Array Expr) := {}
  for _ in [:255] do
    let e :: rest := todo | return found
    todo := rest
    let e := e.consumeMData
    if let .app (.const q []) arg := e then
      if (producer? env q).isSome && (← cheap 6 arg) then
        found := found.insert q ((found.find? q).getD #[] |>.push arg)
      continue
    if let .letE _ _ v b _ := e then
      -- A non-scalar binding remains opaque. A query RHS is counted
      -- exactly once even if several operations inspect the result.
      let scope := if ← cheap 6 v then b.instantiate1 v else b
      todo := v :: scope :: todo
    else if let some (a,b) ← arithmetic? e then
      todo := a :: b :: todo
  unless todo.isEmpty do throwError "strict request budget exhausted"
  return found

private def replace (q : DefinitionVal) (body : Expr) : MetaM Expr :=
  withLocalDeclD `ask q.type fun f =>
    mkLambdaFVars #[f] (body.replace fun x => if x.isConstOf q.name then some f else none)

private def ready (a : Family) (ctx : Expr) : MetaM Expr := do
  withLetDecl `table (← inferType a.table) a.table fun t =>
    mkLetFVars #[t] (mkApp ctx (mkApp a.fast t).headBeta).headBeta

/-- Put every supported caller in (state, chronological position) order.
    For a right fold the query sees the original descending index. -/
private def turn (body step n h i : Expr) : Expr × Name :=
  if body.isAppOf ``Nat.repeat then ((mkApp step h).headBeta,``repeated)
  else if body.isAppOf ``List.foldr then
    let j := mkApp2 (mkConst ``Nat.sub) (mkApp2 (mkConst ``Nat.sub) n (mkNatLit 1)) i
    ((mkApp2 step j h).headBeta,``backward)
  else ((mkApp2 step h i).headBeta,if body.isAppOf ``Array.foldl then ``arrayForward else ``forward)

/-- Compare guaranteed queried work per unit of preparation, using
    the upper estimate for ties. The actual online/extent policy still
    decides whether to prepare. Names only break exact cost ties. -/
private def choose (env : Environment) (next : Expr) :
    MetaM (DefinitionVal × Family × Array Expr) := do
  let found ← requests env next
  let mut best := none
  let mut lo := 0
  let mut hi := 0
  let mut debt := 1
  let mut declined := m!"no strict scalar query to amortize"
  for (name,args) in found.toList do
    let some d := producer? env name | continue
    let some a ← try some <$> prepare d catch ex =>
      if ex.isRuntime then throw ex
      if let .internal .. := ex then throw ex
      declined := ex.toMessageData
      pure none
      | continue
    let cost := preparationWork a.classes a.last
    let lower := args.size * a.first
    let upper := args.size * a.last
    if best.isNone || lower * debt > lo * cost ||
        (lower * debt == lo * cost && upper * debt > hi * cost) then
      best := some (d,a,args)
      lo := lower
      hi := upper
      debt := cost
  let some out := best | throwError declined
  return out

private def selectPlan (env : Environment) (body step n : Expr) : MetaM Expr :=
  withLocalDeclD `state nat fun s => withLocalDeclD `index nat fun i => do
    let (next,law) := turn body step n s i
    let (q,a,args) ← choose env next
    let some x := args[0]? | throwError "no strict scalar query to amortize"
    let debt := preparationWork a.classes a.last
    let lo := args.size * a.first
    let hi := args.size * a.last
    let mut cost := (mkApp a.extent x).headBeta
    let mut lower := (mkApp a.lower x).headBeta
    let mut upper := (mkApp a.upper x).headBeta
    for y in args[1...*] do
      cost := mkApp2 (mkConst ``Nat.add) cost (mkApp a.extent y).headBeta
      lower ← mkAppM ``Nat.add_le_add #[lower,(mkApp a.lower y).headBeta]
      upper ← mkAppM ``Nat.add_le_add #[upper,(mkApp a.upper y).headBeta]
    let adaptive := cost.containsFVar s.fvarId!
    let mode := if adaptive then "online" else "extent pretest"
    logInfo m!"{q.name} · {a.classes} rows × {a.last+1} prefixes, {debt} work, {lo}–{hi} per step ({mode})"
    if adaptive then
      let f ← mkLambdaFVars #[s,i] next
      let ctx ← replace q f
      let build ← withLocalDeclD `u (mkConst ``Unit) fun u => do
        mkLambdaFVars #[u] (← ready a ctx)
      let z := body.getAppArgs[3]!
      let proof := mkAppN (mkConst ``schedule_eq) #[f,(mkApp ctx a.slow).headBeta,build,
        ← mkLambdaFVars #[s,i] cost,n,z,mkNatLit debt,mkNatLit lo,mkNatLit hi,
        ← mkCongrArg ctx a.slowEq,← mkCongrArg ctx a.fastEq]
      return ← mkEqTrans (mkApp3 (mkConst law) step n z) proof
    let ctx ← replace q body
    -- A repeated constant question (including an empty prefix) never
    -- needs the linear pretest, even if the producer has a wide range.
    let (minCost,maxCost,lowProof,highProof) ← if cost.containsFVar i.fvarId! then
        pure (mkNatLit lo,mkNatLit hi,lower,upper)
      else do
        let h := mkApp (mkConst ``Nat.le_refl) cost
        pure (cost,cost,h,h)
    let bounds ← mkLambdaFVars #[i] (← mkAppM ``And.intro #[lowProof,highProof])
    return mkAppN (mkConst ``dispatch) #[body,(mkApp ctx a.slow).headBeta,← ready a ctx,
      ← mkLambdaFVars #[i] cost,minCost,maxCost,mkNatLit debt,n,bounds,
      ← mkCongrArg ctx a.slowEq,← mkCongrArg ctx a.fastEq]

/-- Both policies derive the producer equations once. Keep the table
    outside the repeated step and under the selected preparation arm. -/
def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no shared producer"
  withLocalDeclD `count nat fun n => do
    ObservationSpine.screen env d
    let body ← expose env (mkApp d.value n).headBeta
    let some step ← step? n body | throwError "no matching loop bound"
    let h ← selectPlan env body step n
    let some (_,_,value) := (← inferType h).eq? | throwError "missing dispatch equation"
    return (← mkLambdaFVars #[n] value,← mkFunExt (← mkLambdaFVars #[n] h))

def strategy : ObservationSynthesis.Strategy := ⟨"_bank",candidate,plan⟩
end Sinter.Elab.ObservationBank
