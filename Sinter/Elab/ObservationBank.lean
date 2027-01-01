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

private theorem dispatch (source scan prepared n threshold : Nat)
    (a : source = scan) (b : source = prepared) :
    source = if n < threshold then scan else prepared := by
  split <;> assumption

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
  deriving Inhabited

private def prepare (d : DefinitionVal) : MetaM Family :=
  withLocalDeclD `query nat fun x => do
    let s ← ObservationPrepared.extract (mkApp d.value x).headBeta
    let some b ← getNatValue? s.b | throwError "dynamic digest base"
    let some m ← getNatValue? s.m | throwError "dynamic digest modulus"
    unless b < 2^32 && 0 < m && m < 2^32 do throwError "digest word budget"
    let (cap,fits) ← maxPrefix s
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
      ← mkFunExt (← mkLambdaFVars #[x] s.proof),classes,cap⟩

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

/-- Derive the producer's equations once, then transport through
    every use in the actual caller. The row table is bound outside
    the callback, inside the long-batch arm. -/
def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no shared producer"
  withLocalDeclD `count nat fun n => do
    let body := (mkApp d.value n).headBeta
    let some step ← step? n body | throwError "no matching loop bound"
    let some q := step.getUsedConstants.findSome? (producer? env) | throwError "no prepared call"
    ObservationSpine.screen env d
    let a ← prepare q
    let ctx ← withLocalDeclD `ask q.type fun f =>
      mkLambdaFVars #[f] (body.replace fun x => if x.isConstOf q.name then some f else none)
    let direct := (mkApp ctx a.slow).headBeta
    let shared ← withLetDecl `table (← inferType a.table) a.table fun t =>
      mkLetFVars #[t] (mkApp ctx (mkApp a.fast t).headBeta).headBeta
    -- Allow several visits per row to amortize storing unused suffixes.
    -- This cost heuristic has no bearing on correctness of either arm.
    let threshold := mkNatLit (8*a.classes)
    let h := mkAppN (mkConst ``dispatch) #[body,direct,shared,n,threshold,
      ← mkCongrArg ctx a.slowEq,← mkCongrArg ctx a.fastEq]
    -- Obtain the test from its proof so that a user-defined order on
    -- Nat cannot silently alter the threshold at the use site.
    let some (_,_,value) := (← inferType h).eq? | throwError "missing dispatch equation"
    logInfo m!"{q.name} · {a.classes} rows × {a.last+1} prefixes, prepare from {8*a.classes} iterations"
    return (← mkLambdaFVars #[n] value,← mkFunExt (← mkLambdaFVars #[n] h))

def strategy : ObservationSynthesis.Strategy := ⟨"_bank",candidate,plan⟩
end Sinter.Elab.ObservationBank
