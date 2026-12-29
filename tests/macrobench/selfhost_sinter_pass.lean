-- SPDX-License-Identifier: AGPL-3.0-only
-- Standalone extraction of the pure fragments of Sinter.Opt.AeGraph,
-- Sinter.Frontend.LeanExpr and Sinter.Frontend.CicErasureSim.
-- Specialize registers and universe levels to Nat, omit binder names,
-- and use topological declaration IDs for the closed input DAG.
namespace Pass

-- Forward immediate dominators from AeGraph.domIntersect/reachesDom.
-- The predecessor indices here are checked in topological order, so the
-- first intersection is final and there is no back-edge refinement.
partial def domIntersect (idom : Array Nat) (fuel a b : Nat) : Nat :=
  if fuel = 0 then idom.size
  else if a = b then a
  else if b < a then domIntersect idom (fuel-1) idom[a]! b
  else domIntersect idom (fuel-1) a idom[b]!

partial def reachesDom (idom : Array Nat) (fuel cur target : Nat) : Bool :=
  if cur = target then true
  else if cur < target then false
  else if fuel = 0 then false
  else reachesDom idom (fuel-1) idom[cur]! target

inductive Preds where
  | entry
  | jump (p : Nat)
  | merge (p q : Nat)
  deriving Inhabited

def blockPreds (pc : Nat) : Preds :=
  if pc = 0 then .entry
  else if pc%8 = 2 then .jump (pc-2)
  else if pc%8 = 3 then .merge (pc-1) (pc-2)
  else .jump (pc-1)

def parent (dom : Array Nat) (ps : Preds) : Nat :=
  match ps with
  | .entry => 0
  | .jump p => p
  | .merge p q => domIntersect dom (dom.size+1) p q

partial def computeDom (n : Nat) (dom : Array Nat) : Array Nat :=
  let pc := dom.size
  if pc = n then dom else
    let p := parent dom (blockPreds pc)
    if pc < p then dom
    else computeDom n (dom.push p)

-- The single-result i64 fragment of SinterSlot. The array index is the
-- destination register and block number. Every use must dominate its block.
inductive Slot where
  | const64 (word : Nat)
  | mov (x : Nat)
  | add (x y : Nat)
  | sub (x y : Nat)
  | mul (x y : Nat)
  deriving Inhabited

inductive Rule where
  | keep
  | add64ZeroR
  | sub64Self
  | mul64OneR
  | pureGvn (pc : Nat)
  deriving Inhabited

inductive Proposal where
  | mk (rule : Rule) (after : Slot)
  deriving Inhabited

def legalUse (dom : Array Nat) (pc x : Nat) : Bool :=
  if x < pc then reachesDom dom (pc+1) pc x else false

def legalSlot (dom : Array Nat) (pc : Nat) (s : Slot) : Bool :=
  match s with
  | .const64 _ => true
  | .mov x => legalUse dom pc x
  | .add x y | .mul x y | .sub x y =>
    if legalUse dom pc x then legalUse dom pc y else false

def sameArgs (x y u v : Nat) : Bool :=
  if x = u then decide (y = v) else false

def equalSlot (a b : Slot) : Bool :=
  match a,b with
  | .const64 x,.const64 y | .mov x,.mov y => decide (x = y)
  | .add x y,.add u v | .mul x y,.mul u v | .sub x y,.sub u v => sameArgs x y u v
  | _,_ => false

def canonSlot (c : Array Nat) (s : Slot) : Slot :=
  match s with
  | .const64 n => .const64 n
  | .mov x => .mov c[x]!
  | .add x y => .add c[x]! c[y]!
  | .sub x y => .sub c[x]! c[y]!
  | .mul x y => .mul c[x]! c[y]!

def isConst (slots : Array Slot) (x n : Nat) : Bool :=
  match slots[x]! with
  | .const64 v => decide (v = n)
  | _ => false

-- AeGraph algebraic rule and pure-GVN replay for scalar values. No memory
-- or token effects are admitted. The witness cannot select a sibling.
def replayAlg (slots : Array Slot) (src dst : Slot) (rule : Rule) : Bool :=
  match rule,src,dst with
  | .add64ZeroR,.add x z,.mov y =>
    if x = y then isConst slots z 0 else false
  | .sub64Self,.sub x y,.const64 n =>
    if x = y then decide (n = 0) else false
  | .mul64OneR,.mul x o,.mov y =>
    if x = y then isConst slots o 1 else false
  | _,_,_ => false

def replay (dom : Array Nat) (slots : Array Slot) (src dst : Slot) (rule : Rule) : Bool :=
  if legalSlot dom slots.size dst then
    match rule with
    | .keep => equalSlot src dst
    | .pureGvn i =>
      match dst with
      | .mov x => if x = i then equalSlot src slots[i]! else false
      | _ => false
    | _ => replayAlg slots src dst rule
  else false

-- Source diamonds share the incoming definition. Repeated expressions
-- in the join use aliases of the same canonical operands.
def sourceSlot (i : Nat) : Slot :=
  if i = 0 then .const64 0
  else if i = 1 then .const64 1
  else if i = 2 then .const64 2
  else if i = 3 then .const64 1
  else
    let k := i%8
    if k = 0 then .add (i-2) 3
    else if k = 1 then .mul (i-1) 3
    else if k = 2 then .add (i-2) 0
    else if k = 3 then .add (i-3) 3
    else if k = 4 then .add (i-1) 0
    else if k = 5 then .mul (i-1) 3
    else if k = 6 then .add (i-6) 3
    else .sub (i-1) (i-1)

def propose (i : Nat) (s : Slot) : Proposal :=
  match s with
  | .add x y =>
    if y = 0 then .mk .add64ZeroR (.mov x)
    else if i%8 = 6 then
      if 8 < i then .mk (.pureGvn (i-3)) (.mov (i-3))
      else .mk .keep s
    else .mk .keep s
  | .sub x y => if x = y then .mk .sub64Self (.const64 0) else .mk .keep s
  | .mul x y => if y = 3 then .mk .mul64OneR (.mov x) else .mk .keep s
  | _ => .mk .keep s

def canonical (i : Nat) (s : Slot) : Nat :=
  match s with
  | .mov x => x
  | _ => i

partial def checkBlocks (dom : Array Nat) (slots : Array Slot) (canon : Array Nat) (h : Nat) : Nat :=
  let i := slots.size
  if i = dom.size then h else
    let s := sourceSlot i
    if legalSlot dom i s then
      let norm := canonSlot canon s
      match propose i norm with
      | .mk rule dst =>
        if replay dom slots norm dst rule then
          let x := canonical i dst
          checkBlocks dom (slots.push dst) (canon.push x) ((31*h + x + dom[i]!) % 1000000007)
        else 0
    else 0

-- Kernel language and de Bruijn operations from LeanExpr, restricted to
-- closed definitions, Sort, Π, lambda, application and let.
inductive KExpr where
  | invalid
  | bvar (i : Nat)
  | sort (u : Nat)
  | const (id : Nat)
  | app (f a : KExpr)
  | lam (t body : KExpr)
  | forallE (t body : KExpr)
  | letE (t value body : KExpr)
  deriving Inhabited

partial def liftBVar (cutoff delta : Nat) (e : KExpr) : KExpr :=
  match e with
  | .bvar i => if cutoff ≤ i then .bvar (i + delta) else .bvar i
  | .app f a => .app (liftBVar cutoff delta f) (liftBVar cutoff delta a)
  | .lam t b => .lam (liftBVar cutoff delta t) (liftBVar (cutoff+1) delta b)
  | .forallE t b => .forallE (liftBVar cutoff delta t) (liftBVar (cutoff+1) delta b)
  | .letE t v b => .letE (liftBVar cutoff delta t) (liftBVar cutoff delta v)
                         (liftBVar (cutoff+1) delta b)
  | _ => e

partial def substBVar0 (depth : Nat) (arg e : KExpr) : KExpr :=
  match e with
  | .bvar i =>
    if i = depth then liftBVar 0 depth arg
    else if depth < i then .bvar (i-1) else .bvar i
  | .app f a => .app (substBVar0 depth arg f) (substBVar0 depth arg a)
  | .lam t b => .lam (substBVar0 depth arg t) (substBVar0 (depth+1) arg b)
  | .forallE t b => .forallE (substBVar0 depth arg t) (substBVar0 (depth+1) arg b)
  | .letE t v b => .letE (substBVar0 depth arg t) (substBVar0 depth arg v)
                         (substBVar0 (depth+1) arg b)
  | _ => e

partial def wellScoped (d limit : Nat) (e : KExpr) : Bool :=
  match e with
  | .invalid => false
  | .bvar i => decide (i < d)
  | .const i => decide (i < limit)
  | .sort _ => true
  | .app f a => if wellScoped d limit f then wellScoped d limit a else false
  | .lam t b | .forallE t b =>
    if wellScoped d limit t then wellScoped (d+1) limit b else false
  | .letE t v b =>
    if wellScoped d limit t then
      if wellScoped d limit v then wellScoped (d+1) limit b else false
    else false

partial def whnf (env : Array KExpr) (fuel : Nat) (e : KExpr) : KExpr :=
  if fuel = 0 then .invalid else
    match e with
    | .const i => if i < env.size then whnf env (fuel-1) env[i]! else .invalid
    | .app f a =>
      match whnf env (fuel-1) f with
      | .lam _ b => whnf env (fuel-1) (substBVar0 0 a b)
      | .invalid => .invalid
      | g => .app g a
    | .letE _ v b => whnf env (fuel-1) (substBVar0 0 v b)
    | _ => e

partial def convert (env : Array KExpr) (fuel : Nat) (a b : KExpr) : Bool :=
  if fuel = 0 then false else
    match whnf env fuel a,whnf env fuel b with
    | .sort i,.sort j | .bvar i,.bvar j => decide (i = j)
    | .app f x,.app g y | .lam f x,.lam g y | .forallE f x,.forallE g y =>
      if convert env (fuel-1) f g then convert env (fuel-1) x y else false
    | _,_ => false

partial def ctxType (ctx : List KExpr) (i depth : Nat) : KExpr :=
  match ctx with
  | [] => .invalid
  | t :: ts => if i = 0 then liftBVar 0 (depth+1) t else ctxType ts (i-1) (depth+1)

def imaxLevel (i j : Nat) : Nat :=
  if j = 0 then 0 else if i < j then j else i

-- Inference over the fragment above. Constants use previously checked
-- types. Conversion unfolds the corresponding bodies only on demand.
partial def infer (env types : Array KExpr) (ctx : List KExpr) (e : KExpr) : KExpr :=
  match e with
  | .invalid => .invalid
  | .bvar i => ctxType ctx i 0
  | .sort i => .sort (i+1)
  | .const i => if i < types.size then types[i]! else .invalid
  | .app f a =>
    match whnf env 64 (infer env types ctx f) with
    | .forallE t b =>
      if convert env 64 t (infer env types ctx a) then substBVar0 0 a b else .invalid
    | _ => .invalid
  | .lam t b =>
    match whnf env 64 (infer env types ctx t) with
    | .sort _ =>
      match infer env types (t::ctx) b with
      | .invalid => .invalid
      | ty => .forallE t ty
    | _ => .invalid
  | .forallE t b =>
    match whnf env 64 (infer env types ctx t) with
    | .sort u =>
      match whnf env 64 (infer env types (t::ctx) b) with
      | .sort v => .sort (imaxLevel u v)
      | _ => .invalid
    | _ => .invalid
  | .letE t v b =>
    match whnf env 64 (infer env types ctx t) with
    | .sort _ =>
      if convert env 64 t (infer env types ctx v) then
        substBVar0 0 v (infer env types (t::ctx) b)
      else .invalid
    | _ => .invalid

-- Each group instantiates a polymorphic identity, uses conversion through
-- shared earlier declarations and links to the preceding group's result.
def declaration (i : Nat) : KExpr :=
  let k := i%8
  if i = 0 then .sort 1
  else if k = 0 then .letE (.sort 1) (.const (i-1)) (.sort 1)
  else if k = 1 then .lam (.sort 2) (.bvar 0)
  else if k = 2 then .app (.const (i-1)) (.const (i-2))
  else if k = 3 then .lam (.const (i-1)) (.bvar 0)
  else if k = 4 then .app (.const (i-1)) (.sort 0)
  else if k = 5 then .letE (.sort 1) (.const (i-1)) (.bvar 0)
  else if k = 6 then .lam (.sort 2) (.lam (.bvar 0) (.bvar 0))
  else .app (.app (.const (i-1)) (.const (i-5))) (.const (i-2))

partial def checkDecls (n : Nat) (env types : Array KExpr) (h : Nat) : Nat :=
  let i := env.size
  if i = n then h else
    let e := declaration i
    if wellScoped 0 i e then
      let t := infer env types [] e
      match whnf env 64 (infer env types [] t) with
      | .sort u =>
        checkDecls n (env.push e) (types.push t) ((h*37 + i + u) % 1000000007)
      | _ => 0
    else 0

-- Reject a sibling reference, a forged rewrite and an ill-typed application.
-- The actual DAG supplies the dominator tree for the first check.
def rejectsInvalid (dom : Array Nat) : Bool :=
  if dom.size < 4 then false else
  if legalUse dom 2 1 then false else
  let slots := (Array.mkEmpty 1).push (Slot.const64 dom.size)
  if replayAlg slots (.add 0 0) (.mov 0) .add64ZeroR then false else
  let empty := Array.mkEmpty 0
  match infer empty empty [] (.app (.lam (.sort 1) (.bvar 0)) (.sort 1)) with
  | .invalid => true
  | _ => false

def run (n : Nat) : Nat :=
  let dom := computeDom n (Array.mkEmpty n)
  if rejectsInvalid dom then
   if dom.size = n then
    let blocks := checkBlocks dom (Array.mkEmpty n) (Array.mkEmpty n) 1
    if blocks = 0 then 0 else checkDecls n (Array.mkEmpty n) (Array.mkEmpty n) blocks
   else 0
  else 0

end Pass

@[export macro_entry] def bench (n : Nat) : Nat := Pass.run n
