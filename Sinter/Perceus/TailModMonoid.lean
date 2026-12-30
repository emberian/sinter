/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar

/-! Tail recursion modulo a scalar monoid, before RC insertion.
The original index keeps its arity and base cases. Its first recursive
edge seeds a private worker. Later edges combine on the left, in order.
The worker is appended, so indirect calls from arbitrary input PAPs and
out-of-table direct targets must be excluded before extending the table.
-/
set_option autoImplicit false
namespace Sinter.Perceus.TailModMonoid

def unit? : AnfPrimOp → Option UInt64
  | .add | .bitOr | .bitXor => some 0
  | .mul => some 1
  | .bitAnd => some 0xFFFFFFFFFFFFFFFF
  | _ => none

theorem laws {op : AnfPrimOp} {z : UInt64} (ok : unit? op = some z) (a b c : UInt64) :
    evalAnfPrim op z a = a ∧
    evalAnfPrim op (evalAnfPrim op a b) c = evalAnfPrim op a (evalAnfPrim op b c) := by
  cases op <;> simp [unit?] at ok <;> subst z <;>
    simp [evalAnfPrim,UInt64.add_assoc,UInt64.mul_assoc,UInt64.or_assoc,
      UInt64.and_assoc,UInt64.xor_assoc]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,Nat.and_comm]
  exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 64).trans (Nat.mod_eq_of_lt a.toNat_lt)

theorem commutative {op : AnfPrimOp} {z : UInt64} (ok : unit? op = some z) (a b : UInt64) :
    evalAnfPrim op a b = evalAnfPrim op b a := by
  cases op <;> simp [unit?] at ok <;>
    simp [evalAnfPrim, UInt64.add_comm, UInt64.mul_comm, UInt64.or_comm,
      UInt64.and_comm, UInt64.xor_comm]

structure Plan where
  self : Nat
  worker : Nat
  arity : Nat
  acc : Nat
  op : AnfPrimOp
  unit : UInt64
  layout : FieldLayout
  natAdd : Bool

def Plan.seed (c : Plan) : UInt64 := if c.natAdd then 0 else c.unit

def Plan.apply (c : Plan) (a b : AnfAtom) : AnfRhs :=
  if c.natAdd then .runtimeCall (.numeric .add) [a,b] else .prim c.op a b

def Plan.calc (c : Plan) (a b : UInt64) : Option UInt64 :=
  if c.natAdd then
    if a.toNat + b.toNat < 2^62 then some (a.toNat + b.toNat).toUInt64 else none
  else some (evalAnfPrim c.op a b)

def Plan.temp (c : Plan) := c.acc + 1

def small (c : Plan) : AnfAtom → Bool
  | .scalar _ => true
  | .var x => x < c.acc

def ordinary (c : Plan) : AnfRhs → Bool
  | .prim _ a b => small c a && small c b
  | .atom a => small c a
  | .projField x _ => x < c.acc
  | .directCall f args => f != c.self && f < c.worker && args.all (small c)
  | _ => false

def operand (left : Bool) : AnfRhs → AnfAtom
  | .prim _ x y | .runtimeCall _ [x,y] => if left then x else y
  | _ => .scalar 0

/-- Normalize either recursive operand for both exact and word addition. -/
def site (c : Plan) (r : Nat) (xs : List AnfAtom) : AnfExp → Option AnfAtom
  | .letVal y rhs (.ret (.var z)) _ =>
    if y = z ∧ xs.all (small c) ∧ xs.length = c.arity ∧
       c.layout.wide.contains r = c.layout.wideResult ∧
       c.layout.wide.contains y = c.layout.wideResult then
      let a := operand true rhs
      let b := operand false rhs
      if rhs = c.apply a (.var r) ∧ small c a ∧ ¬atomTouchesVar r a then some a
      else if rhs = c.apply (.var r) b ∧ small c b ∧ ¬atomTouchesVar r b then some b else none
    else none
  | _ => none

def selfArgs (f : Nat) : AnfRhs → Option (List AnfAtom)
  | .directCall g as => if g = f then some as else none
  | _ => none

mutual
def choose (f : Nat) : AnfExp → Option (AnfPrimOp × Bool)
  | .letVal _ r e _ =>
    if (selfArgs f r).isSome then
      match e with
      | .letVal _ (.prim op ..) _ _ => some (op,false)
      | .letVal _ (.runtimeCall (.numeric .add) _) _ _ => some (.add,true)
      | _ => none
    else choose f e
  | .ifScalar _ a b => choose f a <|> choose f b
  | .cases _ as d => chooseAlts f as <|> match d with
    | some e => choose f e
    | none => none
  | _ => none
def chooseAlts (f : Nat) : List AnfAlt → Option (AnfPrimOp × Bool)
  | [] => none
  | .mk _ _ _ e :: rest => choose f e <|> chooseAlts f rest
end

mutual
def valid (c : Plan) : AnfExp → Bool
  | .ret a => small c a
  | .letVal x rhs body rep =>
    match selfArgs c.self rhs with
    | some args => (site c x args body).isSome
    | none => x < c.acc && ordinary c rhs && valid c body
  | .ifScalar a t e => small c a && valid c t && valid c e
  | .cases x as d => x < c.acc && validAlts c as &&
    match d with | some e => valid c e | none => true
  | _ => false
def validAlts (c : Plan) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ ps e :: rest => ps.all (· < c.acc) && valid c e && validAlts c rest
end

def front (c : Plan) (w : Bool) := if w then AnfAtom.var c.acc else .scalar c.seed

def backedge (c : Plan) (w : Bool) (a : AnfAtom) (xs : List AnfAtom) : AnfExp :=
  .letVal c.temp (c.apply (front c w) a) (.tailCall c.worker (.var c.temp :: xs)) c.layout.result

mutual
def rewrite (c : Plan) (w : Bool) : AnfExp → AnfExp
  | .ret a =>
    if w then .letVal c.temp (c.apply (.var c.acc) a) (.ret (.var c.temp)) c.layout.result else .ret a
  | .letVal x rhs body rep =>
    match selfArgs c.self rhs with
    | some args => backedge c w ((site c x args body).getD (.scalar 0)) args
    | none => .letVal x rhs (rewrite c w body) rep
  | .ifScalar a t e => .ifScalar a (rewrite c w t) (rewrite c w e)
  | .cases x as d => .cases x (rewriteAlts c w as)
      (match d with | some e => some (rewrite c w e) | none => none)
  | e => e
def rewriteAlts (c : Plan) (w : Bool) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t b ps e :: rest => .mk t b ps (rewrite c w e) :: rewriteAlts c w rest
end

def lowered (c : Plan) (d : AnfFunDecl) (w : Bool) : AnfFunDecl :=
  let l := d.signature
  { name := if w then d.name ++ "_acc" else d.name
    params := if w then (c.acc,.owned) :: d.params else d.params
    body := rewrite c w d.body
    nextFreshId := c.temp+1
    signature := if w then l.bind c.acc l.result else l }

def closedRhs (k : Nat) : AnfRhs → Bool
  | .dispatch .. | .applyN .. => false
  | .directCall f _ => f < k
  | _ => true

mutual
def closed (k : Nat) : AnfExp → Bool
  | .letVal _ r b _ => closedRhs k r && closed k b
  | .ifScalar _ t e | .jp _ _ t e => closed k t && closed k e
  | .cases _ as d => closedAlts k as && match d with | some e => closed k e | none => true
  | .tailCall f _ => f < k
  | .dup _ e | .drop _ e | .dropReuse _ e | .reset _ _ _ _ e => closed k e
  | _ => true
def closedAlts (k : Nat) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ e :: rest => closed k e && closedAlts k rest
end

abbrev Table := List AnfFunDecl

def install (ds : Table) (d : AnfFunDecl) (c : Plan) :=
  ds.set c.self (lowered c d false) ++ [lowered c d true]

def tryOne (ds : Table) (f : Nat) : Table := Id.run do
  let some d := ds[f]? | return ds
  if d.params.length > 4 then return ds
  let some op := choose f d.body | return ds
  let some z := unit? op.1 | return ds
  let c : Plan := ⟨f,ds.length,d.params.length,d.nextFreshId,op.1,z,d.layout,op.2⟩
  if d.params.all (fun p => p.1 < c.acc) && valid c d.body &&
      ds.all (fun a => closed ds.length a.body) then
    return install ds d c
  return ds

/-! A direction-parametric simulation. A recursive call under a let
    consumes two fuel units, as does the new primitive plus tail edge.
    The extra unit covers the worker's final combine. -/

def Dir (fw : Bool) (x y : Option PureVal) : Prop :=
  ∀ v, if fw then x = some v → y = some v else y = some v → x = some v

theorem same (fw : Bool) (x : Option PureVal) : Dir fw x x := by cases fw <;> simp [Dir]

theorem bind {fw : Bool} {x y : Option PureVal} (h : Dir fw x y)
    (p q : PureVal → Option PureVal) (k : ∀ v, Dir fw (p v) (q v)) :
    Dir fw (x.bind p) (y.bind q) := by
  cases fw
  · cases y with
    | none => simp [Dir]
    | some v => rw [show x = some v from h v rfl]; exact k v
  · cases x with
    | none => simp [Dir]
    | some v => rw [show y = some v from h v rfl]; exact k v

def act (c : Plan) (a : UInt64) : PureVal → Option PureVal
  | .scalar b => (c.calc a b).map PureVal.scalar
  | _ => none

def post (c : Plan) (acc : Option UInt64) (x : Option PureVal) :=
  match acc with | none => x | some a => x.bind (act c a)

def Fits (c : Plan) (acc : Option UInt64) (ρ σ : PureEnv) :=
  (∀ x, x < c.acc → ρ.lookup? x = σ.lookup? x) ∧
  (∀ a, acc = some a → σ.lookup? c.acc = some (.scalar a))

variable {c : Plan} {acc : Option UInt64} {ρ σ : PureEnv} {ds os : Table} {fw : Bool}

theorem lookup_bind (ρ : PureEnv) (x y : Nat) (v : PureVal) :
    (ρ.bind x v).lookup? y = if x = y then some v else ρ.lookup? y := by
  by_cases h : x = y <;> simp [PureEnv.lookup?, PureEnv.bind,h]

theorem Fits.extend (h : Fits c acc ρ σ) {x : Nat} (hx : x < c.acc) (v : PureVal) :
    Fits c acc (ρ.bind x v) (σ.bind x v) := by
  constructor
  · intro y hy; rw [lookup_bind,lookup_bind,h.1 y hy]
  · intro a ha; rw [lookup_bind,ite_eq_right (by omega),h.2 a ha]

theorem Fits.many (h : Fits c acc ρ σ) {ps : List Nat} (hp : ∀ x ∈ ps, x < c.acc)
    (vs : List PureVal) : Fits c acc (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  induction ps generalizing ρ σ vs with
  | nil => exact h
  | cons p ps ih =>
    cases vs with
    | nil => exact h
    | cons v vs => exact ih (h.extend (hp p (by simp)) v) (fun x hx => hp x (by simp [hx])) vs

theorem Fits.atom (h : Fits c acc ρ σ) {a : AnfAtom} (ha : small c a = true) :
    evalPureAtom ρ a = evalPureAtom σ a := by
  cases a
  · exact h.1 _ (of_decide_eq_true ha)
  · rfl

theorem Fits.args (h : Fits c acc ρ σ) {xs : List AnfAtom} (ha : xs.all (small c) = true) :
    evalPureAtoms ρ xs = evalPureAtoms σ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ha
    rw [evalPureAtoms,evalPureAtoms,h.atom ha.1,ih ha.2]

theorem Fits.temp (h : Fits c acc ρ σ) (v : PureVal) : Fits c acc ρ (σ.bind c.temp v) := by
  constructor
  · intro x hx; rw [lookup_bind,ite_eq_right (by unfold Plan.temp; omega),h.1 x hx]
  · intro a ha; rw [lookup_bind,ite_eq_right (by unfold Plan.temp; omega),h.2 a ha]

theorem Fits.front (h : Fits c acc ρ σ) :
    evalPureAtom σ (TailModMonoid.front c acc.isSome) = some (.scalar (acc.getD c.seed)) := by
  cases acc with
  | none => rfl
  | some a => exact h.2 a rfl

def invoke (ds : Table) (i f : Nat) (vs : List PureVal) :=
  evalPureModule i ⟨ds,f⟩ vs

theorem invoke_zero (ds : Table) (f : Nat) (vs : List PureVal) : invoke ds 0 f vs = none := by
  simp only [invoke,evalPureModule]
  split <;> first | rfl | split <;> rfl

theorem direct (ds : Table) (i f : Nat) (ρ : PureEnv) (xs : List AnfAtom) :
    evalPureRhs (i+1) ds ρ (.directCall f xs) =
      (evalPureAtoms ρ xs).bind (invoke ds i f) := by
  rw [evalPureRhs]
  cases evalPureAtoms ρ xs <;> simp only [Option.bind_some,invoke,evalPureModule] <;> cases ds[f]? <;> rfl

theorem tail (ds : Table) (i f : Nat) (ρ : PureEnv) (xs : List AnfAtom) (js : List PureJp) :
    evalPureExp (i+1) ds ρ js (.tailCall f xs) =
      evalPureRhs (i+1) ds ρ (.directCall f xs) := by
  rw [evalPureExp,evalPureRhs]

structure Calls (c : Plan) (ds os : Table) (fw : Bool) (i j : Nat) : Prop where
  orig : ∀ f, f < c.worker → ∀ vs, Dir fw (invoke ds i f vs) (invoke os j f vs)
  worker : ∀ a vs, Dir fw (post c (some a) (invoke ds i c.self vs))
    (invoke os j c.worker (.scalar a :: vs))

variable {i j : Nat}

theorem Calls.directCall (h : Calls c ds os fw i j) {f : Nat} (hf : f < c.worker)
    (ρ : PureEnv) (xs : List AnfAtom) :
    Dir fw (evalPureRhs (i+1) ds ρ (.directCall f xs))
      (evalPureRhs (j+1) os ρ (.directCall f xs)) := by
  rw [direct,direct]
  cases evalPureAtoms ρ xs with
  | none => exact same _ _
  | some vs => exact h.orig f hf vs

def RhsOk (c : Plan) (ds os : Table) (fw : Bool) (i j : Nat) : Prop :=
  (∀ ρ r, closedRhs c.worker r = true → Dir fw (evalPureRhs i ds ρ r) (evalPureRhs j os ρ r)) ∧
  (∀ acc ρ σ r, Fits c acc ρ σ → ordinary c r = true →
    Dir fw (evalPureRhs i ds ρ r) (evalPureRhs j os σ r))

theorem rhsOk (h : Calls c ds os fw i j) : RhsOk c ds os fw (i+1) (j+1) := by
  constructor
  · intro ρ r hr
    cases r
    case directCall => exact h.directCall (of_decide_eq_true hr) _ _
    case readResult => exact same _ _
    case dispatch => contradiction
    case applyN => contradiction
    all_goals rw [evalPureRhs,evalPureRhs]; exact same _ _
  · intro a ρ σ r fit ok
    cases r <;> simp only [ordinary,Bool.and_eq_true,decide_eq_true_eq] at ok <;> try contradiction
    case atom => rw [evalPureRhs,evalPureRhs,fit.atom ok]; exact same _ _
    case prim => rw [evalPureRhs,evalPureRhs,fit.atom ok.1,fit.atom ok.2]; exact same _ _
    case projField => rw [evalPureRhs,evalPureRhs,fit.1 _ ok]; exact same _ _
    case directCall f xs =>
      rw [direct,direct,fit.args ok.2]
      cases evalPureAtoms σ xs with
      | none => exact same _ _
      | some vs => exact h.orig f ok.1.2 vs

theorem closed_match {as : List AnfAlt} {k : Nat} {v : PureVal} {ps : List Nat}
    {vs : List PureVal} {e : AnfExp} (ok : closedAlts k as = true)
    (found : findMatchingPureAlt v as = some (ps,vs,e)) : closed k e = true := by
  induction as with
  | nil => contradiction
  | cons alt as ih =>
    cases alt with
    | mk t b xs body =>
      rw [closedAlts,Bool.and_eq_true] at ok
      cases v <;> cases b <;> simp only [findMatchingPureAlt] at found <;> try exact ih ok.2 found
      all_goals
        split at found
        · cases found; exact ok.1
        · exact ih ok.2 found

theorem edit_match {as : List AnfAlt} (ok : validAlts c as = true)
    (w : Bool) (v : PureVal) :
    match findMatchingPureAlt v as with
    | none => findMatchingPureAlt v (rewriteAlts c w as) = none
    | some (ps,vs,e) =>
      findMatchingPureAlt v (rewriteAlts c w as) = some (ps,vs,rewrite c w e) ∧
      (∀ x ∈ ps, x < c.acc) ∧ valid c e = true := by
  induction as with
  | nil => rfl
  | cons alt as ih =>
    cases alt with
    | mk t b xs body =>
      simp only [validAlts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
      cases v <;> cases b <;> simp only [rewriteAlts,findMatchingPureAlt] <;> try exact ih ok.2
      · rename_i n
        by_cases h : (n == t.toUInt64 && xs.isEmpty) = true <;> simp only [h,↓reduceIte]
        · exact ⟨trivial,by simp,ok.1.2⟩
        · exact ih ok.2
      · rename_i tag fields
        by_cases h : (tag == t && xs.length == fields.length) = true <;> simp only [h,↓reduceIte]
        · exact ⟨trivial,ok.1⟩
        · exact ih ok.2

def SafeExp (c : Plan) (ds os : Table) (fw : Bool) (i j : Nat) :=
  ∀ ρ (js : List PureJp) e, closed c.worker e = true →
    (∀ p ∈ js, closed c.worker p.jpBody = true) →
    Dir fw (evalPureExp i ds ρ js e) (evalPureExp j os ρ js e)

theorem unchanged (calls : Calls c ds os fw i j) (rhs : RhsOk c ds os fw i j)
    (ih : SafeExp c ds os fw i j) : SafeExp c ds os fw (i+1) (j+1) := by
  intro ρ js e ok jp
  cases e <;> try simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at ok
  case tailCall =>
    rw [tail,tail]; exact calls.directCall ok _ _
  case letVal x r body rep =>
    have step := bind (rhs.1 ρ r ok.1) (fun v => evalPureExp i ds (ρ.bind x v) js body)
      (fun v => evalPureExp j os (ρ.bind x v) js body) (fun _ => ih _ js body ok.2 jp)
    rw [evalPureExp,evalPureExp]
    cases hi : evalPureRhs i ds ρ r <;> cases hj : evalPureRhs j os ρ r <;>
      rw [hi,hj] at step <;> exact step
  case jp id ps jb body =>
    rw [evalPureExp,evalPureExp]
    apply ih _ _ _ ok.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ok.1
    · exact jp p hp
  case jmp =>
    rw [evalPureExp,evalPureExp]
    split <;> try exact same _ _
    rename_i p _ he _
    split
    · exact ih _ _ _ (jp p (List.mem_of_find?_eq_some he)) jp
    · exact same _ _
  case cases x as d =>
    rw [closed.eq_def] at ok
    dsimp only at ok
    rw [Bool.and_eq_true] at ok
    simp only [evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1)]
    split <;> try exact same _ _
    split
    · rename_i _ _ _ he
      exact ih _ _ _ (closed_match ok.1 he) jp
    · cases d with
      | none => exact same _ _
      | some b => exact ih _ _ b ok.2 jp
  case ifScalar =>
    rw [evalPureExp,evalPureExp]
    split <;> try exact same _ _
    split
    · exact ih _ _ _ ok.1 jp
    · exact ih _ _ _ ok.2 jp
  all_goals
    rw [evalPureExp,evalPureExp]
    repeat' first | exact ih _ _ _ ok jp | exact same _ _ | split

def combine (c : Plan) (a : Option PureVal) (x : Option PureVal) :=
  match a with | some (.scalar y) => x.bind (act c y) | _ => none

/-- Associating the checked small interpreter must preserve failure.
    A failed partial sum cannot become smaller after another addition. -/
theorem calc_assoc (law : unit? c.op = some c.unit) (acc : Option UInt64) (b x : UInt64) :
    ((c.calc b x).bind fun v => match acc with | none => some v | some a => c.calc a v) =
    ((c.calc (acc.getD c.seed) b).bind fun v => c.calc v x) := by
  cases hn : c.natAdd
  · cases acc <;> simp [Plan.calc,Plan.seed,hn,(laws law b 0 0).1,(laws law _ _ _).2]
  · cases acc with
    | none =>
      have hb := b.toNat_lt
      by_cases h : b.toNat < 2^62
      · simp [Plan.calc,Plan.seed,hn,h]
      · simp [Plan.calc,Plan.seed,hn,h,show ¬ b.toNat + x.toNat < 2^62 by omega]
    | some a =>
      simp only [Plan.calc,hn,ite_true,Option.getD_some]
      by_cases h : b.toNat + x.toNat < 2^62 <;>
        by_cases k : a.toNat + b.toNat < 2^62 <;>
        simp only [h,k,↓reduceIte,Option.bind_some,Option.bind_none, Nat.toUInt64_eq,
          UInt64.toNat_ofNat']
      all_goals
        try rw [Nat.mod_eq_of_lt (show b.toNat + x.toNat < 2^64 by omega)]
        try rw [Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2^64 by omega)]
        first | rw [ite_eq_right (by omega)] | rw [Nat.add_assoc] | rfl

theorem combine_assoc (law : unit? c.op = some c.unit) (acc : Option UInt64)
    (b : UInt64) (x : Option PureVal) :
    post c acc (combine c (some (.scalar b)) x) =
    ((c.calc (acc.getD c.seed) b).bind fun v => post c (some v) x) := by
  cases x with
  | none => cases acc <;> simp [combine,post]
  | some v =>
    cases v with
    | scalar x =>
      have eq := congrArg (Option.map PureVal.scalar) (calc_assoc law acc b x)
      cases h : c.calc b x <;> cases k : c.calc (acc.getD c.seed) b <;>
        rw [h,k] at eq <;> cases acc <;> simp only [combine,post,act,h,Option.bind_some,Option.bind_none,Option.map_some,Option.map_none] at eq ⊢ <;> exact eq
    | _ => cases acc <;> simp [combine,post,act]

theorem apply_eval (c : Plan) (ds : Table) (i : Nat) (ρ : PureEnv) (a b : AnfAtom) :
    evalPureRhs (i+1) ds ρ (c.apply a b) = combine c (evalPureAtom ρ a) (evalPureAtom ρ b) := by
  cases hn : c.natAdd <;> simp only [Plan.apply,hn,Bool.false_eq_true,↓reduceIte,
    evalPureRhs,evalPureAtoms]
  all_goals
    cases evalPureAtom ρ a <;> cases evalPureAtom ρ b <;> try rfl
    all_goals
      first | (rename_i x y; cases x <;> cases y) | (rename_i x; cases x)
      all_goals first | rfl | (simp only [combine,Option.bind_some,act,Plan.calc,hn,↓reduceIte]; try rfl)
  all_goals
    rename_i x y
    change ((if x.toNat+y.toNat < 2^62 then some (x.toNat+y.toNat).toUInt64 else none).bind
      fun v => some (PureVal.scalar v)) = _
    split <;> rfl

theorem readVar (ρ : PureEnv) (x : Nat) : evalPureAtom ρ (.var x) = ρ.lookup? x := rfl

theorem srcStep (c : Plan) (ds : Table) (i r y : Nat) (xs : List AnfAtom) (a : AnfAtom)
    (indep : ¬atomTouchesVar r a = true) (ρ : PureEnv) :
    evalPureExp (i+2) ds ρ [] (.letVal r (.directCall c.self xs)
      (.letVal y (c.apply a (.var r)) (.ret (.var y)))) =
    combine c (evalPureAtom ρ a) ((evalPureAtoms ρ xs).bind (invoke ds i c.self)) := by
  rw [evalPureExp,direct]
  cases i with
  | zero =>
    cases evalPureAtoms ρ xs <;> simp only [Option.bind_none,Option.bind_some,invoke_zero]
    all_goals unfold combine; split <;> rfl
  | succ i =>
    cases (evalPureAtoms ρ xs).bind (invoke ds (i+1) c.self) with
    | none => dsimp only; unfold combine; split <;> rfl
    | some v =>
      have read : evalPureAtom (ρ.bind r v) a = evalPureAtom ρ a := by
        cases a
        · simp [atomTouchesVar] at indep
          simp [evalPureAtom,lookup_bind,indep]
        · rfl
      dsimp only
      rw [evalPureExp,apply_eval,read]
      simp only [readVar,lookup_bind,ite_true]
      cases h : combine c (evalPureAtom ρ a) (some v) <;>
        simp [evalPureExp,evalPureAtom,lookup_bind]

theorem dstStep (h : Fits c acc ρ σ) (os : Table) (j : Nat) {a : AnfAtom} {xs : List AnfAtom}
    (ha : small c a = true) (hs : xs.all (small c) = true) :
    evalPureExp (j+2) os σ [] (backedge c acc.isSome a xs) =
      match evalPureAtom ρ a with
      | some (.scalar b) =>
        (c.calc (acc.getD c.seed) b).bind fun v =>
          (evalPureAtoms ρ xs).bind fun vs => invoke os j c.worker (.scalar v :: vs)
      | _ => none := by
  rw [backedge,evalPureExp,apply_eval,h.front,← h.atom ha]
  cases evalPureAtom ρ a with
  | none => rfl
  | some x =>
    cases x <;> try rfl
    rename_i b
    simp only [combine,Option.bind_some,act]
    cases hv : c.calc (acc.getD c.seed) b with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      rw [tail,direct,evalPureAtoms,← (h.temp _).args hs]
      simp only [evalPureAtom,lookup_bind,ite_true]
      cases evalPureAtoms ρ xs <;> rfl

theorem swap_step (law : unit? c.op = some c.unit) (i y : Nat) (ρ : PureEnv)
    (a b : AnfAtom) :
    evalPureExp i ds ρ [] (.letVal y (c.apply b a) (.ret (.var y))) =
    evalPureExp i ds ρ [] (.letVal y (c.apply a b) (.ret (.var y))) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [evalPureExp,evalPureExp]
    cases i with
    | zero => rfl
    | succ i =>
      rw [apply_eval,apply_eval]
      have symm (x y : Option PureVal) : combine c x y = combine c y x := by
        cases x with
        | none => cases y with
          | none => rfl
          | some v => cases v <;> rfl
        | some v =>
          cases y with
          | none => cases v <;> rfl
          | some w =>
            cases v <;> cases w <;> first | rfl | simp [combine, act, Plan.calc, Nat.add_comm, commutative law]
      rw [symm (evalPureAtom ρ b)]

theorem site_ok {r : Nat} {xs : List AnfAtom} {e : AnfExp}
    (law : unit? c.op = some c.unit) (hs : (site c r xs e).isSome = true) :
    ∃ y a, (∀ ds i ρ, evalPureExp i ds ρ [] e =
      evalPureExp i ds ρ [] (.letVal y (c.apply a (.var r)) (.ret (.var y)))) ∧
      (site c r xs e).getD (.scalar 0) = a ∧ small c a = true ∧
      ¬atomTouchesVar r a = true ∧ xs.all (small c) = true := by
  generalize he : site c r xs e = res at hs ⊢
  unfold site at he
  split at he <;> try (subst res; contradiction)
  split at he <;> try (subst res; contradiction)
  rename_i y rhs z rep h
  obtain ⟨eq,hxs,_⟩ := h
  subst z
  have strip (ds : Table) (i : Nat) (ρ : PureEnv) :
      evalPureExp i ds ρ [] (.letVal y rhs (.ret (.var y)) rep) =
      evalPureExp i ds ρ [] (.letVal y rhs (.ret (.var y))) := by cases i <;> rfl
  simp only [strip]
  dsimp only at he
  split at he
  · rename_i h
    obtain ⟨heq,ha,hr⟩ := h
    subst res
    exact ⟨y,operand true rhs,fun ds i ρ =>
      congrArg (fun t => evalPureExp i ds ρ [] (.letVal y t (.ret (.var y)))) heq,
      rfl,ha,hr,hxs⟩
  split at he <;> try (subst res; contradiction)
  rename_i h
  obtain ⟨heq,ha,hr⟩ := h
  subst res
  exact ⟨y,operand false rhs,fun ds i ρ =>
    (congrArg (fun t => evalPureExp i ds ρ [] (.letVal y t (.ret (.var y)))) heq).trans
      (swap_step law i y ρ _ _),rfl,ha,hr,hxs⟩

theorem recurse (law : unit? c.op = some c.unit) (calls : Calls c ds os fw i j)
    (h : Fits c acc ρ σ) {r : Nat} {xs : List AnfAtom} {e : AnfExp}
    (hs : (site c r xs e).isSome = true) :
    Dir fw (post c acc (evalPureExp (i+2) ds ρ [] (.letVal r (.directCall c.self xs) e)))
      (evalPureExp (j+2) os σ [] (backedge c acc.isSome ((site c r xs e).getD (.scalar 0)) xs)) := by
  obtain ⟨y,a,he,hget,ha,hr,hxs⟩ := site_ok law hs
  have orig : evalPureExp (i+2) ds ρ [] (.letVal r (.directCall c.self xs) e) =
      evalPureExp (i+2) ds ρ [] (.letVal r (.directCall c.self xs)
        (.letVal y (c.apply a (.var r)) (.ret (.var y)))) := by
    rw [evalPureExp,evalPureExp]
    split
    · exact he _ _ _
    · rfl
  rw [orig]
  rw [hget,srcStep _ _ _ _ _ _ _ hr,dstStep h os j ha hxs]
  cases evalPureAtom ρ a with
  | none => cases acc <;> exact same _ _
  | some x =>
    cases x <;> try (cases acc <;> exact same _ _)
    rw [combine_assoc law]
    rename_i b
    dsimp only
    cases c.calc (acc.getD c.seed) b <;> try exact same _ _
    cases evalPureAtoms ρ xs with
    | none => exact same _ _
    | some vs => exact calls.worker _ vs

def Edit (c : Plan) (ds os : Table) (fw : Bool) (i j : Nat) :=
  ∀ acc ρ σ e, Fits c acc ρ σ → valid c e = true →
    Dir fw (post c acc (evalPureExp i ds ρ [] e))
      (evalPureExp j os σ [] (rewrite c acc.isSome e))

def Enough (fw : Bool) (n i j : Nat) :=
  if fw then i ≤ n ∧ i < j else j ≤ n ∧ j < i

theorem edited {n : Nat} (law : unit? c.op = some c.unit)
    (limit : Enough fw n i j) (calls : ∀ a b, Enough fw n a b → Calls c ds os fw a b)
    (rhs : RhsOk c ds os fw i j) (ih : Edit c ds os fw i j) :
    Edit c ds os fw (i+1) (j+1) := by
  intro acc ρ σ e fit ok
  cases e <;> try contradiction
  case ret a =>
    rw [rewrite,evalPureExp,fit.atom ok]
    cases acc with
    | none => exact same _ _
    | some z =>
      cases j with
      | zero => cases fw <;> simp [Enough,Dir,evalPureExp,evalPureRhs] at limit ⊢
      | succ j =>
        simp only [Option.isSome_some,ite_true,evalPureExp,apply_eval,readVar,fit.2 z rfl,combine,post]
        cases (evalPureAtom σ a).bind (act c z) <;>
          simp [evalPureExp,evalPureAtom,lookup_bind] <;> exact same _ _
  case letVal x r e rep =>
    rw [valid] at ok
    rw [rewrite]
    cases hr : selfArgs c.self r with
    | some xs =>
      rw [hr] at ok
      have eq : r = .directCall c.self xs := by
        cases r <;> simp [selfArgs] at hr
        rw [hr.1,hr.2]
      subst r
      cases i <;> cases j
      case succ.succ =>
        have strip (i : Nat) : evalPureExp (i+1) ds ρ [] (.letVal x (.directCall c.self xs) e rep) =
            evalPureExp (i+1) ds ρ [] (.letVal x (.directCall c.self xs) e) := by rw [evalPureExp,evalPureExp]
        rw [strip]
        apply recurse law (calls _ _ (by cases fw <;> simp [Enough] at limit ⊢ <;> omega)) fit ok
      all_goals
        cases fw <;> cases acc <;> simp [Enough,Dir,evalPureExp,evalPureRhs,backedge,post] at limit ⊢
    | none =>
      simp only [hr,Bool.and_eq_true,decide_eq_true_eq] at ok
      have step := bind (rhs.2 _ _ _ _ fit ok.1.2)
        (fun v => post c acc (evalPureExp i ds (ρ.bind x v) [] e))
        (fun v => evalPureExp j os (σ.bind x v) [] (rewrite c acc.isSome e))
        (fun v => ih _ _ _ _ (fit.extend ok.1.1 v) ok.2)
      dsimp only
      rw [evalPureExp,evalPureExp]
      cases hx : evalPureRhs i ds ρ r <;> cases hy : evalPureRhs j os σ r <;>
        rw [hx,hy] at step <;> first | exact step | cases acc <;> exact step
  case ifScalar a t e =>
    simp only [valid,Bool.and_eq_true] at ok
    rw [rewrite,evalPureExp,evalPureExp,fit.atom ok.1.1]
    split
    · split
      · exact ih _ _ _ _ fit ok.1.2
      · exact ih _ _ _ _ fit ok.2
    · cases acc <;> exact same _ _
  case cases x as d =>
    simp only [valid.eq_def c (.cases x as d),Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [rewrite.eq_def c _ (.cases x as d),evalPureExp.eq_def (i+1),
      evalPureExp.eq_def (j+1),fit.1 _ ok.1.1]
    cases σ.lookup? x with
    | none => cases acc <;> exact same _ _
    | some v =>
      have h := edit_match ok.1.2 acc.isSome v
      cases he : findMatchingPureAlt v as with
      | none =>
        rw [he] at h
        simp only [he,h]
        cases d with
        | none => cases acc <;> exact same _ _
        | some e => exact ih _ _ _ _ fit ok.2
      | some p =>
        rcases p with ⟨ps,vs,e⟩
        rw [he] at h
        dsimp only at h
        simp only [he,h.1]
        exact ih _ _ _ _ (fit.many h.2.1 vs) h.2.2

structure Extension (c : Plan) (ds os : Table) (d : AnfFunDecl) : Prop where
  atSelf : ds[c.self]? = some d
  index : c.worker = ds.length
  shape : os = install ds d c
  params : d.params.all (fun p => p.1 < c.acc) = true
  body : valid c d.body = true
  safe : ds.all (fun a => closed c.worker a.body) = true
  law : unit? c.op = some c.unit

variable {d : AnfFunDecl}

theorem invoke_some {f : Nat} (get : ds[f]? = some d) (i : Nat) (xs : List PureVal) :
    invoke ds i f xs = if d.params.length == xs.length then
        evalPureExp i ds (PureEnv.bindMany [] (d.params.map Prod.fst) xs) [] d.body
      else none := by simp only [invoke,evalPureModule,get]

theorem Extension.run (h : Extension c ds os d)
    (sameBody : SafeExp c ds os fw i j) (changed : Edit c ds os fw i j) :
    Calls c ds os fw i j := by
  have hw : os[c.worker]? = some (lowered c d true) := by
    rw [h.shape,install,h.index,List.getElem?_append_right (by simp)]
    simp
  have self := List.getElem?_eq_some_iff.mp h.atSelf
  have ps : ∀ x ∈ d.params.map Prod.fst, x < c.acc := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact of_decide_eq_true (List.all_eq_true.mp h.params p hp)
  constructor
  · intro f hf vs
    rw [h.index] at hf
    have elem : os[f]? = if c.self = f then some (lowered c d false) else ds[f]? := by
      rw [h.shape,install,List.getElem?_append_left (by simpa)]
      simp [List.getElem?_set,self.choose]
    by_cases eq : c.self = f
    · subst f
      rw [ite_eq_left rfl] at elem
      rw [invoke_some h.atSelf,invoke_some elem]
      simp only [lowered,Bool.false_eq_true,ite_false]
      split
      · exact changed none _ _ _ ⟨fun _ _ => rfl,by simp⟩ h.body
      · exact same _ _
    · rw [ite_eq_right eq] at elem
      have hd := List.getElem?_eq_getElem hf
      rw [invoke_some hd,invoke_some (elem.trans hd)]
      split
      · exact sameBody _ [] _ (List.all_eq_true.mp h.safe _ (List.getElem_mem hf)) (by simp)
      · exact same _ _
  · intro a vs
    rw [invoke_some h.atSelf,invoke_some hw]
    simp only [lowered,ite_true,List.length_cons,beq_iff_eq,Nat.succ.injEq,List.map_cons]
    split
    · have init : Fits c (some a) [] [(c.acc,.scalar a)] := by
        constructor
        · intro x hx
          change _ = PureEnv.lookup? (PureEnv.bind [] c.acc (.scalar a)) x
          rw [lookup_bind,ite_eq_right (by omega)]
        · intro b he
          cases he
          simp [PureEnv.lookup?]
      exact changed _ _ _ _ (init.many ps vs) h.body
    · exact same _ _

def Sim (c : Plan) (ds os : Table) (fw : Bool) (i j : Nat) :=
  Calls c ds os fw i j ∧ SafeExp c ds os fw i j ∧ RhsOk c ds os fw i j ∧ Edit c ds os fw i j

theorem post_none (c : Plan) (a : Option UInt64) : post c a none = none := by cases a <;> rfl

theorem zero_left (c : Plan) (ds os : Table) (j : Nat) : Sim c ds os true 0 j := by
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩ <;> intros <;>
    simp [Dir,SafeExp,Edit,evalPureExp,evalPureRhs,invoke_zero,post_none]

theorem zero_right (c : Plan) (ds os : Table) (i : Nat) : Sim c ds os false i 0 := by
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩,?_⟩ <;> intros <;>
    simp [Dir,SafeExp,Edit,evalPureExp,evalPureRhs,invoke_zero]

theorem simulation (h : Extension c ds os d) (fw : Bool) (n : Nat) :
    ∀ i j, Enough fw n i j → Sim c ds os fw i j := by
  induction n with
  | zero =>
    intro i j lim
    cases fw <;> simp [Enough] at lim
    · rw [lim.1]; exact zero_right ..
    · rw [lim.1]; exact zero_left ..
  | succ n ih =>
    intro i j lim
    cases i with
    | zero =>
      cases fw
      · simp [Enough] at lim
      · exact zero_left ..
    | succ i =>
      cases j with
      | zero =>
        cases fw
        · exact zero_right ..
        · simp [Enough] at lim
      | succ j =>
        have small : Enough fw n i j := by cases fw <;> simpa [Enough] using lim
        obtain ⟨calls,exp,rhs,edit⟩ := ih i j small
        have se := unchanged calls rhs exp
        have ed := edited h.law small (fun x y l => (ih x y l).1) rhs edit
        exact ⟨h.run se ed,se,rhsOk calls,ed⟩

def EquivAt (ds os : Table) (f : Nat) :=
  f < os.length ∧ ∀ xs v, (∃ i, invoke ds i f xs = some v) ↔ (∃ j, invoke os j f xs = some v)

theorem Extension.equiv (h : Extension c ds os d) {f : Nat} (hf : f < ds.length) :
    EquivAt ds os f := by
  refine ⟨by rw [h.shape]; simp [install]; omega,?_⟩
  have lt : f < c.worker := h.index ▸ hf
  intro xs v
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i+1,(simulation h true i i (i+1) (by simp [Enough])).1.orig f lt xs v hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨j+1,(simulation h false j (j+1) j (by simp [Enough])).1.orig f lt xs v hj⟩

theorem one (ds : Table) (f k : Nat) (hf : f < ds.length) : EquivAt ds (tryOne ds k) f := by
  have unchanged : EquivAt ds ds f := ⟨hf,fun _ _ => Iff.rfl⟩
  unfold tryOne
  simp only [Id.run, pure]
  split <;> try exact unchanged
  rename_i d hd
  split <;> try exact unchanged
  split <;> try exact unchanged
  rename_i op hop
  split <;> try exact unchanged
  rename_i z hz
  split <;> try exact unchanged
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  let c : Plan := ⟨k,ds.length,d.params.length,d.nextFreshId,op.1,z,d.layout,op.2⟩
  exact Extension.equiv (c := c) (d := d) ⟨hd,rfl,rfl,ok.1.1,ok.1.2,ok.2,hz⟩ hf

theorem sweep (ks : List Nat) (ds : Table) (f : Nat) (hf : f < ds.length) :
    EquivAt ds (ks.foldl tryOne ds) f := by
  induction ks generalizing ds with
  | nil => exact ⟨hf,fun _ _ => Iff.rfl⟩
  | cons k ks ih =>
    have hop := one ds f k hf
    have rest := ih _ hop.1
    exact ⟨rest.1,fun xs v => (hop.2 xs v).trans (rest.2 xs v)⟩

end TailModMonoid

open TailModMonoid

/-- A dynamic apply prevents installing even the first worker. Check
closure once and keep the original order of potential recursive sites. -/
private def candidates (ds : Table) : List Nat :=
  let n := ds.length
  if ds.all (fun d => closed n d.body) then
    ds.zipIdx.filterMap fun (d,i) =>
      if d.params.length ≤ 4 && (choose i d.body).isSome then some i else none
  else []

/-- Use only the original indices as candidates. A refused declaration
    stays in place, including its layout and calling convention. -/
def tailModMonoid (m : AnfModule) : AnfModule :=
  if m.entryFunc < m.funcs.length then
    { m with funcs := (candidates m.funcs).foldl tryOne m.funcs }
  else m

theorem tailModMonoid_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔ (∃ j, evalPureModule j (tailModMonoid m) xs = some v) := by
  unfold tailModMonoid
  split
  · exact (sweep _ _ _ (by assumption)).2 xs v
  · rfl
