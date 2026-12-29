-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.UnboxContify
import Sinter.Perceus.TailModMonoid

set_option autoImplicit false
namespace Sinter.Perceus.SpecConstr
open UnboxContify TailModMonoid

/-!
A pattern describes just the head of each argument. The same interface is
used by procedures and lexical joins. A field is always an ordinary slot,
even if we also know the constructor of the field at a particular call.
-/

inductive Slot where
  | pass (x : Nat)
  | lit (n : UInt64)
  | box (t : UInt16) (fields : List Nat)
  deriving DecidableEq, Repr

abbrev Pattern := List Slot

def Slot.names : Slot → List Nat
  | .pass x => [x]
  | .lit _ => []
  | .box _ xs => xs

def Slot.rep : Slot → Rep
  | .pass x => .atom (.var x)
  | .lit n => .atom (.scalar n)
  | .box t xs => .box t (xs.map .var)

def names (p : Pattern) := p.flatMap Slot.names

def scope : Scope → List Nat → Pattern → Scope
  | s, x::xs, a::p => scope ((x,a.rep)::s) xs p
  | s, _, _ => s

def read (s : Scope) : AnfAtom → Option Rep
  | .var x => UnboxContify.get s x
  | .scalar n => some (.atom (.scalar n))

def flatten (s : Scope) : Pattern → List AnfAtom → Option (List AnfAtom)
  | [], [] => some []
  | .pass _ :: ps, a::as => do return (← arg s a) :: (← flatten s ps as)
  | .lit n :: ps, a::as => do
    let .atom (.scalar m) ← read s a | none
    if n = m then flatten s ps as else none
  | .box t xs :: ps, a::as => do
    let .box u fs ← read s a | none
    if t = u ∧ xs.length = fs.length then return fs ++ (← flatten s ps as)
    else none
  | _, _ => none

inductive Matches : Pattern → List PureVal → List PureVal → Prop where
  | nil : Matches [] [] []
  | pass {p vs ws} (x v) : Matches p vs ws → Matches (.pass x :: p) (v::vs) (v::ws)
  | lit {p vs ws} (n) : Matches p vs ws → Matches (.lit n :: p) (.scalar n :: vs) ws
  | box {p vs ws} (t) {xs : List Nat} {fs : List PureVal} :
      xs.length = fs.length → Matches p vs ws →
      Matches (.box t xs :: p) (.ctor t fs :: vs) (fs ++ ws)

variable {s : Scope} {ρ σ : PureEnv} {p : Pattern} {vs ws : List PureVal}

theorem read_ok (hs : Valid s ρ σ) {a r} (h : read s a = some r) :
    ∃ v, evalPureAtom ρ a = some v ∧ r.read σ = some v := by
  cases a with
  | var => exact hs _ _ h
  | scalar => cases h; exact ⟨_,rfl,rfl⟩

theorem eval_append {as bs : List AnfAtom} (ha : evalPureAtoms σ as = some vs)
    (hb : evalPureAtoms σ bs = some ws) : evalPureAtoms σ (as ++ bs) = some (vs ++ ws) := by
  induction as generalizing vs with
  | nil => cases ha; exact hb
  | cons a as ih =>
    rw [evalPureAtoms] at ha
    split at ha <;> try contradiction
    next hv ht => cases ha; rw [List.cons_append,evalPureAtoms,hv,ih ht]; rfl

theorem flatten_ok (hs : Valid s ρ σ) {as bs} (h : flatten s p as = some bs) :
    ∃ vs ws, evalPureAtoms ρ as = some vs ∧ evalPureAtoms σ bs = some ws ∧ Matches p vs ws := by
  induction p generalizing as bs with
  | nil => cases as <;> cases h; exact ⟨_,_,rfl,rfl,.nil⟩
  | cons a p ih =>
    cases as with
    | nil => cases a <;> contradiction
    | cons b as =>
      cases a <;> rw [flatten] at h
      case pass x =>
        simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
        obtain ⟨_,ha,_,ht,rfl⟩ := h
        obtain ⟨v,hv,hw⟩ := arg_ok hs ha
        obtain ⟨vs,ws,he,hf,hm⟩ := ih ht
        exact ⟨_,_,by rw [evalPureAtoms,hv,he],by rw [evalPureAtoms,hw,hf],.pass x v hm⟩
      case lit n =>
        obtain ⟨r,hr,hrun⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,hv,hw⟩ := read_ok hs hr
        split at hrun <;> try contradiction
        split at hrun <;> try contradiction
        next eq =>
          subst n
          cases hw
          obtain ⟨vs,ws,he,hf,hm⟩ := ih hrun
          exact ⟨_,_,by rw [evalPureAtoms,hv,he],hf,.lit _ hm⟩
      case box t xs =>
        obtain ⟨r,hr,hrun⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨v,hv,hw⟩ := read_ok hs hr
        split at hrun <;> try contradiction
        split at hrun <;> try contradiction
        next eq =>
          obtain ⟨rfl,hl⟩ := eq
          obtain ⟨fs,hfs,rfl⟩ := Option.map_eq_some_iff.mp hw
          simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hrun
          obtain ⟨_,ht,rfl⟩ := hrun
          obtain ⟨vs,ws,he,hf,hm⟩ := ih ht
          exact ⟨_,_,by rw [evalPureAtoms,hv,he],eval_append hfs hf,
            .box _ (hl.trans (vals_len hfs)) hm⟩

theorem Matches.lengths (h : Matches p vs ws) :
    p.length = vs.length ∧ (names p).length = ws.length := by
  induction h <;> simp_all [names,Slot.names]

theorem Matches.enter (h : Matches p vs ws) (hs : Valid s ρ σ)
    {xs : List Nat} (len : xs.length = p.length)
    (args : evalPureAtoms σ ((names p).map .var) = some ws) :
    Valid (scope s xs p) (ρ.bindMany xs vs) σ := by
  induction h generalizing s ρ xs with
  | nil => cases xs <;> first | exact hs | contradiction
  | pass x v _ ih =>
    cases xs <;> try contradiction
    simp only [names,List.flatMap_cons,Slot.names,List.singleton_append,List.map_cons] at args
    rw [evalPureAtoms] at args
    split at args <;> try contradiction
    next hx ht => cases args; exact ih (shadow hs (r := .atom (.var x)) hx) (Nat.succ.inj len) ht
  | lit n _ ih =>
    cases xs <;> try contradiction
    exact ih (shadow hs (r := .atom (.scalar n)) rfl) (Nat.succ.inj len) args
  | @box p vs ws t ys fs hl _ ih =>
    cases xs <;> try contradiction
    have cut {as bs : List AnfAtom} (hlen : as.length = fs.length)
        (he : evalPureAtoms σ (as ++ bs) = some (fs ++ ws)) :
        evalPureAtoms σ as = some fs ∧ evalPureAtoms σ bs = some ws := by
      clear hl args
      induction as generalizing fs with
      | nil => cases fs <;> first | exact ⟨rfl,he⟩ | contradiction
      | cons a as tail =>
        cases fs with
        | nil => contradiction
        | cons v fs =>
          rw [List.cons_append,evalPureAtoms,List.cons_append] at he
          split at he <;> try contradiction
          next hv ht =>
            cases he
            obtain ⟨ha,hb⟩ := tail (Nat.succ.inj hlen) ht
            exact ⟨by rw [evalPureAtoms,hv,ha],hb⟩
    simp only [names,List.flatMap_cons,Slot.names,List.map_append] at args
    obtain ⟨hy,ht⟩ := cut (by rw [List.length_map,hl]) args
    exact ih (shadow hs (r := .box t (ys.map .var)) (by rw [Rep.read,hy]; rfl)) (Nat.succ.inj len) ht

def ready (s : Scope) (xs : List Nat) (p : Pattern) : Bool :=
  xs.length == p.length && decide (names p).Nodup && (names p).all (fresh s)

theorem weaken (hs : Valid s ρ σ) {xs : List Nat} (hf : xs.all (fresh s) = true)
    (us : List PureVal) : Valid s ρ (σ.bindMany xs us) := by
  induction xs generalizing σ us with
  | nil => exact hs
  | cons x xs ih =>
    cases us with
    | nil => exact hs
    | cons v us =>
      obtain ⟨hx,ht⟩ := Bool.and_eq_true _ _ |>.mp (List.all_cons .. ▸ hf)
      refine ih (σ := σ.bind x v) ?_ ht us
      intro y r hr
      obtain ⟨w,hw,hw'⟩ := hs y r hr
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hr
      have h := List.all_eq_true.mp hx a (List.mem_of_find?_eq_some ha)
      refine ⟨w,hw,?_⟩
      cases e : a.2 <;> rw [e] at hw' h <;> simp only [Bool.not_eq_true'] at h
      · rw [Rep.read,atom_bind _ _ _ _ h]; exact hw'
      · rw [Rep.read,atoms_bind _ _ _ _ h]; exact hw'

theorem enter_ok (hs : Valid s ρ σ) {xs : List Nat} (hr : ready s xs p = true)
    (hm : Matches p vs ws) :
    Valid (scope s xs p) (ρ.bindMany xs vs) (σ.bindMany (names p) ws) := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at hr
  exact hm.enter (weaken hs (List.all_eq_true.mpr hr.2) ws) hr.1.1
    (fields_read _ _ _ hr.1.2 hm.lengths.2)

/-! Compile calls against a fixed table. The generic slots retain their
original indices. Join points have a single calling convention per id. -/

abbrev Key := Nat × Pattern

structure Config where
  limit : Nat
  keys : List Key := []
  joins : List Key := []

def route (s : Scope) (f : Nat) (as : List AnfAtom) :
    Nat → List Key → Option (Nat × List AnfAtom)
  | _, [] => do return (f,← args s as)
  | n, (g,q)::qs =>
    match if f = g then flatten s q as else none with
    | some bs => some (n,bs)
    | none => route s f as (n+1) qs

def edge (c : Config) (s : Scope) (f : Nat) (as : List AnfAtom) :=
  if f < c.limit then route s f as c.limit c.keys else none

def jumpArgs (c : Config) (s : Scope) (k : Nat) (as : List AnfAtom) :=
  match c.joins.lookup k with
  | none => args s as
  | some q => flatten s q as

def joinParams (c : Config) (s : Scope) (k : Nat) (xs : List Nat) :
    Option (List Nat × Scope) := do
  match c.joins.lookup k with
  | none => return (xs,← extend s xs)
  | some q => if ready s xs q then some (names q,scope s xs q) else none

/-- A call can take several boxes and inspect just one. Keep the other
producers physical. Check both tag and arity before proposing a field vector. -/
def consumes (x : Nat) (t : UInt16) (width : Nat) (as : List AnfAtom) (p : Pattern) : Bool :=
  (as.zip p).any fun
    | (.var y,.box u fields) => x == y && t == u && width == fields.length
    | _ => false

mutual
def feeds (c : Config) (x : Nat) (t : UInt16) (width : Nat) : AnfExp → Bool
  | .letVal y (.atom (.var z)) b =>
    if x == z then feeds c y t width b else x != y && feeds c x t width b
  | .letVal y r b =>
    let here := match r with
      | .directCall f as => c.keys.any fun (g,p) => g == f && consumes x t width as p
      | _ => false
    here || (x != y && feeds c x t width b)
  | .jp _ _ a b | .ifScalar _ a b => feeds c x t width a || feeds c x t width b
  | .cases _ as d => feedsAlts c x t width as ||
    match d with | some e => feeds c x t width e | none => false
  | .tailCall f as => c.keys.any fun (g,p) => g == f && consumes x t width as p
  | .jmp k as => (c.joins.lookup k).any (consumes x t width as)
  | _ => false
def feedsAlts (c : Config) (x : Nat) (t : UInt16) (width : Nat) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ e :: as => feeds c x t width e || feedsAlts c x t width as
end

def producer (c : Config) (x : Nat) (r : AnfRhs) (body : AnfExp) : Bool :=
  match r with
  | .ctorBox t fs => !(c.keys.isEmpty && c.joins.isEmpty) && feeds c x t fs.length body
  | _ => false

def action (c : Config) (s : Scope) (elim : Bool) : AnfRhs → Option Action
  | .directCall f as => do
    let (g,bs) ← edge c s f as
    return .emit (.directCall g bs)
  | .ctorBox t fs => do
    let bs ← args s fs
    if elim then return .forward (.box t bs) else return .emit (.ctorBox t bs)
  | .atom a => do return .forward (← read s a)
  | r => plan [] s false r

def arm (visit : Scope → AnfExp → Option AnfExp) (s : Scope) : AnfAlt → Option AnfAlt
  | .mk tag sc xs b => do
    let s' ← extend s xs
    return .mk tag sc xs (← visit s' b)

def scalarArm (n : UInt64) : List AnfAlt → Option AnfExp
  | [] => none
  | .mk tag sc xs b :: rest =>
    if sc && n == tag.toUInt64 && xs.isEmpty then some b else scalarArm n rest

def lower (c : Config) : Nat → Scope → AnfExp → Option AnfExp
  | 0, _, _ => none
  | b+1, s, e =>
    let visit := lower c b
    match e with
    | .ret a => do return .ret (← arg s a)
    | .tailCall f as => do
      let (g,bs) ← edge c s f as
      return .tailCall g bs
    | .jmp k as => do return .jmp k (← jumpArgs c s k as)
    | .jp k xs body e => do
      let (ys,s') ← joinParams c s k xs
      return .jp k ys (← visit s' body) (← visit s e)
    | .ifScalar a l r => do
      match ← arg s a with
      | .scalar n => if n < 0x8000000000000000 then visit s (if n != 0 then l else r) else none
      | .var x => return .ifScalar (.var x) (← visit s l) (← visit s r)
    | .letVal x r body => do
      match ← action c s (producer c x r body) r with
      | .forward rep => visit ((x,rep)::s) body
      | .emit rhs =>
        if fresh s x then return .letVal x rhs (← visit ((x,.atom (.var x))::s) body)
        else none
    | .cases x as d => do
      match ← UnboxContify.get s x with
      | .box t fs =>
        match selectArm t fs.length as with
        | some (ps,body) => visit (alias s ps fs) body
        | none => d.bind (visit s)
      | .atom (.scalar n) => ((scalarArm n as) <|> d).bind (visit s)
      | .atom (.var y) =>
        return .cases y (← as.mapM (arm visit s)) (← lowerDefault visit s d)
    | _ => none

def budget := 256

/-! A successful source evaluation needs at most the same fuel in the
target. In reverse, reserve a block's syntax budget between calls or jumps.
The small side bounds recursion and the large side may have extra fuel. -/

def Bound (fw : Bool) (n base i j : Nat) :=
  if fw then i ≤ n ∧ i ≤ j else j ≤ n ∧ base ≤ i

variable {ds os : Table} {fw : Bool} {n base i j b : Nat} {c : Config}

def Edges (ds os : Table) (fw : Bool) (n base : Nat) (c : Config) :=
  ∀ i j, Bound fw n base i j →
    (∀ f, f < c.limit → ∀ vs, Dir fw (invoke ds i f vs) (invoke os j f vs)) ∧
    ∀ k f p, c.keys[k]? = some (f,p) → ∀ vs ws, Matches p vs ws →
      Dir fw (invoke ds i f vs) (invoke os j (c.limit+k) ws)

theorem route_ok (hs : Valid s ρ σ) {f as g bs start keys}
    (h : route s f as start keys = some (g,bs)) :
    ∃ vs ws, evalPureAtoms ρ as = some vs ∧ evalPureAtoms σ bs = some ws ∧
      ((f = g ∧ vs = ws) ∨ ∃ k p, keys[k]? = some (f,p) ∧ g = start+k ∧ Matches p vs ws) := by
  induction keys generalizing start with
  | nil =>
    obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨_,hv,hw⟩ := args_ok hs ha
    exact ⟨_,_,hv,hw,.inl ⟨rfl,rfl⟩⟩
  | cons a l ih =>
    rcases a with ⟨f',q⟩
    rw [route] at h
    split at h
    next ha =>
      split at ha <;> try contradiction
      next eq =>
        subst f'
        cases h
        obtain ⟨_,_,hv,hw,hm⟩ := flatten_ok hs ha
        exact ⟨_,_,hv,hw,.inr ⟨0,q,rfl,rfl,hm⟩⟩
    next =>
      obtain ⟨_,_,hv,hw,hm⟩ := ih h
      refine ⟨_,_,hv,hw,hm.imp_right ?_⟩
      rintro ⟨k,q,hk,eq,hm⟩
      exact ⟨k+1,q,hk,by omega,hm⟩

theorem edge_ok (calls : Edges ds os fw n base c) (hs : Valid s ρ σ)
    (hf : Bound fw n base i j) {f as g bs} (h : edge c s f as = some (g,bs)) :
    Dir fw (evalPureRhs (i+1) ds ρ (.directCall f as))
      (evalPureRhs (j+1) os σ (.directCall g bs)) := by
  unfold edge at h
  split at h <;> try contradiction
  next lt =>
    obtain ⟨_,_,hv,hw,hm⟩ := route_ok hs h
    rw [direct,direct,hv,hw]
    rcases hm with ⟨rfl,rfl⟩ | ⟨k,p,hk,rfl,hm⟩
    · exact (calls _ _ hf).1 _ lt _
    · exact (calls _ _ hf).2 k _ _ hk _ _ hm

def Step (ds os : Table) (fw : Bool) (ρ σ : PureEnv) (i j : Nat) (r : AnfRhs) : Action → Prop
  | .emit q => Dir fw (evalPureRhs (i+1) ds ρ r) (evalPureRhs (j+1) os σ q)
  | .forward rep => ∃ v, evalPureRhs (i+1) ds ρ r = some v ∧ rep.read σ = some v

theorem action_ok (hs : Valid s ρ σ) (calls : Edges ds os fw n base c)
    (hf : Bound fw n base i j) {elim r a} (ha : action c s elim r = some a) :
    Step ds os fw ρ σ i j r a := by
  cases r
  case directCall =>
    obtain ⟨⟨g,bs⟩,he,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    exact edge_ok calls hs hf he
  case atom a =>
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨v,hv,hw⟩ := read_ok hs hb
    exact ⟨v,by rw [evalPureRhs,hv],hw⟩
  all_goals rw [action] at ha <;> try (intros; contradiction)
  all_goals try rw [plan] at ha
  all_goals try contradiction
  case prim =>
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ha
    obtain ⟨_,h₁,_,h₂,rfl⟩ := ha
    obtain ⟨_,h₃,h₄⟩ := arg_ok hs h₁
    obtain ⟨_,h₅,h₆⟩ := arg_ok hs h₂
    rw [Step,evalPureRhs,evalPureRhs,h₃,h₄,h₅,h₆]
    exact same _ _
  case ctorBox t fs =>
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    split at h <;> cases h
    · exact ⟨.ctor t vs,by rw [evalPureRhs,hv]; rfl,by rw [Rep.read,hv']; rfl⟩
    · rw [Step,evalPureRhs,evalPureRhs,hv,hv']
      exact same _ _
  case projField x k =>
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨v,hv,hv'⟩ := hs x p hp
    split at h <;> try contradiction
    next t fs =>
      obtain ⟨a,hb,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨vs,he,rfl⟩ := Option.map_eq_some_iff.mp hv'
      have eq := projection he hb
      have hl := vals_len he
      have hk := (List.getElem?_eq_some_iff.mp hb).choose
      have hw := List.getElem?_eq_getElem (l := vs) (i := k) (by omega)
      exact ⟨_,by rw [evalPureRhs,hv]; exact hw,eq.symm.trans hw⟩
    next y =>
      cases h
      change σ.lookup? y = some v at hv'
      rw [Step,evalPureRhs,evalPureRhs,hv,hv']
      exact same _ _
  case mkPap | mkArray =>
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    rw [Step,evalPureRhs,evalPureRhs,hv,hv']
    exact same _ _

/-- Relate captured environments at the definition, and use the same
relation at every jump, including recursive jumps under a nested join. -/
def Joins (c : Config) (js ks : List PureJp) : Prop :=
  ∀ k, match js.find? (·.jpId == k), ks.find? (·.jpId == k) with
  | none, none => True
  | some a, some z =>
    ∃ s s' b, b ≤ budget ∧ Valid s a.declEnv z.declEnv ∧
      joinParams c s k a.params = some (z.params,s') ∧
      lower c b s' a.jpBody = some z.jpBody
  | _, _ => False

variable {js ks : List PureJp}

theorem Joins.push (hj : Joins c js ks) {k xs ys s' e out}
    (hs : Valid s ρ σ) (hp : joinParams c s k xs = some (ys,s'))
    (he : lower c b s' e = some out) (hb : b ≤ budget) :
    Joins c (⟨k,xs,ρ,e⟩::js) (⟨k,ys,σ,out⟩::ks) := by
  intro j
  by_cases eq : k = j
  · subst j; simp only [List.find?,beq_self_eq_true,ite_true]; exact ⟨s,s',b,hb,hs,hp,he⟩
  · simpa only [List.find?,beq_eq_false_iff_ne.mpr eq] using hj j

def Blocks (ds os : Table) (fw : Bool) (n base : Nat) (c : Config) (b : Nat) :=
  ∀ s ρ σ js ks e out i j, Valid s ρ σ → Joins c js ks →
    lower c b s e = some out → Bound fw n base i j →
    Dir fw (evalPureExp i ds ρ js e) (evalPureExp j os σ ks out)

def AllBlocks (ds os : Table) (fw : Bool) (n base : Nat) (c : Config) :=
  ∀ b, b ≤ budget → Blocks ds os fw n base c b

theorem jump_ok (prev : AllBlocks ds os fw n base c) (hs : Valid s ρ σ)
    (hj : Joins c js ks) {k as bs} (ha : jumpArgs c s k as = some bs)
    (hf : Bound fw n base i j) :
    Dir fw (evalPureExp (i+1) ds ρ js (.jmp k as)) (evalPureExp (j+1) os σ ks (.jmp k bs)) := by
  have h := hj k
  rw [evalPureExp,evalPureExp]
  cases h₁ : js.find? (·.jpId == k) <;> cases h₂ : ks.find? (·.jpId == k) <;>
    rw [h₁,h₂] at h <;> try contradiction
  · exact same _ _
  obtain ⟨s₀,s',b,hb,h₀,hp,he⟩ := h
  unfold jumpArgs at ha
  unfold joinParams at hp
  split at ha
  next eq =>
    rw [eq] at hp
    obtain ⟨_,hxs,hp⟩ := Option.bind_eq_some_iff.mp hp
    simp only [pure,Option.some.injEq,Prod.mk.injEq] at hp
    obtain ⟨vs,hv,hw⟩ := args_ok hs ha
    simp only [hv,hw,← hp.1]
    split
    next hl =>
      rw [← hp.2] at he
      exact prev _ hb _ _ _ _ _ _ _ _ _ (extend_ok h₀ hxs (beq_iff_eq.mp hl)) hj he hf
    next => exact same _ _
  next p eq =>
    simp only [eq] at hp
    split at hp <;> try contradiction
    next hr =>
      obtain ⟨vs,ws,hv,hw,hm⟩ := flatten_ok hs ha
      obtain ⟨hy,heq⟩ := Prod.mk.inj (Option.some.inj hp)
      rw [← heq] at he
      have hl := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp
        (Bool.and_eq_true _ _ |>.mp hr).1).1
      simp only [hv,hw,← hy,hl,hm.lengths.1,hm.lengths.2,beq_self_eq_true,ite_true]
      exact prev _ hb _ _ _ _ _ _ _ _ _ (enter_ok h₀ hr hm) hj he hf

def arms (i : Nat) (ds : Table) (ρ : PureEnv) (js : List PureJp)
    (v : PureVal) (as : List AnfAlt) (d : Option AnfExp) :=
  match findMatchingPureAlt v as with
  | some (ps,vs,e) => evalPureExp i ds (ρ.bindMany ps vs) js e
  | none => d.bind (evalPureExp i ds ρ js)

theorem case_read {x v} (hx : ρ.lookup? x = some v)
    (i : Nat) (ds : Table) (js : List PureJp) (as : List AnfAlt) (d : Option AnfExp) :
    evalPureExp (i+1) ds ρ js (.cases x as d) = arms i ds ρ js v as d := by
  rw [evalPureExp.eq_def]
  simp only [hx,arms]
  cases d <;> cases findMatchingPureAlt v as <;> rfl

theorem scalar_ok (u : UInt64) (as : List AnfAlt) :
    findMatchingPureAlt (.scalar u) as = (scalarArm u as).map (fun e => ([],[],e)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk tag sc xs e =>
      cases sc <;> simp [findMatchingPureAlt,scalarArm,ih] <;> split <;> rfl

theorem arms_ok (ih : Blocks ds os fw n base c b) (hs : Valid s ρ σ)
    (hj : Joins c js ks) (hf : Bound fw n base i j)
    {as bs : List AnfAlt} {d d' : Option AnfExp}
    (ha : as.mapM (arm (lower c b) s) = some bs)
    (hd : lowerDefault (lower c b) s d = some d') (v : PureVal) :
    Dir fw (arms i ds ρ js v as d) (arms j os σ ks v bs d') := by
  induction as generalizing bs with
  | nil =>
    cases ha
    cases d with
    | none => cases hd; exact same _ _
    | some e =>
      obtain ⟨e',he,rfl⟩ := Option.map_eq_some_iff.mp hd
      exact ih _ _ _ _ _ _ _ _ _ hs hj he hf
  | cons a as tail =>
    cases a with
    | mk t sc ps e =>
      simp only [List.mapM_cons,arm,Bind.bind,Option.bind_eq_some_iff,pure,
        Option.some.injEq] at ha
      obtain ⟨_,⟨s',he,body,hb,rfl⟩,rest,hr,rfl⟩ := ha
      have ht := tail hr
      unfold arms at ht ⊢
      cases sc <;> cases v <;> try exact ht
      · rename_i tag fs
        by_cases h : (tag == t && ps.length == fs.length) = true
        · simp only [findMatchingPureAlt,h,ite_true]
          exact ih _ _ _ _ _ _ _ _ _ (extend_ok hs he (beq_iff_eq.mp
            ((Bool.and_eq_true _ _).mp h).2)) hj hb hf
        · simpa only [findMatchingPureAlt,h,Bool.false_eq_true,ite_false] using ht
      · rename_i u
        by_cases h : (u == t.toUInt64 && ps.isEmpty) = true
        · simp only [findMatchingPureAlt,h,ite_true]
          have hl := List.isEmpty_iff.mp ((Bool.and_eq_true _ _).mp h).2
          subst ps
          cases he
          exact ih _ _ _ _ _ _ _ _ _ hs hj hb hf
        · simpa only [findMatchingPureAlt,h,Bool.false_eq_true,ite_false] using ht

theorem let_read (i : Nat) (ds : Table) (ρ : PureEnv) (js : List PureJp)
    (x : Nat) (r : AnfRhs) (body : AnfExp) :
    evalPureExp (i+1) ds ρ js (.letVal x r body) =
      (evalPureRhs i ds ρ r).bind (fun v => evalPureExp i ds (ρ.bind x v) js body) := by
  rw [evalPureExp]
  cases evalPureRhs i ds ρ r <;> rfl

theorem let_ok (calls : Edges ds os fw n base c)
    (ih : Blocks ds os fw (n+1) (base+b+1) c b)
    (hs : Valid s ρ σ) (hj : Joins c js ks) {x r e out}
    (h : lower c (b+1) s (.letVal x r e) = some out)
    (hf : Bound fw (n+1) (base+(b+1)+1) (i+1) (j+1)) :
    Dir fw (evalPureExp (i+1) ds ρ js (.letVal x r e)) (evalPureExp (j+1) os σ ks out) := by
  rw [lower] at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  have pred : Bound fw (n+1) (base+b+1) i j := by
    cases fw <;> simp [Bound] at hf ⊢ <;> omega
  rw [let_read]
  cases i with
  | zero => cases fw <;> simp [Bound,Dir,evalPureRhs] at hf ⊢
  | succ i =>
    cases a with
    | emit rhs =>
      dsimp only at h
      split at h <;> try contradiction
      next hx =>
        obtain ⟨body,hb,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rw [let_read]
        apply TailModMonoid.bind _ _ _ (fun v =>
          ih _ _ _ _ _ _ _ _ _ (same_bind hs hx v) hj hb pred)
        cases j with
        | zero =>
          cases fw <;> simp [Bound,Dir,evalPureRhs] at hf ⊢
        | succ j =>
          exact action_ok hs calls (i := i) (j := j)
            (by cases fw <;> simp [Bound] at hf ⊢ <;> omega) ha
    | forward rep =>
      have hr := action_ok hs calls (i := i) (j := j)
        (by cases fw <;> simp [Bound] at hf ⊢ <;> omega) ha
      obtain ⟨v,hv,hr⟩ := hr
      rw [hv]
      exact ih _ _ _ _ _ _ _ _ _ (shadow hs hr) hj h
        (by cases fw <;> simp [Bound] at hf ⊢ <;> omega)

theorem block_step (calls : Edges ds os fw n base c) (prev : AllBlocks ds os fw n base c)
    (b : Nat) (hb : b ≤ budget) : Blocks ds os fw (n+1) (base+b+1) c b := by
  induction b with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ b ih =>
    have le := Nat.le_of_succ_le hb
    specialize ih le
    intro s ρ σ js ks e out i j hs hj h hf
    cases i with
    | zero => cases fw <;> simp [Bound,Dir,evalPureExp] at hf ⊢
    | succ i =>
      cases j with
      | zero => cases fw <;> simp [Bound,Dir,evalPureExp] at hf ⊢
      | succ j =>
        have pred : Bound fw (n+1) (base+b+1) i j := by
          cases fw <;> simp [Bound] at hf ⊢ <;> omega
        have elim : Bound fw (n+1) (base+b+1) i (j+1) := by
          cases fw <;> simp [Bound] at hf ⊢ <;> omega
        have call : Bound fw n base i j := by
          cases fw <;> simp [Bound] at hf ⊢ <;> omega
        cases e
        case letVal => exact let_ok calls ih hs hj h hf
        all_goals rw [lower] at h
        all_goals try contradiction
        case ret =>
          obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨_,hv,hw⟩ := arg_ok hs ha
          rw [evalPureExp,evalPureExp,hv,hw]
          exact same _ _
        case tailCall =>
          obtain ⟨⟨g,bs⟩,he,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          rw [TailModMonoid.tail,TailModMonoid.tail]
          exact edge_ok calls hs call he
        case jmp =>
          obtain ⟨_,ha,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          exact jump_ok prev hs hj ha call
        case jp =>
          simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
          obtain ⟨⟨ys,s'⟩,hp,_,he,_,ht,rfl⟩ := h
          rw [evalPureExp,evalPureExp]
          exact ih _ _ _ _ _ _ _ _ _ hs (hj.push hs hp he le) ht pred
        case ifScalar a l r =>
          obtain ⟨a',ha,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨v,hv,hw⟩ := arg_ok hs ha
          rw [evalPureExp,hv]
          cases a' with
          | scalar u =>
            dsimp only at h
            split at h <;> try contradiction
            cases hw
            exact ih _ _ _ _ _ _ _ _ _ hs hj h elim
          | var y =>
            simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
            obtain ⟨_,hl,_,hr,rfl⟩ := h
            rw [evalPureExp,hw]
            cases v <;> try exact same _ _
            dsimp only
            split
            · exact ih _ _ _ _ _ _ _ _ _ hs hj hl pred
            · exact ih _ _ _ _ _ _ _ _ _ hs hj hr pred
        case cases x as d =>
          obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨v,hv,hw⟩ := hs x p hp
          rw [case_read hv]
          split at h
          next t fs =>
            obtain ⟨vs,he,rfl⟩ := Option.map_eq_some_iff.mp hw
            rw [arms,select_ok,← vals_len he]
            split at h
            next ps body hm =>
              rw [hm]
              exact ih _ _ _ _ _ _ _ _ _ (alias_ok hs ps he) hj h elim
            next hm =>
              rw [hm]
              cases d with
              | none => cases h
              | some body => exact ih _ _ _ _ _ _ _ _ _ hs hj h elim
          next u =>
            cases hw
            rw [arms,scalar_ok]
            cases he : scalarArm u as with
            | none =>
              rw [he] at h
              cases d <;> first | cases h; done | exact ih _ _ _ _ _ _ _ _ _ hs hj h elim
            | some body =>
              rw [he] at h
              exact ih _ _ _ _ _ _ _ _ _ hs hj h elim
          next y =>
            simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
            obtain ⟨bs,hb,d',hd,rfl⟩ := h
            change σ.lookup? y = some v at hw
            rw [case_read hw]
            exact arms_ok ih hs hj pred hb hd v

theorem blocks_zero (ds os : Table) (fw : Bool) (base : Nat) (c : Config) :
    AllBlocks ds os fw 0 base c := by
  intro _ _ _ _ _ _ _ _ _ i j _ _ _ lim
  cases fw <;> simp [Bound] at lim
  · rw [lim.1]; simp [Dir,evalPureExp]
  · rw [lim.1]; simp [Dir,evalPureExp]

theorem blocks_succ (calls : Edges ds os fw n base c) (prev : AllBlocks ds os fw n base c)
    {m} (le : base+budget+1 ≤ m) : AllBlocks ds os fw (n+1) m c := by
  intro b hb s ρ σ js ks e out i j hs hj h lim
  exact block_step calls prev b hb _ _ _ _ _ _ _ _ _ hs hj h
    (by cases fw <;> simp [Bound] at lim ⊢ <;> omega)

/-! Generic declarations still see the new procedure table, even inside
a join or an array operation outside the specializer's input language. -/

def Originals (ds os : Table) (fw : Bool) (n base : Nat) :=
  ∀ i j, Bound fw n base i j → ∀ f, f < ds.length →
    ∀ vs, Dir fw (invoke ds i f vs) (invoke os j f vs)

def Kept (ds os : Table) (fw : Bool) (n base : Nat) :=
  ∀ i j, Bound fw n base i j →
    (∀ ρ (js : List PureJp) e, closed ds.length e = true →
      (∀ p ∈ js, closed ds.length p.jpBody = true) →
      Dir fw (evalPureExp i ds ρ js e) (evalPureExp j os ρ js e)) ∧
    ∀ ρ r, closedRhs ds.length r = true →
      Dir fw (evalPureRhs i ds ρ r) (evalPureRhs j os ρ r)

theorem kept_zero (ds os : Table) (fw : Bool) (base : Nat) : Kept ds os fw 0 base := by
  intro i j lim
  cases fw <;> simp [Bound] at lim
  · rw [lim.1]; simp [Dir,evalPureExp,evalPureRhs]
  · rw [lim.1]; simp [Dir,evalPureExp,evalPureRhs]

theorem kept_succ (orig : Originals ds os fw n base) (prev : Kept ds os fw n base)
    {m} (le : base < m) : Kept ds os fw (n+1) m := by
  intro i j lim
  cases i <;> cases j
  case zero.zero | zero.succ | succ.zero =>
    cases fw <;> simp [Dir,Bound,evalPureExp,evalPureRhs] at lim ⊢ <;> omega
  rename_i i j
  have hf : Bound fw n base i j := by cases fw <;> simp [Bound] at lim ⊢ <;> omega
  obtain ⟨ih,rhs⟩ := prev i j hf
  have call (ρ : PureEnv) (f : Nat) (as : List AnfAtom) (lt : f < ds.length) :
      Dir fw (evalPureRhs (i+1) ds ρ (.directCall f as))
        (evalPureRhs (j+1) os ρ (.directCall f as)) := by
    rw [direct,direct]
    cases evalPureAtoms ρ as
    · exact same _ _
    · exact orig _ _ hf _ lt _
  constructor
  case right =>
    intro ρ r hr
    cases r
    case directCall => exact call _ _ _ (of_decide_eq_true hr)
    case applyN => contradiction
    all_goals rw [evalPureRhs,evalPureRhs]; exact same _ _
  intro ρ js e ok jp
  cases e <;> try simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at ok
  case tailCall =>
    rw [TailModMonoid.tail,TailModMonoid.tail]; exact call _ _ _ ok
  case letVal x r body =>
    rw [let_read,let_read]
    exact TailModMonoid.bind (rhs ρ r ok.1) _ _ (fun _ => ih _ js body ok.2 jp)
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

def ClosedTable (ds : Table) := ds.all (fun d => closed ds.length d.body) = true

theorem original_zero (ds os : Table) (fw : Bool) (base : Nat) : Originals ds os fw 0 base := by
  intro i j lim f _ vs
  cases fw <;> simp [Bound] at lim
  · rw [lim.1]; simp [Dir,invoke_zero]
  · rw [lim.1]; simp [Dir,invoke_zero]

/-- Fuel monotonicity for the original table. -/
theorem mono (safe : ClosedTable ds) (fw : Bool) (n : Nat) :
    Originals ds ds fw n n ∧ Kept ds ds fw n n := by
  induction n with
  | zero => exact ⟨original_zero _ _ _ _,kept_zero _ _ _ _⟩
  | succ n ih =>
    have keep := kept_succ ih.1 ih.2 (Nat.lt_succ_self _)
    refine ⟨?_,keep⟩
    intro i j lim f lt vs
    rw [invoke_some (List.getElem?_eq_getElem lt),invoke_some (List.getElem?_eq_getElem lt)]
    split
    · exact (keep _ _ lim).1 _ [] _ (List.all_eq_true.mp safe _ (List.getElem_mem lt)) (by simp)
    · exact same _ _

def reserve (n : Nat) := (budget+1)*n

theorem seed_sim (safe : ClosedTable ds) (fw : Bool) (n : Nat) :
    AllBlocks ds ds fw n (reserve n) { limit := ds.length } := by
  induction n with
  | zero => exact blocks_zero _ _ _ _ _
  | succ n ih =>
    apply blocks_succ _ ih (by simp [reserve,Nat.mul_succ]; omega)
    intro i j lim
    refine ⟨(mono safe fw n).1 i j ?_,?_⟩
    · cases fw <;> simp [Bound,reserve,budget] at lim ⊢ <;> omega
    · intro k f p hk; cases k <;> cases hk

/-! Discovery on original syntax. Incoming jumps may pass through a local
continuation generated by non-tail pattern matching. Record its parameter
shape as well when it forwards to a scrutinizing join. -/

inductive Head where
  | unknown
  | lit (n : UInt64)
  | box (t : UInt16) (arity : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Facts := List (Nat × Head)

def fact (env : Facts) : AnfAtom → Head
  | .scalar u => if u < 0x8000000000000000 then .lit u else .unknown
  | .var x => (env.lookup x).getD .unknown

def rhsHead (env : Facts) : AnfRhs → Head
  | .ctorBox t xs => .box t xs.length
  | .atom a => fact env a
  | _ => .unknown

mutual
def scrutinizes (x : Nat) : AnfExp → Bool
  | .cases y as d => x == y || tests x as ||
    match d with | some e => scrutinizes x e | none => false
  | .ifScalar a l r => atomTouchesVar x a || scrutinizes x l || scrutinizes x r
  | .letVal y _ b => x != y && scrutinizes x b
  | .jp _ ps e b => (!ps.contains x && scrutinizes x e) || scrutinizes x b
  | _ => false
def tests (x : Nat) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ ps b :: as => (!ps.contains x && scrutinizes x b) || tests x as
end

def forwarded (x : Nat) : AnfExp → Bool
  | .letVal y _ b => x != y && forwarded x b
  | .jmp _ as => as.any (atomTouchesVar x)
  | _ => false

def pattern (first : Nat) (wanted : Nat → Bool) : List Nat → List Head → Pattern
  | x::xs, a::as =>
    let rest := pattern first wanted xs as
    match if wanted x then a else .unknown with
    | .box t n => .box t (List.range' (first + (names rest).length) n) :: rest
    | .lit u => .lit u :: rest
    | .unknown => .pass x :: rest
  | _, _ => []

def useful (p : Pattern) : Bool :=
  p.any fun | .pass _ => false | _ => true

structure Scan where
  calls : List (Nat × List Head) := []
  jumps : List (Nat × List Head) := []
  joins : List Key := []

def Scan.merge (a b : Scan) : Scan :=
  ⟨a.calls ++ b.calls,a.jumps ++ b.jumps,a.joins ++ b.joins⟩

mutual
def scan (first : Nat) (env : Facts) : AnfExp → Scan
  | .tailCall f as => { calls := [(f,as.map (fact env))] }
  | .jmp k as => { jumps := [(k,as.map (fact env))] }
  | .letVal x r e =>
    let rest := scan first ((x,rhsHead env r)::env) e
    match r with
    | .directCall f as => { rest with calls := (f,as.map (fact env))::rest.calls }
    | _ => rest
  | .ifScalar _ l r => (scan first env l).merge (scan first env r)
  | .cases _ as d =>
    (scanAlts first env as).merge (match d with | some e => scan first env e | none => {})
  | .jp k xs body e =>
    let entry := scan first env e
    let heads := (entry.jumps.lookup k).getD []
    let q := pattern first (fun x => scrutinizes x body || forwarded x body) xs heads
    let active := useful q && q.length == xs.length && (names q).length ≤ 255
    let inner := scan (first + (names q).length) (xs.zip heads ++ env) body
    let all := entry.merge inner
    if active then { all with joins := (k,q) :: all.joins } else all
  | _ => {}
def scanAlts (first : Nat) (env : Facts) : List AnfAlt → Scan
  | [] => {}
  | .mk _ _ xs e :: as =>
    (scan first ((xs.map (·,Head.unknown)) ++ env) e).merge (scanAlts first env as)
end

def eligible (d : AnfFunDecl) :=
  d.layout.wide.isEmpty && !d.layout.wideResult

/-- Avoid introducing an overflow tuple on a formerly allocation-free edge.
The native call ABI has five argument registers before packing. -/
def addPattern (ds : Table) (keys : List Key) (site : Nat × List Head) : List Key :=
  let (f,hs) := site
  match ds[f]? with
  | none => keys
  | some d =>
    let xs := d.params.map Prod.fst
    let p := pattern d.nextFreshId (fun x => scrutinizes x d.body) xs hs
    if eligible d && useful p && xs.length == hs.length && (names p).length ≤ 5 &&
        !keys.contains (f,p) && keys.countP (·.1 == f) < 8 then
      (f,p)::keys
    else keys

def discover (ds : Table) (calls : List (Nat × List Head)) : List Key :=
  calls.foldl (addPattern ds) []

theorem discover_bound (ds : Table) (calls : List (Nat × List Head)) (f : Nat) :
    (discover ds calls).countP (·.1 == f) ≤ 8 := by
  suffices ∀ ks : List Key, ks.countP (·.1 == f) ≤ 8 →
      (calls.foldl (addPattern ds) ks).countP (·.1 == f) ≤ 8 from this [] (by simp)
  induction calls with
  | nil => intro _ h; exact h
  | cons a as ih =>
    intro ks h
    apply ih
    rcases a with ⟨g,hs⟩
    unfold addPattern
    dsimp only
    split <;> try exact h
    split <;> try exact h
    next ok =>
      have lt := of_decide_eq_true ((Bool.and_eq_true _ _).mp ok).2
      by_cases eq : g = f
      · subst g
        simp [List.countP_cons]
        omega
      · simpa [List.countP_cons,beq_eq_false_iff_ne.mpr eq] using h

structure Seed where
  key : Key
  decl : AnfFunDecl

/-- First specialize the callee under virtual formals. A use requiring
the entire box has no atom in this scope and is ineligible. -/
def seed (ds : Table) (k : Key) : Option Seed := do
  let d ← ds[k.1]?
  let xs := d.params.map Prod.fst
  if ready [] xs k.2 then
    let body ← lower {limit := ds.length} budget (scope [] xs k.2) d.body
    let ys := names k.2
    let worker := { d with name := "$sc_" ++ d.name
                           params := ys.map (·,.owned)
                           body
                           nextFreshId := d.nextFreshId + ys.length }
    return ⟨k,worker⟩
  else none

/-- Syntactic eligibility is all-or-nothing within a declaration. In
particular every jump to a specialized id must flatten successfully. A
mixed join retains its original interface and all of its original jumps. -/
def redirect (n : Nat) (keys : List Key) (joins : List Key) (d : AnfFunDecl) :
    Option AnfExp := do
  if eligible d && !(keys.isEmpty && joins.isEmpty) then
    let s ← extend [] (d.params.map Prod.fst)
    lower ⟨n,keys,joins⟩ budget s d.body
  else none

def emit (n : Nat) (keys joins : List Key) (d : AnfFunDecl) : AnfFunDecl :=
  match redirect n keys joins d with
  | none => d
  | some body =>
    let fresh := joins.foldl (fun acc jp => (names jp.2).foldl (fun n x => max n (x+1)) acc)
      d.nextFreshId
    {d with body, nextFreshId := fresh}

/-- Discovery terminates before residual calls are emitted. Only original
sites seed workers, so a recursive field can never grow the key space. -/
def compile (ds : Table) (seeds : List Seed) (joins : Nat → List Key) : Table :=
  let keys := seeds.map Seed.key
  ds.zipIdx.map (fun (d,i) => emit ds.length keys (joins i) d) ++
    seeds.map (fun w => emit ds.length keys [] w.decl)

def specialize (ds : Table) : Table :=
  let info := ds.map fun d => scan d.nextFreshId [] d.body
  let keys := discover ds (info.flatMap Scan.calls)
  let joins := info.toArray
  compile ds (keys.filterMap (seed ds)) (fun i => (joins[i]?.map Scan.joins).getD [])

/-! Link the two transformations. Specializing a body changes its inputs.
Redirecting its calls changes the table. Both transformations are proved
for arbitrary syntax, before and independently of pattern discovery. -/

def links (ds : Table) (keys : List Key) (joins : List Key) : Config :=
  ⟨ds.length,keys,joins⟩

def Relation (ds os : Table) (keys : List Key) (fw : Bool) (n base : Nat) :=
  Kept ds os fw n base ∧
  AllBlocks ds os fw n base {limit := ds.length} ∧
  ∀ joins, AllBlocks ds os fw n base (links ds keys joins)

variable {keys : List Key}

theorem smaller {m : Nat} (lt : base ≤ m) (h : Bound fw n m i j) :
    Bound fw n base i j := by cases fw <;> simp [Bound] at * <;> omega

theorem rewrite_body (rel : Relation ds os keys fw n base) (lim : Bound fw n base i j)
    {joins d body} (hr : redirect ds.length keys joins d = some body)
    (hl : d.params.length = vs.length) :
    let env := PureEnv.bindMany [] (d.params.map Prod.fst) vs
    Dir fw (evalPureExp i ds env [] d.body) (evalPureExp j os env [] body) := by
  unfold redirect at hr
  split at hr <;> try contradiction
  obtain ⟨s,he,h⟩ := Option.bind_eq_some_iff.mp hr
  exact rel.2.2 joins budget (Nat.le_refl _) _ _ _ _ _ _ _ _ _
    (extend_ok (valid_nil [] []) he (by rw [List.length_map,hl])) (fun _ => trivial) h lim

theorem original_run (safe : ClosedTable ds) (rel : Relation ds os keys fw n base)
    {f d joins} (hd : ds[f]? = some d) (ho : os[f]? = some (emit ds.length keys joins d))
    (lim : Bound fw n base i j) (vs : List PureVal) :
    Dir fw (invoke ds i f vs) (invoke os j f vs) := by
  rw [invoke_some hd,invoke_some ho]
  unfold emit
  cases hr : redirect ds.length keys joins d with
  | none =>
    dsimp only
    split
    · exact (rel.1 _ _ lim).1 _ [] _ (List.all_eq_true.mp safe d
        (List.mem_of_getElem? hd)) (by simp)
    · exact same _ _
  | some body =>
    dsimp only
    split
    next hl => exact rewrite_body rel lim hr (beq_iff_eq.mp hl)
    next => exact same _ _

theorem compose {a b c : Option PureVal} (x : Dir fw a b) (y : Dir fw b c) :
    Dir fw a c := by
  intro v
  cases fw
  · exact fun h => x v (y v h)
  · exact fun h => y v (x v h)

/-- In reverse the first simulation consumes the fuel produced by the
second. Only the proof needs this conservative bound. -/
theorem seed_run (safe : ClosedTable ds) (rel : Relation ds os keys fw n base)
    (large : n ≤ base) {f w g} (hw : seed ds (f,p) = some w)
    (ho : os[g]? = some (emit ds.length keys [] w.decl))
    (lim : Bound fw n (reserve base) i j) (hm : Matches p vs ws) :
    Dir fw (invoke ds i f vs) (invoke os j g ws) := by
  simp only [seed,Bind.bind,Option.bind_eq_some_iff] at hw
  obtain ⟨d,hd,hw⟩ := hw
  split at hw <;> try contradiction
  next hr =>
    obtain ⟨body,hb,hw⟩ := Option.bind_eq_some_iff.mp hw
    cases hw
    rw [invoke_some hd,invoke_some ho]
    have hx : d.params.length = p.length := by
      simpa [ready] using (show (d.params.map Prod.fst).length = p.length from
        beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hr).1).1)
    have h₀ := enter_ok (valid_nil [] []) hr hm
    have le : base ≤ reserve base := by simp [reserve,budget]; omega
    have lim' := smaller le lim
    have nomap : (names p).map (fun x => x) = names p := List.map_id _
    have hl := hx.trans hm.lengths.1
    simp only [hl,beq_self_eq_true,ite_true]
    unfold emit
    split
    next =>
      simp only [hx,hm.lengths.1,hm.lengths.2,List.length_map,Function.comp_def,List.map_map,
        nomap,beq_self_eq_true,ite_true]
      exact rel.2.1 budget (Nat.le_refl _) _ _ _ [] [] _ _ _ _ h₀ (fun _ => trivial) hb lim'
    next out hout =>
      let k := if fw then i else base
      have h₁ : Bound fw base (reserve base) i k := by
        cases fw <;> simp [Bound,k] at lim ⊢ <;> omega
      have h₂ : Bound fw n base k j := by
        cases fw <;> simp [Bound,k] at lim ⊢ <;> omega
      have hseed := seed_sim safe fw base budget (Nat.le_refl _) _ _ _ [] [] _ _ _ _
        h₀ (fun _ => trivial) hb h₁
      have hbody := rewrite_body (vs := ws) rel h₂ hout (by simp [hm.lengths.2])
      simp only [hx,hm.lengths.1,hm.lengths.2,List.length_map,List.map_map,Function.comp_def,
        nomap,beq_self_eq_true,ite_true] at hbody ⊢
      exact compose hseed hbody

def cost : Nat → Nat
  | 0 => 0
  | n+1 => reserve (cost n + budget + 1)

theorem cost_le (n : Nat) : n ≤ cost n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [cost,reserve,budget]; omega

theorem simulation (safe : ClosedTable ds) (seeds : List Seed)
    (valid : ∀ w ∈ seeds, seed ds w.key = some w)
    (joins : Nat → List Key) (fw : Bool) (n : Nat) :
    let os := compile ds seeds joins
    let c := links ds (seeds.map Seed.key) []
    Edges ds os fw n (cost n) c ∧ Relation ds os c.keys fw n (cost n) := by
  let os := compile ds seeds joins
  let keys := seeds.map Seed.key
  change Edges ds os fw n (cost n) (links ds keys []) ∧ Relation ds os keys fw n (cost n)
  induction n with
  | zero =>
    refine ⟨?_,kept_zero _ _ _ _,blocks_zero _ _ _ _ _,fun _ => blocks_zero _ _ _ _ _⟩
    intro i j hf
    refine ⟨original_zero _ _ _ _ _ _ hf,?_⟩
    intro k f p hk vs ws hm
    cases fw <;> simp [Bound] at hf
    · rw [hf.1]; simp [Dir,invoke_zero]
    · rw [hf.1]; simp [Dir,invoke_zero]
  | succ n ih =>
    obtain ⟨calls,keep,pre,post⟩ := ih
    let mid := cost n + budget + 1
    have orig : Originals ds os fw n (cost n) := fun i j h => (calls _ _ h).1
    have preCalls : Edges ds os fw n (cost n) {limit := ds.length} := by
      intro i j lim
      refine ⟨orig _ _ lim,?_⟩
      intro k f p hk; cases k <;> cases hk
    have grow (m : Nat) (le : mid ≤ m) : Relation ds os keys fw (n+1) m :=
      ⟨kept_succ orig keep (by unfold mid at le; omega),
       blocks_succ preCalls pre le,fun js =>
        blocks_succ (c := links ds keys js) calls (post js) le⟩
    have up : mid ≤ cost (n+1) := by
      rw [cost,reserve]
      unfold mid
      rw [budget]
      omega
    have big := grow _ up
    refine ⟨?_,big⟩
    intro i j lim
    constructor
    · intro f lt vs
      change f < ds.length at lt
      refine original_run (joins := joins f) safe big (List.getElem?_eq_getElem lt) ?_ lim vs
      unfold os compile
      dsimp only
      rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_zipIdx,
        List.getElem?_eq_getElem lt]
      simp [keys]
    · intro k f p hk vs ws hm
      change (seeds.map Seed.key)[k]? = some (f,p) at hk
      rw [List.getElem?_map] at hk
      obtain ⟨w,hw,hkey⟩ := Option.map_eq_some_iff.mp hk
      have ok := valid w (List.mem_of_getElem? hw)
      rw [hkey] at ok
      have large : n+1 ≤ mid := by have := cost_le n; unfold mid; omega
      refine seed_run safe (grow mid (Nat.le_refl _)) large ok ?_ lim hm
      change os[ds.length + k]? = _
      simp only [os,compile]
      rw [List.getElem?_append_right (by simp),List.length_map,List.length_zipIdx,
        Nat.add_sub_cancel_left,List.getElem?_map,hw]
      rfl

theorem specialize_sim (safe : ClosedTable ds) (fw : Bool) (n : Nat) :
    Originals ds (specialize ds) fw n (cost n) := by
  unfold specialize
  dsimp only
  intro i j lim
  refine (simulation safe _ ?_ _ fw n).1 i j lim |>.1
  intro w hw
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hw
  have eq : w.key = k := by
    simp only [seed,Bind.bind,Option.bind_eq_some_iff] at hk
    obtain ⟨d,_,hk⟩ := hk
    split at hk <;> try contradiction
    obtain ⟨body,_,he⟩ := Option.bind_eq_some_iff.mp hk
    cases he
    rfl
  rwa [eq]

#trjitt_verify_axioms read_ok
#trjitt_verify_axioms eval_append
#trjitt_verify_axioms flatten_ok
#trjitt_verify_axioms Matches.lengths
#trjitt_verify_axioms Matches.enter
#trjitt_verify_axioms weaken
#trjitt_verify_axioms enter_ok
#trjitt_verify_axioms route_ok
#trjitt_verify_axioms edge_ok
#trjitt_verify_axioms action_ok
#trjitt_verify_axioms Joins.push
#trjitt_verify_axioms jump_ok
#trjitt_verify_axioms case_read
#trjitt_verify_axioms scalar_ok
#trjitt_verify_axioms arms_ok
#trjitt_verify_axioms let_read
#trjitt_verify_axioms let_ok
#trjitt_verify_axioms block_step
#trjitt_verify_axioms blocks_zero
#trjitt_verify_axioms blocks_succ
#trjitt_verify_axioms kept_zero
#trjitt_verify_axioms kept_succ
#trjitt_verify_axioms original_zero
#trjitt_verify_axioms mono
#trjitt_verify_axioms seed_sim
#trjitt_verify_axioms discover_bound
#trjitt_verify_axioms smaller
#trjitt_verify_axioms rewrite_body
#trjitt_verify_axioms original_run
#trjitt_verify_axioms compose
#trjitt_verify_axioms seed_run
#trjitt_verify_axioms cost_le
#trjitt_verify_axioms simulation
#trjitt_verify_axioms specialize_sim

end Sinter.Perceus.SpecConstr

namespace Sinter.Perceus

/-- An arbitrary input PAP can designate a previously absent function.
Extending the table therefore requires closed calls and an original entry. -/
def specConstr (m : AnfModule) : AnfModule :=
  if m.entryFunc < m.funcs.length && m.funcs.all (fun d =>
      TailModMonoid.closed m.funcs.length d.body) then
    {m with funcs := SpecConstr.specialize m.funcs}
  else m

theorem specConstr_sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j (specConstr m) args = some v) := by
  unfold specConstr
  split
  next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,SpecConstr.specialize_sim h.2 true i i i ⟨Nat.le_refl _,Nat.le_refl _⟩
        _ h.1 args v hi⟩
    · rintro ⟨j,hj⟩
      exact ⟨SpecConstr.cost j,SpecConstr.specialize_sim h.2 false j (SpecConstr.cost j) j
        ⟨Nat.le_refl _,Nat.le_refl _⟩ _ h.1 args v hj⟩
  next => rfl

#trjitt_verify_axioms specConstr_sound

end Sinter.Perceus
