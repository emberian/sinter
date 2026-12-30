/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-!
Specialize a pattern matrix along each constructor edge. Occurrences are
immutable paths, so aliases, repeated tuple projections and arm binders
share facts. Keep the selected binder list and one evaluator step. The
singleton and default-only cases lower without a test or a header load.
-/
set_option autoImplicit false
namespace Sinter.Perceus
namespace DecisionTree

inductive Path where
  | input (x : Nat)
  | localVar (i : Nat)
  | field (base : Path) (i : Nat)
  deriving DecidableEq

abbrev Shape := Bool × UInt64 × Nat

def shape : PureVal → Option Shape
  | .scalar n => some (true, n, 0)
  | .ctor t vs => some (false, t.toUInt64, vs.length)
  | _ => none

def key (t : UInt16) (s : Bool) (xs : List Nat) : Shape := (s,t.toUInt64,xs.length)

def fields : PureVal → List PureVal
  | .ctor _ vs => vs
  | _ => []

structure Context where
  names : List (Nat × Path) := []
  facts : List (Path × Shape) := []

def Context.path (c : Context) (x : Nat) := (c.names.lookup x).getD (.input x)

def Context.bind (c : Context) (x : Nat) (p : Path) : Context :=
  { c with names := (x,p) :: c.names }

def Context.letVar (c : Context) (x : Nat) (r : AnfRhs) : Context :=
  c.bind x (match r with
    | .atom (.var y) => c.path y
    | .projField y i => .field (c.path y) i
    | _ => .localVar c.names.length)

def Context.bindFields (c : Context) (p : Path) (i : Nat) : List Nat → Context
  | [] => c
  | x :: xs => (c.bind x (.field p i)).bindFields p (i+1) xs

def Context.arm (c : Context) (x : Nat) (t : UInt16) (s : Bool) (xs : List Nat) : Context :=
  let p := c.path x
  let next := { c with facts := (p,key t s xs) :: c.facts }
  next.bindFields p 0 xs

/-- Ordered specialization retains the first match, including its exact arity. -/
def specialize (k : Shape) (d : Option AnfExp) : List AnfAlt → List AnfAlt × Option AnfExp
  | [] => ([],d)
  | .mk t s xs b :: rest =>
    if k = key t s xs then ([.mk t s xs b], none) else specialize k d rest

def dispatch (c : Context) (x : Nat) (as : List AnfAlt) (d : Option AnfExp) : AnfExp :=
  match c.facts.lookup (c.path x) with
  | none => .cases x as d
  | some k =>
    let (arms,miss) := specialize k d as
    .cases x arms miss

mutual
def visit (c : Context) : AnfExp → AnfExp
  | .letVal x r b => .letVal x r (visit (c.letVar x r) b)
  | .dup x b => .dup x (visit c b)
  | .drop x b => .drop x (visit c b)
  | .dropReuse x b => .dropReuse x (visit c b)
  | .reset a x n xs b => .reset a x n xs (visit (c.bindFields (c.path x) 0 xs) b)
  | .ifScalar a l r => .ifScalar a (visit c l) (visit c r)
  | .jp j xs b e => .jp j xs (visit {} b) (visit c e)
  | .cases x as d =>
    dispatch c x (visitArms c x as) (match d with
      | none => none
      | some e => some (visit c e))
  | .ret a => .ret a
  | .tailCall i args => .tailCall i args
  | .jmp j args => .jmp j args

def visitArms (c : Context) (x : Nat) : List AnfAlt → List AnfAlt
  | [] => []
  | .mk t s xs b :: rest =>
    .mk t s xs (visit (c.arm x t s xs) b) :: visitArms c x rest
end

def decl (d : AnfFunDecl) : AnfFunDecl := { d with body := visit {} d.body }
def join (j : PureJp) : PureJp := { j with jpBody := visit {} j.jpBody }

abbrev Supply := Nat → Option PureVal

def read (ρ : PureEnv) (σ : Supply) : Path → Option PureVal
  | .input x => ρ.lookup? x
  | .localVar i => σ i
  | .field p i => (read ρ σ p).bind fun v => (fields v)[i]?

/-- Quantifying over all future local values lets us introduce a fresh
    occurrence without assuming distinct names, even for malformed ANF. -/
def Valid (c : Context) (env ρ : PureEnv) (σ : Supply) : Prop :=
  ∀ τ : Supply, (∀ i, i < c.names.length → τ i = σ i) →
    (∀ x, read ρ τ (c.path x) = env.lookup? x) ∧
    ∀ p k, c.facts.lookup p = some k → (read ρ τ p).bind shape = some k

def Good (c : Context) (env : PureEnv) := ∃ ρ σ, Valid c env ρ σ

theorem empty (env : PureEnv) : Good {} env := by
  exact ⟨env, fun _ => none, fun _ _ => ⟨fun _ => rfl, fun _ _ h => by contradiction⟩⟩

theorem valid_bind {c : Context} {env ρ : PureEnv} {σ : Supply} (h : Valid c env ρ σ)
    (x : Nat) (p : Path) (v : PureVal) (σ' : Supply)
    (old : ∀ i, i < c.names.length → σ' i = σ i)
    (hp : ∀ τ : Supply, (∀ i, i < c.names.length + 1 → τ i = σ' i) → read ρ τ p = some v) :
    Valid (c.bind x p) (env.bind x v) ρ σ' := by
  intro τ ext
  obtain ⟨vars,facts⟩ := h τ fun i hi => (ext i (Nat.lt_succ_of_lt hi)).trans (old i hi)
  refine ⟨fun y => ?_, facts⟩
  by_cases e : x = y
  · subst y
    simpa [Context.path, Context.bind, PureEnv.bind, PureEnv.lookup?, List.find?] using hp τ ext
  · simpa [Context.path, Context.bind, PureEnv.bind, PureEnv.lookup?, List.find?, List.lookup, e, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      using vars y

theorem good_let {c : Context} {env : PureEnv} (h : Good c env) (x : Nat)
    {fuel : Nat} {ds : List AnfFunDecl} {r : AnfRhs} {v : PureVal}
    (hv : evalPureRhs fuel ds env r = some v) : Good (c.letVar x r) (env.bind x v) := by
  obtain ⟨ρ,σ,ok⟩ := h
  let next := fun i => if i = c.names.length then some v else σ i
  refine ⟨ρ,next,valid_bind ok x _ v next (by intros; simp [next, Nat.ne_of_lt (by assumption)]) ?_⟩
  intro τ ext
  have vars := (ok τ fun i hi => (ext i (Nat.lt_succ_of_lt hi)).trans
    (by simp [next, Nat.ne_of_lt hi])).1
  have fresh : read ρ τ (.localVar c.names.length) = some v := by
    simp [read, ext _ (Nat.lt_succ_self _), next]
  cases fuel with
  | zero => contradiction
  | succ n =>
    cases r <;> try exact fresh
    case atom a =>
      cases a
      · rw [evalPureRhs, evalPureAtom] at hv
        exact (vars _).trans hv
      · exact fresh
    case projField y i =>
      rw [evalPureRhs] at hv
      simp only [read, vars]
      cases he : env.lookup? y with
      | none => rw [he] at hv; contradiction
      | some a => rw [he] at hv; cases a <;> first | contradiction | exact hv

theorem valid_fields {c : Context} {env ρ : PureEnv} {σ : Supply} (h : Valid c env ρ σ)
    (p : Path) (i : Nat) (xs : List Nat) (vs : List PureVal) (len : xs.length = vs.length)
    (hp : ∀ τ : Supply, (∀ j, j < c.names.length → τ j = σ j) →
      ∀ j, read ρ τ (.field p (i+j)) = vs[j]?) :
    Valid (c.bindFields p i xs) (env.bindMany xs vs) ρ σ := by
  induction xs generalizing c env i vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have hb := valid_bind h x (.field p i) v σ (fun _ _ => rfl) (by
        intro τ ext
        exact hp τ (fun j hj => ext j (Nat.lt_succ_of_lt hj)) 0)
      apply ih hb (i+1) vs (Nat.succ.inj len)
      intro τ ext j
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact hp τ (fun k hk => ext k (Nat.lt_succ_of_lt hk)) (j+1)

theorem good_fields {c : Context} {env : PureEnv} {x : Nat} {v : PureVal}
    (h : Good c env) (hv : env.lookup? x = some v) {xs : List Nat}
    (len : xs.length = (fields v).length) :
    Good (c.bindFields (c.path x) 0 xs) (env.bindMany xs (fields v)) := by
  obtain ⟨ρ,σ,ok⟩ := h
  refine ⟨ρ,σ,valid_fields ok _ _ _ _ len ?_⟩
  intro τ ext j
  simp [read, (ok τ ext).1, hv]

theorem good_arm {c : Context} {env : PureEnv} {x : Nat} {v : PureVal}
    (h : Good c env) (hv : env.lookup? x = some v) {t : UInt16} {s : Bool} {xs : List Nat}
    (hit : shape v = some (key t s xs)) :
    Good (c.arm x t s xs) (env.bindMany xs (fields v)) := by
  have len : xs.length = (fields v).length := by
    cases v <;> simp [shape, key] at hit <;> exact hit.2.2.symm
  let c' := { c with facts := (c.path x, key t s xs) :: c.facts }
  suffices Good c' env from good_fields this hv len
  obtain ⟨ρ,σ,ok⟩ := h
  refine ⟨ρ,σ,fun τ ext => ⟨(ok τ ext).1, ?_⟩⟩
  intro p k hk
  by_cases e : c.path x = p
  · subst p
    simp [c'] at hk
    rw [(ok τ ext).1, hv]
    simpa [← hk] using hit
  · exact (ok τ ext).2 p k (by simpa [c', List.lookup, e, beq_eq_false_iff_ne.mpr (Ne.symm e)] using hk)

#trjitt_verify_axioms empty
#trjitt_verify_axioms valid_bind
#trjitt_verify_axioms good_let
#trjitt_verify_axioms valid_fields
#trjitt_verify_axioms good_fields
#trjitt_verify_axioms good_arm

theorem first (v : PureVal) (t : UInt16) (s : Bool) (xs : List Nat) (b : AnfExp)
    (as : List AnfAlt) :
    findMatchingPureAlt v (.mk t s xs b :: as) =
      if shape v = some (key t s xs) then some (xs,fields v,b)
      else findMatchingPureAlt v as := by
  cases v <;> cases s <;> cases xs <;>
    simp [findMatchingPureAlt, fields, shape, key, UInt16.toUInt64_inj] <;> grind

def runArms (f : Nat) (ds : List AnfFunDecl) (env : PureEnv) (js : List PureJp)
    (v : PureVal) (as : List AnfAlt) (d : Option AnfExp) : Option PureVal :=
  match findMatchingPureAlt v as with
  | none => d.bind (evalPureExp f ds env js)
  | some (xs,vs,b) => evalPureExp f ds (env.bindMany xs vs) js b

theorem run_cases {env : PureEnv} {x : Nat} {v : PureVal} (hx : env.lookup? x = some v)
    (f : Nat) (ds : List AnfFunDecl) (js : List PureJp) (as : List AnfAlt) (d : Option AnfExp) :
    evalPureExp (f+1) ds env js (.cases x as d) = runArms f ds env js v as d := by
  rw [evalPureExp.eq_def]
  simp only [hx]
  cases d <;> cases h : findMatchingPureAlt v as <;> simp [runArms, h]

theorem specialize_sound (f : Nat) (ds : List AnfFunDecl) (env : PureEnv) (js : List PureJp)
    {v : PureVal} {k : Shape} (hk : shape v = some k) (as : List AnfAlt) (d : Option AnfExp) :
    runArms f ds env js v (specialize k d as).1 (specialize k d as).2 =
    runArms f ds env js v as d := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨t,s,xs,b⟩ := a
    by_cases h : k = key t s xs
    · simp [specialize, runArms, first, hk, h]
    · simpa only [specialize, h, ↓reduceIte, runArms, first, hk, Option.some.injEq] using ih

theorem dispatch_sound {env : PureEnv} {c : Context} (ok : Good c env)
    (f : Nat) (ds : List AnfFunDecl) (js : List PureJp) (x : Nat)
    (as : List AnfAlt) (d : Option AnfExp) :
    evalPureExp (f+1) ds env js (dispatch c x as d) =
      evalPureExp (f+1) ds env js (.cases x as d) := by
  unfold dispatch
  split
  · rfl
  · rename_i k hk
    obtain ⟨ρ,σ,h⟩ := ok
    obtain ⟨vars,facts⟩ := h σ (fun _ _ => rfl)
    have eq := facts _ _ hk
    rw [vars] at eq
    cases hv : env.lookup? x with
    | none => rw [hv] at eq; contradiction
    | some v =>
      rw [hv] at eq
      generalize he : specialize k d as = pair
      obtain ⟨arms,miss⟩ := pair
      simpa only [he, run_cases hv] using
        specialize_sound f ds env js (v := v) (k := k) eq as d

def ExpEq (ds : List AnfFunDecl) (f : Nat) : Prop :=
  ∀ (c : Context) (env : PureEnv) (js : List PureJp) (e : AnfExp), Good c env →
    evalPureExp f (ds.map decl) env (js.map join) (visit c e) = evalPureExp f ds env js e

theorem arms_sound {ds : List AnfFunDecl} {f : Nat} (ih : ExpEq ds f)
    {c : Context} {env : PureEnv} (ok : Good c env) (js : List PureJp)
    {x : Nat} {v : PureVal} (hv : env.lookup? x = some v) (as : List AnfAlt) (d : Option AnfExp) :
    runArms f (ds.map decl) env (js.map join) v (visitArms c x as) (d.map (visit c)) =
    runArms f ds env js v as d := by
  induction as with
  | nil =>
    cases d with
    | none => rfl
    | some b => exact ih c env js b ok
  | cons a as rest =>
    obtain ⟨t,s,xs,b⟩ := a
    simp only [runArms, visitArms, first]
    by_cases hit : shape v = some (key t s xs) <;> simp only [hit, ↓reduceIte]
    · exact ih _ _ js b (good_arm ok hv hit)
    · exact rest

#trjitt_verify_axioms first
#trjitt_verify_axioms run_cases
#trjitt_verify_axioms specialize_sound
#trjitt_verify_axioms dispatch_sound
#trjitt_verify_axioms arms_sound


def ApplyEq (ds : List AnfFunDecl) (f : Nat) : Prop :=
  ∀ v vs, evalPureApply f (ds.map decl) v vs = evalPureApply f ds v vs

def RhsEq (ds : List AnfFunDecl) (f : Nat) : Prop :=
  ∀ env r, evalPureRhs f (ds.map decl) env r = evalPureRhs f ds env r

theorem call_body {ds : List AnfFunDecl} {f : Nat} (ih : ExpEq ds f)
    (env : PureEnv) (b : AnfExp) :
    evalPureExp f (ds.map decl) env [] (visit {} b) = evalPureExp f ds env [] b :=
  ih {} env [] b (empty env)

#trjitt_verify_axioms call_body

theorem apply_step {ds : List AnfFunDecl} {f : Nat} (ih : ExpEq ds f) (ap : ApplyEq ds f) :
    ApplyEq ds (f+1) := by
  unfold ApplyEq at ap
  intro v vs
  cases v <;> try rfl
  rename_i i ar cap
  rw [evalPureApply.eq_def, evalPureApply.eq_def (f+1) ds]
  cases hd : ds[i]? <;> simp [List.getElem?_map, hd, decl, ap, call_body ih]

theorem rhs_step {ds : List AnfFunDecl} {f : Nat} (ih : ExpEq ds f) (ap : ApplyEq ds f) :
    RhsEq ds (f+1) := by
  unfold ApplyEq at ap
  intro env r
  cases r <;> try rfl
  case directCall i args =>
    rw [evalPureRhs.eq_def, evalPureRhs.eq_def (f+1) ds]
    cases hd : ds[i]? <;> cases ha : evalPureAtoms env args <;>
      simp [List.getElem?_map, hd, ha, decl, call_body ih]
  case applyN =>
    rw [evalPureRhs.eq_def, evalPureRhs.eq_def (f+1) ds]
    simp only [ap]

theorem find_join (js : List PureJp) (j : Nat) :
    (js.map join).find? (fun a => a.jpId == j) =
      (js.find? (fun a => a.jpId == j)).map join := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    simp only [List.map_cons, List.find?, show (join a).jpId = a.jpId from rfl]
    split <;> simp [ih]

set_option maxHeartbeats 800000 in
theorem exp_step {ds : List AnfFunDecl} {f : Nat} (ih : ExpEq ds f) (rhs : RhsEq ds f) :
    ExpEq ds (f+1) := by
  unfold RhsEq at rhs
  intro c env js e ok
  cases e with
  | cases x as d =>
    rw [visit.eq_def]
    dsimp only
    rw [dispatch_sound ok]
    cases hv : env.lookup? x with
    | none =>
      rw [evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
      simp [hv]
    | some v =>
      rw [run_cases hv, run_cases hv]
      have h := arms_sound ih ok js hv as d
      cases d <;> exact h
  | ret => rfl
  | dup _ b | drop _ b | dropReuse _ b =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    exact ih c env js b ok
  | letVal x r b =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    simp only [rhs]
    cases hv : evalPureRhs f ds env r with
    | none => rfl
    | some v => exact ih _ _ js b (good_let ok x hv)
  | reset a x n xs b =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    dsimp only
    split
    · rename_i t vs hv
      split
      · rename_i hit
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        exact ih _ _ js b (good_fields ok hv (hit.2.trans hit.1.symm))
      · rfl
    · rfl
  | ifScalar a l r =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    dsimp only
    split
    · split
      · exact ih c env js l ok
      · exact ih c env js r ok
    · rfl
  | jp j xs b e =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    exact ih c env (⟨j,xs,env,b⟩ :: js) e ok
  | jmp j args =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    simp only [find_join]
    cases hj : js.find? (fun a => a.jpId == j) <;> cases ha : evalPureAtoms env args <;>
      simp [join, ih {} _ js _ (empty _)]
  | tailCall i args =>
    rw [visit, evalPureExp.eq_def, evalPureExp.eq_def (f+1) ds]
    cases hd : ds[i]? <;> cases ha : evalPureAtoms env args <;>
      simp [List.getElem?_map, hd, ha, decl, call_body ih]

theorem eval_all (ds : List AnfFunDecl) (f : Nat) :
    ExpEq ds f ∧ RhsEq ds f ∧ ApplyEq ds f := by
  induction f with
  | zero => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ f ih => exact ⟨exp_step ih.1 ih.2.1, rhs_step ih.1 ih.2.2, apply_step ih.1 ih.2.2⟩

#trjitt_verify_axioms apply_step
#trjitt_verify_axioms rhs_step
#trjitt_verify_axioms find_join
#trjitt_verify_axioms exp_step
#trjitt_verify_axioms eval_all

end DecisionTree

def optimizeDecisionTrees (m : AnfModule) : AnfModule :=
  { m with funcs := m.funcs.map DecisionTree.decl }

/-- Exact fuel equality, including failure, underapplication and lexical jumps. -/
theorem optimizeDecisionTrees_sound (m : AnfModule) (fuel : Nat) :
    evalPureModule fuel (optimizeDecisionTrees m) = evalPureModule fuel m := by
  funext args
  cases h : m.funcs[m.entryFunc]? with
  | none => simp [evalPureModule, optimizeDecisionTrees, List.getElem?_map, h]
  | some d =>
    simp only [evalPureModule, optimizeDecisionTrees, List.getElem?_map, h, Option.map_some]
    simp only [DecisionTree.decl, DecisionTree.call_body (DecisionTree.eval_all m.funcs fuel).1]

#trjitt_verify_axioms optimizeDecisionTrees_sound

namespace DecisionTree

private def nested (tag : UInt16) (field : Nat) : AnfModule :=
  let miss := AnfExp.ret (.scalar 99)
  let again := AnfExp.cases 3 [.mk 2 false [] miss, .mk tag false [] (.ret (.scalar 42))] none
  let body := AnfExp.cases 0 [.mk 7 false [1,4]
    (.cases 1 [.mk 5 false [] (.letVal 3 (.projField 0 field) again)] (some miss))] none
  ⟨[{ name := "nested", params := [(0,.borrowed)], body }],0⟩

private def input : List PureVal := [.ctor 7 [.ctor 5 [], .ctor 2 []]]

/-- The second inspection of the tuple component has one possible arm. -/
theorem projection_fused :
    (optimizeDecisionTrees (nested 5 0)).funcs.head!.body =
      .cases 0 [.mk 7 false [1,4] (.cases 1 [.mk 5 false []
        (.letVal 3 (.projField 0 0) (.cases 3 [.mk 5 false [] (.ret (.scalar 42))] none))]
        (some (.ret (.scalar 99))))] none ∧
    evalPureModule 5 (optimizeDecisionTrees (nested 5 0)) input = some (.scalar 42) :=
  ⟨rfl,rfl⟩

/-- #tooth. A different projection must still dispatch. Neither a missing
    default nor an exhausted fuel budget can be turned into success. -/
theorem tooth_projection_miss :
    evalPureModule 5 (optimizeDecisionTrees (nested 5 1)) input = some (.scalar 99) ∧
    evalPureModule 5 (optimizeDecisionTrees (nested 4 0)) input = none ∧
    evalPureModule 4 (optimizeDecisionTrees (nested 5 0)) input = none :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms projection_fused
#trjitt_verify_axioms tooth_projection_miss

end DecisionTree
end Sinter.Perceus
