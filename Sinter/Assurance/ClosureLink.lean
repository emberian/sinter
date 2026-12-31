/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureResult
import Sinter.Perceus.AnfRegion

/-! Open linking for live CIC functions. Semantic types are relations on
values in the linked table. Constructing an arrow from two already defined
relations guards the negative occurrence in the argument. Nesting arrows
therefore needs no bound on callback depth or common evaluation fuel. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink
open Frontend Perceus CicErasureSim

abbrev Rel := Table → CicVal → PureVal → Prop

/-- Calls consume the argument at its own interface. The callback need
not carry a syntactic erasure certificate, even when captured and reused. -/
inductive Arrow (A B : Rel) (ds : Table) : CicVal → PureVal → Prop where
  | pap {b ρ k n vs d}
      (worker : ds[k]? = some d) (arity : d.params.length = n)
      (openSlot : vs.length < n)
      (call : ∀ {x q fuel v}, A ds x q → reduce fuel (x :: ρ) b = some v →
        ∃ r i, evalPureApply i ds (.pap k n vs) [q] = some r ∧ B ds v r) :
      Arrow A B ds (.closure false b ρ) (.pap k n vs)

variable {A B C D : Rel} {ds : Table} {b t : Term} {ρ : List CicVal}
  {v w x : CicVal} {p q r : PureVal} {i k fuel : Nat}

theorem Arrow.apply (h : Arrow A B ds (.closure false b ρ) p)
    (arg : A ds x q) (ev : reduce fuel (x :: ρ) b = some v) :
    ∃ r n, evalPureApply n ds p [q] = some r ∧ B ds v r := by
  cases h with
  | pap _ _ _ call => exact call arg ev

/-- A client may strengthen the argument guarantee and forget information
about the result. Both coercions may depend on the final linked table. -/
theorem Arrow.map (h : Arrow A B ds v p)
    (domain : ∀ {x q}, C ds x q → A ds x q)
    (result : ∀ {y r}, B ds y r → D ds y r) : Arrow C D ds v p := by
  cases h with
  | pap atK len slot call =>
    refine .pap atK len slot ?_
    intro x q n y hx ev
    obtain ⟨r,j,run,hy⟩ := call (domain hx) ev
    exact ⟨r,j,run,result hy⟩

theorem Arrow.observed (h : Arrow Related Observed ds v p) : Observed ds v p := by
  cases h with
  | pap atK len slot call =>
    refine .closure atK len slot ?_
    intro x q n y hx ev
    obtain ⟨_,_,run,hy⟩ := call hx ev
    exact .done run hy

private theorem emitted {Γ : Mask} (loc : Located ds k (emit Γ k t)) :
    ∃ d, ds[k]? = some d ∧ d.params.length = (ports Γ).length := by
  cases t <;> simp only [emit] at loc <;>
    exact ⟨_,loc.head,by simp [worker]⟩

/-- A live function projected from an existing returned value supports
the reference argument interface, including functions from either eraser. -/
theorem ofObserved (h : Observed ds (.closure false b ρ) p) :
    Arrow Related Observed ds (.closure false b ρ) p := by
  cases h with
  | closure atK len slot run =>
    exact .pap atK len slot (fun arg ev => Observed.apply (.closure atK len slot run) arg ev)
  | reference h =>
    cases h with
    | clos fr code =>
      obtain ⟨_,atK,len⟩ := emitted code
      exact .pap atK len (by simp [ports,fr.lengths])
        (fun arg ev => Observed.apply (.reference (.clos fr code)) arg ev)

/-- A body may inline, omit or reorder captures. Its only obligation is
to implement the source reduction under the actual parameter bindings. -/
def Body (B : Rel) (ds : Table) (ρ : List CicVal) (t : Term)
    (env : PureEnv) (e : AnfExp) : Prop :=
  ∀ ⦃n v⦄, reduce n ρ t = some v →
    ∃ r i, evalPureExp i ds env [] e = some r ∧ B ds v r

variable {d : AnfFunDecl} {vs : List PureVal} {arity : Nat}

theorem Arrow.worker (atK : ds[k]? = some d) (len : d.params.length = vs.length + 1)
    (body : ∀ {x q}, A ds x q → Body B ds (x :: ρ) b
      (PureEnv.bindMany [] (d.params.map Prod.fst) (vs ++ [q])) d.body) :
    Arrow A B ds (.closure false b ρ) (.pap k d.params.length vs) := by
  refine .pap atK rfl (by omega) ?_
  intro x q n y hx ev
  obtain ⟨r,j,run,hy⟩ := body hx ev
  have sat : d.params.length = (vs ++ [q]).length := by simp [len]
  refine ⟨r,j+1,applyPap sat ?_,hy⟩
  simpa only [enter,evalPureModule,atK,sat,beq_self_eq_true,ite_true] using run

/-- Underapplication appends a callback to the target captures and pushes
its source counterpart onto the de Bruijn substitution. -/
theorem Arrow.curry (atK : ds[k]? = some d) (len : d.params.length = arity)
    (slot : vs.length + 1 < arity)
    (next : ∀ {x q}, A ds x q →
      Arrow B C ds (.closure false b (x :: ρ)) (.pap k arity (vs ++ [q]))) :
    Arrow A (Arrow B C) ds (.closure false (.lam false b) ρ) (.pap k arity vs) := by
  refine .pap atK len (by omega) ?_
  intro x q n y hx ev
  cases n with
  | zero => contradiction
  | succ =>
    cases ev
    refine ⟨_,1,?_,next hx⟩
    rw [evalPureApply,ite_eq_left (by simpa using slot)]

/-- A binding and its continuation share fuel. Both sufficiently large
bounds follow from their independent successful evaluations. -/
theorem letRhs {env : PureEnv} {rhs : AnfRhs} {dst : Nat} {e : AnfExp}
    {u : PureVal} {j : Nat}
    (call : evalPureRhs i ds env rhs = some r)
    (rest : evalPureExp j ds (env.bind dst r) [] e = some u) :
    ∃ n, evalPureExp n ds env [] (.letVal dst rhs e) = some u := by
  obtain ⟨m,hm⟩ := ((CallArity.self ds (i+1)).2.2.1 env rhs).1 i (by omega) r call
  obtain ⟨l,hl⟩ := ((CallArity.self ds (j+1)).1 (env.bind dst r) [] e).1 j (by omega) u rest
  have run : evalPureRhs (max m l) ds env rhs = some r := hm _ (Nat.le_max_left _ _)
  refine ⟨max m l + 1,?_⟩
  rw [evalPureExp,run]
  exact hl _ (Nat.le_max_right _ _)

/-- Each computed value can be retained across a prefix that does not
write its name, even if the value is an unknown callback. -/
def Preserves (writes : List Nat) (env σ : PureEnv) :=
  ∀ i, i ∉ writes → evalPureAtom σ (.var i) = evalPureAtom env (.var i)

theorem Preserves.bind {env σ : PureEnv} {writes : List Nat}
    (h : Preserves writes env σ) (dst : Nat) (r : PureVal) :
    Preserves (dst :: writes) env (σ.bind dst r) := by
  intro i fresh
  simp only [List.mem_cons,not_or] at fresh
  obtain ⟨ne,old⟩ := fresh
  simpa [evalPureAtom,PureEnv.bind,PureEnv.lookup?,Ne.symm ne] using h i old

/-- A target prefix sends control to an arbitrary continuation with the
result in atom `a`. The list of writes need only overapproximate the locals
that have changed. -/
def Emits (A : Rel) (ds : Table) (ρ : List CicVal) (t : Term)
    (env : PureEnv) (pre : AnfExp → AnfExp) (a : AnfAtom) (writes : List Nat) :=
  ∀ ⦃n v⦄, reduce n ρ t = some v →
    ∃ σ q, Preserves writes env σ ∧ evalPureAtom σ a = some q ∧ A ds v q ∧
      ∀ {j e r}, evalPureExp j ds σ [] e = some r →
        ∃ i, evalPureExp i ds env [] (pre e) = some r

variable {env : PureEnv} {pre post : AnfExp → AnfExp} {a : AnfAtom}
  {xs ys : List Nat} {f dst : Nat}

theorem Emits.var (src : ρ[i]? = some x) (read : evalPureAtom env a = some q)
    (rel : A ds x q) :
    Emits A ds ρ (.var i) env id a [] := by
  intro n v ev
  obtain rfl := reduce_unique ev (show reduce 1 ρ (.var i) = some x from src)
  exact ⟨env,q,fun _ _ => rfl,read,rel,fun h => ⟨_,h⟩⟩

theorem Emits.lam {caps : List AnfAtom}
    (read : evalPureAtoms env caps = some vs)
    (link : A ds (.closure false b ρ) (.pap k arity vs)) :
    Emits A ds ρ (.lam false b) env (fun e => .letVal dst (.mkPap k arity caps) e)
      (.var dst) [dst] := by
  intro n v ev
  obtain rfl := reduce_unique ev (show reduce 1 ρ (.lam false b) = some (.closure false b ρ) from rfl)
  have step : evalPureRhs 1 ds env (.mkPap k arity caps) = some (.pap k arity vs) := by
    simp only [evalPureRhs,read,Option.map_some]
  refine ⟨_,_,Preserves.bind (writes := []) (σ := env) (fun _ _ => rfl) dst (.pap k arity vs),?_,link,?_⟩
  · simp [evalPureAtom,PureEnv.bind,PureEnv.lookup?]
  exact fun rest => letRhs step rest

/-- The function and argument may both be computations. Only the function
atom must survive evaluation of the argument. -/
theorem Emits.app (fn : Emits (Arrow A B) ds ρ b env pre (.var f) xs)
    (arg : ∀ σ, Preserves xs env σ → Emits A ds ρ t σ post a ys)
    (saved : f ∉ ys) :
    Emits B ds ρ (.app false b t) env
      (fun e => pre (post (.letVal dst (.applyN (.var f) [a]) e))) (.var dst)
      (dst :: (xs ++ ys)) := by
  intro n v ev
  cases n with
  | zero => contradiction
  | succ =>
    obtain ⟨_,_,_,left,right,body⟩ := app_inv ev
    obtain ⟨σ,p,hσ,read,rel,first⟩ := fn left
    obtain ⟨τ,q,hτ,get,link,second⟩ := arg σ hσ right
    obtain ⟨r,i,call,out⟩ := rel.apply link body
    have stable : Preserves (xs ++ ys) env τ := by
      intro j fresh
      simp only [List.mem_append,not_or] at fresh
      exact (hτ j fresh.2).trans (hσ j fresh.1)
    refine ⟨τ.bind dst r,r,stable.bind dst r,?_,out,?_⟩
    · simp [evalPureAtom,PureEnv.bind,PureEnv.lookup?]
    intro j e u rest
    have step : evalPureRhs (i+1) ds τ (.applyN (.var f) [a]) = some r := by
      simp only [evalPureRhs,hτ f saved,read,evalPureAtoms,get,call]
    obtain ⟨_,run⟩ := letRhs step rest
    obtain ⟨_,done⟩ := second run
    exact first done

theorem Emits.ret (h : Emits A ds ρ t env pre a xs) : Body A ds ρ t env (pre (.ret a)) := by
  intro n v ev
  obtain ⟨σ,q,_,read,rel,cont⟩ := h ev
  obtain ⟨i,run⟩ := cont (show evalPureExp 1 ds σ [] (.ret a) = some q from read)
  exact ⟨q,i,run,rel⟩

abbrev Endo (A : Rel) := Arrow A A

def twiceBody : Term := .app false (.var 1) (.app false (.var 1) (.var 0))
def twice (ρ : List CicVal) : CicVal := .closure false (.lam false twiceBody) ρ

def twiceCode (f x tmp dst : Nat) : AnfExp :=
  .letVal tmp (.applyN (.var f) [.var x])
    (.letVal dst (.applyN (.var f) [.var tmp]) (.ret (.var dst)))

/-- The same worker handles ground arguments and callbacks of any order.
Its curried source captures an arbitrary outer frame, entirely dead here. -/
theorem twice_link (A : Rel) (ρ : List CicVal) {fn arg tmp dst : Nat}
    (atK : ds[k]? = some d) (params : d.params.map Prod.fst = [fn,arg])
    (code : d.body = twiceCode fn arg tmp dst) (sep : arg ≠ fn) (live : tmp ≠ fn) :
    Endo (Endo A) ds (twice ρ) (.pap k 2 []) := by
  have len : d.params.length = 2 := by simpa using congrArg List.length params
  refine Arrow.curry atK len (by decide) ?_
  intro g u hg
  rw [← len]
  refine Arrow.worker atK len ?_
  intro y v hy
  rw [params,code]
  let σ := PureEnv.bindMany [] [fn,arg] [u,v]
  have read : evalPureAtom σ (.var fn) = some u := by
    simp [σ,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?,sep]
  have func := Emits.var (ρ := y :: g :: ρ) (i := 1) rfl read hg
  have input (τ : PureEnv) (h : Preserves [] σ τ) :=
    Emits.var (ρ := y :: g :: ρ) (i := 0) (env := τ) (a := .var arg)
      rfl ((h arg (by simp)).trans (by
        simp [σ,evalPureAtom,PureEnv.bindMany,PureEnv.bind,PureEnv.lookup?])) hy
  have inner (τ : PureEnv) (h : Preserves [] σ τ) :=
    Emits.app (dst := tmp) (Emits.var (ρ := y :: g :: ρ) (i := 1) rfl
      ((h fn (by simp)).trans read) hg) (fun υ keep =>
        input υ (fun i fresh => (keep i fresh).trans (h i fresh))) (by simp)
  exact (Emits.app (dst := dst) func inner (by simp [Ne.symm live])).ret

end Sinter.Assurance.ClosureLink
