/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendNatRange
import Sinter.Assurance.Pointwise
import Sinter.Assurance.OwnershipStage

/-! Value-independent translation certificates for the production worker.
A certificate aligns the original expression, decoded term, and optimized
ANF. Neither a derivation of the source result nor a fuel bound belongs to
the certificate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 400000
namespace Sinter.Assurance.Erasure
open Frontend Perceus CicErasureSim

private def binaryTerm (op : NatArith) (a b : Term) :=
  Term.app false (.app false (.lam false (.lam false (.natPrim op))) a) b

inductive Arithmetic : KName → NatArith → Prop where
  | add : Arithmetic (.mkStr2 "Nat" "add") .add
  | mul : Arithmetic (.mkStr2 "Nat" "mul") .mul

/-- Lexical names and source slots need not have the same order. A let
can give an existing atom another source index without allocating a name. -/
inductive Plan (E : KEnv) :
    Names → List AnfAtom → KExpr → Term → Prefix → AnfAtom → Names → Prop where
  | var {Γ} {c : List AnfAtom} {i : Nat} {a} (atI : c[i]? = some a) (sc : Syntax.atom Γ a = true) :
      Plan E Γ c (.bvar i) (.var i) id a Γ
  | immediate {Γ c} (n : Nat) (small : n < 2^62) :
      Plan E Γ c (.lit (.natVal n)) (.nat n) id (.scalar n.toUInt64) Γ
  | nat {Γ c} (n d : Nat) (fresh : d ∉ Γ) :
      Plan E Γ c (.lit (.natVal n)) (.nat n)
        (fun k => .letVal d (.runtimeCall (.natLiteral n) []) k) (.var d) (d::Γ)
  | str {Γ c} (s : String) (d : Nat) (fresh : d ∉ Γ) :
      Plan E Γ c (.lit (.strVal s)) (.string s)
        (fun k => .letVal d (.runtimeCall (.literal s.toUTF8.data.toList) []) k) (.var d) (d::Γ)
  | move {Γ c e t f a Δ d} (val : Plan E Γ c e t f a Δ) (fresh : d ∉ Δ) :
      Plan E Γ c e t (fun k => f (.letVal d (.atom a) k)) (.var d) (d::Δ)
  | letE {Γ c x u f a Δ body v g b Θ name ty} (val : Plan E Γ c x u f a Δ)
      (rest : Plan E Δ (a::c) body v g b Θ) :
      Plan E Γ c (.letE name ty x body) (.app false (.lam false v) u) (fun k => f (g k)) b Θ
  | beta {Γ c x u f a Δ body v g b Θ name ty} (val : Plan E Γ c x u f a Δ)
      (rest : Plan E Δ (a::c) body v g b Θ) :
      Plan E Γ c (.app (.lam name ty body) x) (.app false (.lam false v) u) (fun k => f (g k)) b Θ
  | delta {Γ c n ty body t f a Δ} (decl : E.findDecl? n = some (.defn n [] ty body none))
      (val : Plan E Γ [] body t f a Δ) :
      Plan E Γ c (.const n []) (.delta t) f a Δ
  | binary {Γ c l r x y f g a b Δ Θ n op d}
      (left : Plan E Γ c l x f a Δ) (right : Plan E Δ c r y g b Θ)
      (rule : Arithmetic n op) (fresh : d ∉ Θ) :
      Plan E Γ c (.app (.app (.const n []) l) r) (binaryTerm op x y)
        (fun k => f (g (.letVal d (.runtimeCall (.numeric op.numOp) [a,b]) k))) (.var d) (d::Θ)

variable {E : KEnv} {Γ Δ : Names} {c : List AnfAtom} {e : KExpr} {t : Term}
  {f : Prefix} {a : AnfAtom} {ρ : List BoundaryValue} {v : BoundaryValue} {m : AnfModule}

private theorem both {i : Nat} (x : c[i]? = some a) (y : ρ[i]? = some v) :
    (c.zip ρ)[i]? = some (a,v) := by
  obtain ⟨hx,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨hy,rfl⟩ := List.getElem?_eq_some_iff.mp y
  rw [List.getElem?_eq_getElem (by simp; omega),List.getElem_zip]

theorem Plan.emits (plan : Plan E Γ c e t f a Δ) (ev : MathEval E ρ e v) :
    Emits E m Γ (c.zip ρ) e v f a Δ := by
  induction plan generalizing ρ v with
  | var index sc => cases ev with | var read => exact .var (both index read) sc
  | immediate n h => cases ev; exact .immediate n h
  | nat n d h => cases ev; exact .nat n d h
  | str s d h => cases ev; exact .str s d h
  | move _ fresh ih => exact .move (ih ev) fresh
  | letE _ _ i j =>
    cases ev with
    | letE x y => exact .letE (i x) (j y)
  | beta _ _ i j =>
    cases ev with
    | beta x y => exact .beta (i x) (j y)
  | delta decl _ ih =>
    cases ev with
    | delta other val => rw [decl] at other; cases other; exact .delta decl (ih val)
  | binary _ _ rule fresh i j =>
    cases rule with
    | add =>
      generalize eq : KName.mkStr2 "Nat" "add" = n at ev
      cases ev with
      | add x y => exact .binary (i x) (j y) (.add _ _) fresh
      | _ => simp [KName.mkStr2] at eq
    | mul =>
      generalize eq : KName.mkStr2 "Nat" "mul" = n at ev
      cases ev with
      | mul x y => exact .binary (i x) (j y) (.mul _ _) fresh
      | _ => simp [KName.mkStr2] at eq

def view : CicVal → BoundaryValue
  | .nat n => .nat n
  | .string s => .string s
  | x => .core x

theorem view_iff {x : CicVal} {w : PureVal} {ds : List AnfFunDecl} :
    Represents ds (view x) w ↔ Represents ds (.core x) w := by
  cases x with
  | nat n =>
    constructor
    · intro h
      rw [nat_unique h]
      exact .core (.nat _)
    · rintro ⟨h⟩; cases h; exact nat_rep ds n
  | string s =>
    constructor
    · rintro ⟨_⟩; exact .core (.string _)
    · rintro ⟨h⟩; cases h; exact .string s
  | _ => exact Iff.rfl

private theorem beta_inv {x b : Term} {σ : List CicVal} {v : CicVal} {k : Nat}
    (ev : reduce k σ (.app false (.lam false b) x) = some v) :
    ∃ a j, reduce j σ x = some a ∧ reduce j (a::σ) b = some v := by
  cases k with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,_,a,head,h,r⟩ := app_inv ev
    cases n with
    | zero => contradiction
    | succ n =>
      cases head
      exact ⟨a,n+1,h,r⟩

private theorem op_inv {x y : Term} {σ : List CicVal} {v : CicVal} {k : Nat} {op : NatArith}
    (ev : reduce k σ (binaryTerm op x y) = some v) :
    ∃ a b i j, reduce i σ x = some (.nat a) ∧ reduce j σ y = some (.nat b) ∧
      v = .nat (op.compute a b) := by
  cases k with
  | zero => contradiction
  | succ k =>
    obtain ⟨_,_,b,fn,right,r⟩ := app_inv ev
    obtain ⟨a,i,left,step⟩ := beta_inv fn
    cases i with
    | zero => contradiction
    | succ i =>
      cases step
      cases k with
      | zero => contradiction
      | succ k =>
        cases a <;> cases b <;> simp [reduce] at r
        exact ⟨_,_,_,_,left,right,r.symm⟩

theorem Plan.math (plan : Plan E Γ c e t f a Δ) {σ : List CicVal} {w : CicVal}
    {k : Nat} (ev : reduce k σ t = some w) : MathEval E (σ.map view) e (view w) := by
  induction plan generalizing σ w k with
  | var index sc =>
    cases k with
    | zero => contradiction
    | succ =>
      rw [reduce] at ev
      exact .var (by simp [ev])
  | immediate | nat | str =>
    cases k with
    | zero => contradiction
    | succ => cases ev; first | exact .nat _ | exact .str _
  | move _ _ ih => exact ih ev
  | letE _ _ i j =>
    obtain ⟨_,_,x,y⟩ := beta_inv ev
    exact .letE (i x) (j y)
  | beta _ _ i j =>
    obtain ⟨_,_,x,y⟩ := beta_inv ev
    exact .beta (i x) (j y)
  | delta decl _ ih =>
    cases k with
    | zero => contradiction
    | succ k => exact .delta decl (ih (k := k) (σ := []) ev)
  | binary _ _ rule _ i j =>
    obtain ⟨_,_,_,_,x,y,rfl⟩ := op_inv ev
    cases rule
    · exact .add (i x) (j y)
    · exact .mul (i x) (j y)

theorem live_eq {α : Type} (wrap : α → BoundaryValue) (xs : List α) :
    liveArgs wrap (List.replicate xs.length false) xs = xs.map wrap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons (wrap x)) ih

theorem view_args {ds : List AnfFunDecl} {xs : List CicVal} {vs : List PureVal}
    (h : Arguments ds (xs.map BoundaryValue.core) vs) : Arguments ds (xs.map view) vs := by
  induction xs generalizing vs with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons x tail => exact .cons (view_iff.mpr x) (ih tail)

theorem consume {n k i : Nat} {xs σ : List CicVal} {g w : CicVal}
    (len : n = xs.length)
    (head : reduce i σ ((List.replicate n false).foldr Term.lam t) = some g)
    (app : applyArgs k g xs = some w) :
    ∃ j, reduce j (xs.reverse ++ σ) t = some w := by
  subst n
  induction xs generalizing i g σ with
  | nil =>
    cases app
    exact ⟨i,head⟩
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.foldr_cons] at head
    cases i with
    | zero => contradiction
    | succ i =>
      cases head
      rw [applyArgs] at app
      obtain ⟨g,read,tail⟩ := Option.bind_eq_some_iff.mp app
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih (σ := x::σ) (i := k) tail read

private theorem reverse_zip {α β : Type} {xs : List α} {ys : List β}
    (len : xs.length = ys.length) : (xs.zip ys).reverse = xs.reverse.zip ys.reverse := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_reverse,List.length_zip] at hi
  simp [List.getElem_reverse,List.getElem_zip,len]

private theorem weakenAtom {Γ Δ : Names} {x : AnfAtom} (sub : Γ ⊆ Δ)
    (h : Syntax.atom Γ x = true) : Syntax.atom Δ x = true := by
  cases x <;> simp [Syntax.atom] at h ⊢
  exact sub h

open Perceus.Production (Flow)

theorem Plan.scope (plan : Plan E Γ c e t f a Δ) (p : AnfModule) :
    Γ ⊆ Δ ∧ Syntax.atom Δ a = true ∧
      ∀ k, Syntax.body p Δ [] k = true → Syntax.body p Γ [] (f k) = true := by
  induction plan with
  | var _ sc => exact ⟨List.Subset.refl _,sc,fun _ hk => hk⟩
  | immediate => exact ⟨List.Subset.refl _,rfl,fun _ hk => hk⟩
  | nat | str =>
    refine ⟨List.subset_cons_of_subset _ (List.Subset.refl _),by simp [Syntax.atom],?_⟩
    intro k hk
    simpa [Syntax.body,Syntax.rhs] using hk
  | move _ _ ih =>
    refine ⟨List.subset_cons_of_subset _ ih.1,by simp [Syntax.atom],fun k hk => ih.2.2 _ ?_⟩
    simp [Syntax.body,Syntax.rhs,ih.2.1,hk]
  | letE _ _ i j | beta _ _ i j =>
    exact ⟨i.1.trans j.1,j.2.1,fun k hk => i.2.2 _ (j.2.2 _ hk)⟩
  | delta _ _ ih => exact ih
  | binary _ _ _ _ i j =>
    refine ⟨List.subset_cons_of_subset _ (i.1.trans j.1),by simp [Syntax.atom],?_⟩
    intro k hk
    apply i.2.2
    apply j.2.2
    simp [Syntax.body,Syntax.rhs,weakenAtom j.1 i.2.1,j.2.1,hk]

theorem Plan.flow (plan : Plan E Γ c e t f a Δ) : ∀ k, Flow k → Flow (f k) := by
  induction plan with
  | var | immediate => exact fun _ h => h
  | nat => exact fun _ h => .bind (.nat _) h
  | str => exact fun _ h => .bind (.bytes _) h
  | move _ _ ih => exact fun _ h => ih _ (.bind (.move _) h)
  | letE _ _ i j | beta _ _ i j => exact fun _ h => i _ (j _ h)
  | delta _ _ ih => exact ih
  | binary _ _ _ _ i j => exact fun _ h => i _ (j _ (.bind (.numeric _ _) h))

/-- Both evaluators consume exactly the telescope. The body relation is
independent of the invocation, the target arguments and all three fuels. -/
structure NaturalProgram (E : KEnv) (entry : KName) (p : AnfModule) : Prop where
  worker : ∃ (d : AnfFunDecl) (e : KExpr) (t : Term) (f : Prefix) (a : AnfAtom) (Δ : Names),
    p.funcs[p.entryFunc]? = some d ∧
    (∀ us fn, CicErasureSim.decode E (.const entry us) = .ok fn →
      fn = ⟨.delta ((List.replicate d.params.length false).foldr Term.lam t),
        List.replicate d.params.length false⟩) ∧
    (∀ ps ty body, E.findDecl? entry = some (.defn entry ps ty body none) →
      invokeMask E [] body = List.replicate d.params.length false ∧
      peel d.params.length body = some e) ∧
    Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse e t f a Δ ∧
    d.body = f (.ret a) ∧
    ∀ w ∈ p.funcs, w = d ∨ Syntax.body p (w.params.map Prod.fst) [] w.body = true

/-- The entry point can be any worker of the final table. -/
theorem Plan.runMath {p : AnfModule} {d : AnfFunDecl} {xs : List BoundaryValue} {vs v}
    (plan : Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse e t f a Δ)
    (atEntry : p.funcs[p.entryFunc]? = some d) (nd : (d.params.map Prod.fst).Nodup)
    (code : d.body = f (.ret a)) (len : d.params.length = xs.length)
    (ev : MathEval E xs.reverse e v) (args : Arguments p.funcs xs vs) :
    ∃ w, Represents p.funcs v w ∧ ∃ k, evalPureModule k p vs = some w := by
  have count : (d.params.map Prod.fst).length = xs.length := by simpa using len
  have reads := argument_reads (ρ := []) args nd count
  rw [context,reverse_zip (by rw [List.length_map,count])] at reads
  obtain ⟨σ,w,_,rep,read,cont⟩ := (plan.emits (m := p) ev).simulate reads
  have ret : Returns p σ (.ret a) w := by
    refine ⟨1,?_⟩
    intro k hk
    cases k with
    | zero => contradiction
    | succ => exact read
  obtain ⟨k,hk⟩ := cont _ _ ret
  refine ⟨w,rep,k,?_⟩
  rw [evalPureModule,atEntry]
  simpa only [len,argument_length args,beq_self_eq_true,↓reduceIte,code] using hk k (Nat.le_refl k)

/-- Apply the same worker proof to decoded terms in a captured environment. -/
theorem Plan.runKernel {p : AnfModule} {d : AnfFunDecl} {xs : List CicVal} {vs v fuel}
    (plan : Plan E (d.params.map Prod.fst) ((d.params.map Prod.fst).map AnfAtom.var).reverse e t f a Δ)
    (atEntry : p.funcs[p.entryFunc]? = some d) (nd : (d.params.map Prod.fst).Nodup)
    (code : d.body = f (.ret a)) (len : d.params.length = xs.length)
    (ev : reduce fuel xs.reverse t = some v) (args : Arguments p.funcs (xs.map BoundaryValue.core) vs) :
    ∃ w, Related p.funcs v w ∧ ∃ k, evalPureModule k p vs = some w := by
  have eval := plan.math ev
  rw [List.map_reverse] at eval
  obtain ⟨w,rep,ok⟩ := plan.runMath atEntry nd code (by rw [List.length_map,len]) eval (view_args args)
  cases view_iff.mp rep with
  | core r => exact ⟨w,r,ok⟩

theorem NaturalProgram.realized {entry : KName} {p rc : AnfModule}
    (src : NaturalProgram E entry p)
    (compiled : compileKernelToAnf E entry = .ok (p,rc)) :
    Realized E entry p rc := by
  obtain ⟨d,e,t,f,a,Δ,atEntry,kernel,math,plan,code,others⟩ := src.worker
  have scope : PureScope p := by
    refine ⟨(List.getElem?_eq_some_iff.mp atEntry).choose,fun w hw =>
      ⟨hygienic compiled w hw,?_⟩⟩
    rcases others w hw with rfl|ok
    · rw [code]
      exact (plan.scope p).2.2 _ (by rw [Syntax.body]; exact (plan.scope p).2.1)
    · exact ok
  obtain ⟨owned,unique⟩ := parameters compiled
  have nd := unique d (List.mem_of_getElem? atEntry)
  refine ⟨scope,owned,?_⟩
  intro ev vs srcEv args
  cases srcEv with
  | @kernel fuel xs v us fn dec len app =>
    obtain rfl := kernel _ _ dec
    change (List.replicate d.params.length false).length = xs.length at len
    rw [List.length_replicate] at len
    unfold evalCicApp evalCic at app
    rw [dec] at app
    obtain ⟨g,h,r⟩ := Option.bind_eq_some_iff.mp app
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      obtain ⟨k,ev⟩ := consume (t := t) (σ := []) (i := fuel) len h r
      rw [List.append_nil] at ev
      change Arguments p.funcs (runtimeArgs (List.replicate d.params.length false) xs) vs at args
      rw [runtimeArgs,len,live_eq] at args
      obtain ⟨w,rep,ok⟩ := plan.runKernel atEntry nd code len ev args
      exact ⟨w,.core rep,ok⟩
  | @math ps ty body xs v decl call =>
    obtain ⟨mask,strip⟩ := math _ _ _ decl
    have len := call.mask_length []
    conv at len => lhs; rw [mask,List.length_replicate]
    obtain ⟨_,eq,eval⟩ := invoke_body call
    rw [← len,strip] at eq
    cases eq
    rw [List.append_nil] at eval
    change Arguments p.funcs (mathArgs E body xs) vs at args
    rw [mathArgs,← mathSlots_live (invokeMask E [] body) xs] at args
    generalize mathSlots (invokeMask E [] body) xs = ys at *
    rw [mask,len,live_eq,List.map_id] at args
    exact plan.runMath atEntry nd code len eval args

/-- The worker relation supplies the hypotheses of the RC insertion
theorem. Other procedures can use the ordinary ownership proof rules. -/
theorem NaturalProgram.stages {entry : KName} {p rc : AnfModule}
    (src : NaturalProgram E entry p)
    (compiled : compileKernelToAnf E entry = .ok (p,rc))
    (aux : ∀ w ∈ p.funcs, p.funcs[p.entryFunc]? ≠ some w →
      Perceus.Production.Supported p.funcs w ∨ Flow w.body) :
    Realized E entry p rc ∧
    ∀ {xs v k}, evalPureModule k p xs = some v → ∃ r h, Owned rc xs v r h := by
  have erase := src.realized compiled
  obtain ⟨d,_,_,_,_,_,atEntry,_,_,plan,code,_⟩ := src.worker
  refine ⟨erase,?_⟩
  intro xs v k run
  rw [erase.2.1]
  refine insert_owned erase.1 ?_ run
  intro w hw
  by_cases h : p.funcs[p.entryFunc]? = some w
  · obtain rfl := Option.some.inj (atEntry.symm.trans h)
    right
    rw [code]
    exact plan.flow _ (.ret _)
  · exact aux w hw h

namespace Production
open CicErasureSim.Examples

private def calcExpression : KExpr :=
  .letE .anonymous nat (op2 "Nat" "add" (.bvar 1) (.bvar 0))
    (.app (lam nat (op2 "Nat" "mul" (.bvar 0) (constE offset))) (.bvar 0))

private def calcTerm : Term :=
  .app false (.lam false
    (.app false (.lam false (binaryTerm .mul (.var 0) (.delta (.nat 3)))) (.var 0)))
    (binaryTerm .add (.var 1) (.var 0))

private def sumPrefix : Prefix := fun k =>
  .letVal 4 (.runtimeCall (.numeric .add) [.var 0,.var 2]) k

private def scalePrefix : Prefix := fun k =>
  .letVal 6 (.atom (.scalar 3))
    (.letVal 8 (.runtimeCall (.numeric .mul) [.var 4,.var 6]) k)

private theorem calcPlan :
    Plan calcEnv [0,2] [.var 2,.var 0] calcExpression calcTerm (fun k => sumPrefix (scalePrefix k))
      (.var 8) [8,6,4,0,2] := by
  have decl : calcEnv.findDecl? offset = some (.defn offset [] nat (num 3) none) := rfl
  exact .letE (f := sumPrefix) (g := scalePrefix) (Δ := [4,0,2])
    (.binary (d := 4) (Θ := [0,2]) (.var (i := 1) (a := .var 0) rfl rfl)
      (.var (i := 0) (a := .var 2) rfl rfl) .add (by decide))
    (.beta (f := id) (g := scalePrefix) (.var (i := 0) (a := .var 4) rfl rfl)
      (.binary (d := 8) (Θ := [6,4,0,2]) (.var (i := 0) (a := .var 4) rfl rfl)
        (.move (d := 6) (.delta decl (.immediate 3 (by decide))) (by decide))
        .mul (by decide)))

private def calcDecl : AnfFunDecl := {
  name := "entry", params := [(0,.owned),(2,.owned)], nextFreshId := 10
  signature := {slots := [(0,.scannedPtr 0,false),(2,.scannedPtr 0,false)]}
  origin := some {decl := root}
  body := sumPrefix (scalePrefix (.ret (.var 8))) }

private theorem calcOutput : output calcEnv = ⟨[calcDecl],0⟩ := by witness_refl

private theorem calcOnly (w : AnfFunDecl) (hw : w ∈ (output calcEnv).funcs) : w = calcDecl := by
  have one : (output calcEnv).funcs = [calcDecl] := by rw [calcOutput]
  rw [one] at hw
  exact List.mem_singleton.mp hw

/-- In the optimized code the delta call has become a local move.
The let, two beta steps and the arithmetic all refer to the same slots. -/
theorem calcProgram : NaturalProgram calcEnv root (output calcEnv) := by
  rw [calcOutput]
  refine ⟨calcDecl,calcExpression,calcTerm,(fun k => sumPrefix (scalePrefix k)),
    .var 8,[8,6,4,0,2],rfl,?_,?_,calcPlan,rfl,fun _ hw => .inl (List.mem_singleton.mp hw)⟩
  · intro us fn dec
    cases us with
    | nil =>
      have h : CicErasureSim.decode calcEnv (.const root []) =
          .ok ⟨.delta (.lam false (.lam false calcTerm)),[false,false]⟩ := by witness_refl
      rw [h] at dec
      cases dec
      rfl
    | cons u us =>
      have h : CicErasureSim.decode calcEnv (.const root (u::us)) = .error .unsupported := rfl
      rw [h] at dec
      contradiction
  · intro ps ty body decl
    have h : calcEnv.findDecl? root = some (.defn root [] (piE nat (piE nat nat))
        (lam nat (lam nat calcExpression)) none) := rfl
    rw [h] at decl
    cases decl
    exact ⟨rfl,rfl⟩

theorem calc_stages :
    let p := output calcEnv
    let rc := perceusCompileModule p
    ConePure calcEnv root ∧ compileKernelToAnf calcEnv root = .ok (p,rc) ∧
      Realized calcEnv root p rc ∧
      ∀ {xs v k}, evalPureModule k p xs = some v → ∃ r h, Owned rc xs v r h := by
  intro p rc
  have compiled := programs.2.2.2.1.2
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,compiled,
    calcProgram.stages compiled ?_⟩
  · intro d hd
    simp only [calcEnv,binary,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl|rfl <;> trivial
  · intro w hw h
    rw [calcOnly w hw] at h
    exact False.elim (h (by rw [calcOutput]; rfl))

end Production
end Sinter.Assurance.Erasure
