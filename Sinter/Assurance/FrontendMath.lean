/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! Structural certificates for mathematical calls. A fragment records the
actual ANF prefix up to the continuation. Its local names need only be
fresh for the live scope. The representation table can be the final
optimized table even when the prefix belongs to the raw eraser output. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Erasure
open Frontend Perceus

abbrev Context := List (AnfAtom × BoundaryValue)
abbrev Prefix := AnfExp → AnfExp
abbrev Names := List AnfVar
abbrev Table := List AnfFunDecl

section
variable {ds : Table} {E : KEnv} {m : AnfModule}
  {Γ Δ Θ : Names} {ρ σ τ : PureEnv} {c : Context} {a b : AnfAtom}
  {x y v : BoundaryValue} {e l r : KExpr} {f g : Prefix}

theorem nat_rep (ds : Table) (n : Nat) : Represents ds (.nat n) (.nat n) := by
  unfold PureVal.nat NatPayload.encode
  split <;> rename_i h <;>
    simpa only [h,↓reduceIte,magnitude,PureVal.ofPayload,Runtime.BigNat.limit] using
      Represents.nat (ds := ds) n

theorem nat_unique {p : PureVal} {n : Nat} (h : Represents ds (.nat n) p) : p = .nat n := by
  cases h
  unfold PureVal.nat NatPayload.encode Runtime.BigNat.limit
  split <;> rfl

private theorem signed_word (i : Int) (h : Fits i) :
    i.toInt64.toUInt64.toInt64.toInt = i := by
  change i.toInt64.toInt = i
  unfold Fits at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- The production numeric primitive operates on immediates in the
pure interpreter. ExactNat is the separate limb-aware path. -/
inductive Binary : KName → RuntimeOp → BoundaryValue → BoundaryValue → BoundaryValue → Prop where
  | add (a b : Nat) (small : a+b < 2^62) :
      Binary (.mkStr2 "Nat" "add") (.numeric .add) (.nat a) (.nat b) (.nat (a+b))
  | mul (a b : Nat) (ha : a < 2^62) (hb : b < 2^62) (small : a*b < 2^62) :
      Binary (.mkStr2 "Nat" "mul") (.numeric .mul) (.nat a) (.nat b) (.nat (a*b))
  | exactAdd (a b : Nat) :
      Binary (.mkStr2 "Nat" "add") (.exactNat .add) (.nat a) (.nat b) (.nat (a+b))
  | exactMul (a b : Nat) :
      Binary (.mkStr2 "Nat" "mul") (.exactNat .mul) (.nat a) (.nat b) (.nat (a*b))
  | signed (a b : Int) (ha : Fits a) (hb : Fits b) (small : Fits (a+b)) :
      Binary (.mkStr2 "Int" "add") (.numeric .iadd) (.int a) (.int b) (.int (a+b))

private theorem small_nat {a : Nat} (h : a < 2^62) :
    PureVal.nat a = .scalar a.toUInt64 ∧ a.toUInt64.toNat = a :=
  ⟨by simp [PureVal.nat,NatPayload.encode,Runtime.BigNat.limit,h,PureVal.ofPayload],
    Nat.mod_eq_of_lt (by change a < 2^64; omega)⟩

theorem Binary.eval {n : KName} {op : RuntimeOp} {p q : PureVal}
    (rule : Binary n op x y v) (left : Represents ds x p) (right : Represents ds y q) :
    ∃ w, Represents ds v w ∧ op.evalPure (some [p,q]) = some w := by
  cases rule with
  | exactAdd a b =>
    rw [nat_unique left,nat_unique right]
    exact ⟨_,nat_rep ds _,NatIter.arithmetic .add a b⟩
  | exactMul a b =>
    rw [nat_unique left,nat_unique right]
    exact ⟨_,nat_rep ds _,NatIter.arithmetic .mul a b⟩
  | add a b h =>
    obtain ⟨ea,wa⟩ := small_nat (show a < 2^62 by omega)
    obtain ⟨eb,wb⟩ := small_nat (show b < 2^62 by omega)
    refine ⟨_,nat_rep ds _,?_⟩
    rw [nat_unique left,nat_unique right,ea,eb,(small_nat h).1]
    simp [RuntimeOp.evalPure,NumOp.evalSmall,NumOp.arity,guard,wa,wb,h]
  | mul a b ha hb h =>
    obtain ⟨ea,wa⟩ := small_nat ha
    obtain ⟨eb,wb⟩ := small_nat hb
    refine ⟨_,nat_rep ds _,?_⟩
    rw [nat_unique left,nat_unique right,ea,eb,(small_nat h).1]
    simp [RuntimeOp.evalPure,NumOp.evalSmall,NumOp.arity,guard,wa,wb,h]
  | signed a b ha hb h =>
    cases left
    cases right
    refine ⟨_,.int _,?_⟩
    unfold Fits at ha hb h
    rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left h]
    have wa := signed_word a ha
    have wb := signed_word b hb
    change (do
      let w ← (if decide (-(2^61) ≤ a.toInt64.toUInt64.toInt64.toInt + b.toInt64.toUInt64.toInt64.toInt) &&
        decide (a.toInt64.toUInt64.toInt64.toInt + b.toInt64.toUInt64.toInt64.toInt < 2^61)
        then some (a.toInt64.toUInt64.toInt64.toInt + b.toInt64.toUInt64.toInt64.toInt).toInt64.toUInt64
        else none)
      pure (PureVal.scalar w) : Option PureVal) = _
    rw [wa,wb,decide_eq_true h.1,decide_eq_true h.2]
    rfl

end

/-- Γ and Δ are the live target names before and after this prefix.
A let can alias an existing variable or materialize an atom. Beta can
substitute an atom directly. Delta can inline or call a nullary worker. -/
inductive Emits (E : KEnv) (m : AnfModule) :
    Names → Context → KExpr → BoundaryValue → Prefix → AnfAtom → Names → Prop where
  | var {Γ} {c : Context} {i : Nat} {a v} (atI : c[i]? = some (a,v)) (scope : Syntax.atom Γ a = true) :
      Emits E m Γ c (.bvar i) v id a Γ
  | immediate {Γ c} (n : Nat) (small : n < 2^62) :
      Emits E m Γ c (.lit (.natVal n)) (.nat n) id (.scalar n.toUInt64) Γ
  | nat {Γ c} (n d : Nat) (fresh : d ∉ Γ) :
      Emits E m Γ c (.lit (.natVal n)) (.nat n)
        (fun k => .letVal d (.runtimeCall (.natLiteral n) []) k) (.var d) (d::Γ)
  | str {Γ c} (s : String) (d : Nat) (fresh : d ∉ Γ) :
      Emits E m Γ c (.lit (.strVal s)) (.string s)
        (fun k => .letVal d (.runtimeCall (.literal s.toUTF8.data.toList) []) k) (.var d) (d::Γ)
  | move {Γ c e v f a Δ d} (val : Emits E m Γ c e v f a Δ) (fresh : d ∉ Δ) :
      Emits E m Γ c e v (fun k => f (.letVal d (.atom a) k)) (.var d) (d::Δ)
  | letE {Γ c x u f a Δ body v g b Θ name ty} (val : Emits E m Γ c x u f a Δ)
      (rest : Emits E m Δ ((a,u)::c) body v g b Θ) :
      Emits E m Γ c (.letE name ty x body) v (fun k => f (g k)) b Θ
  | beta {Γ c x u f a Δ body v g b Θ name ty} (val : Emits E m Γ c x u f a Δ)
      (rest : Emits E m Δ ((a,u)::c) body v g b Θ) :
      Emits E m Γ c (.app (.lam name ty body) x) v (fun k => f (g k)) b Θ
  | delta {Γ c n ty body v f a Δ} (decl : E.findDecl? n = some (.defn n [] ty body none))
      (val : Emits E m Γ [] body v f a Δ) :
      Emits E m Γ c (.const n []) v f a Δ
  | call {Γ c n ty body v f a Δ i worker d}
      (decl : E.findDecl? n = some (.defn n [] ty body none))
      (val : Emits E m [] [] body v f a Δ) (slot : m.funcs[i]? = some worker)
      (arity : worker.params = []) (code : worker.body = f (.ret a)) (fresh : d ∉ Γ) :
      Emits E m Γ c (.const n []) v
        (fun k => .letVal d (.directCall i []) k) (.var d) (d::Γ)
  | binary {Γ c l r x y f g a b Δ Θ n op v d}
      (left : Emits E m Γ c l x f a Δ) (right : Emits E m Δ c r y g b Θ)
      (rule : Binary n op x y v) (fresh : d ∉ Θ) :
      Emits E m Γ c (.app (.app (.const n []) l) r) v
        (fun k => f (g (.letVal d (.runtimeCall op [a,b]) k))) (.var d) (d::Θ)

variable {ds : Table} {E : KEnv} {m : AnfModule}
  {Γ Δ Θ : Names} {ρ σ τ : PureEnv} {c : Context} {a b : AnfAtom}
  {x y v : BoundaryValue} {e l r : KExpr} {f g : Prefix}

theorem Emits.source (h : Emits E m Γ c e v f a Δ) : MathEval E (c.map Prod.snd) e v := by
  induction h with
  | var atI _ => exact .var (by simp [atI])
  | immediate => exact .nat _
  | nat => exact .nat _
  | str => exact .str _
  | move _ _ ih => exact ih
  | letE _ _ h₁ h₂ => exact .letE h₁ h₂
  | beta _ _ h₁ h₂ => exact .beta h₁ h₂
  | delta decl _ ih => exact .delta decl ih
  | call decl _ _ _ _ _ ih => exact .delta decl ih
  | binary _ _ rule _ h₁ h₂ =>
    cases rule
    · exact .add h₁ h₂
    · exact .mul h₁ h₂
    · exact .add h₁ h₂
    · exact .mul h₁ h₂
    · exact .signed h₁ h₂ (by assumption) (by assumption) (by assumption)

private theorem weaken (sub : Γ ⊆ Δ) (h : Syntax.atom Γ a = true) :
    Syntax.atom Δ a = true := by
  cases a <;> simp [Syntax.atom] at h ⊢
  exact sub h

theorem Emits.scope (h : Emits E m Γ c e v f a Δ) :
    Γ ⊆ Δ ∧ Syntax.atom Δ a = true ∧
    ∀ k, Syntax.body m Δ [] k = true → Syntax.body m Γ [] (f k) = true := by
  induction h with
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
  | call _ _ slot ar _ _ _ =>
    refine ⟨List.subset_cons_of_subset _ (List.Subset.refl _),by simp [Syntax.atom],?_⟩
    intro k hk
    simp [Syntax.body,Syntax.rhs,Syntax.arity,slot,ar,hk]
  | binary _ _ _ _ i j =>
    refine ⟨List.subset_cons_of_subset _ (i.1.trans j.1),by simp [Syntax.atom],?_⟩
    intro k hk
    apply i.2.2
    apply j.2.2
    simp [Syntax.body,Syntax.rhs,weaken j.1 i.2.1,j.2.1,hk]

def Reads (ds : Table) (Γ : Names) (ρ : PureEnv) (c : Context) :=
  ∀ z ∈ c, Syntax.atom Γ z.1 = true ∧ ∃ p, Represents ds z.2 p ∧ evalPureAtom ρ z.1 = some p

def Extends (Γ : Names) (ρ σ : PureEnv) :=
  ∀ a, Syntax.atom Γ a = true → evalPureAtom σ a = evalPureAtom ρ a

private theorem Reads.lift (h : Reads ds Γ ρ c) (sub : Γ ⊆ Δ) (ex : Extends Γ ρ σ) :
    Reads ds Δ σ c := by
  intro z hz
  obtain ⟨sc,p,r,read⟩ := h z hz
  exact ⟨weaken sub sc,p,r,(ex _ sc).trans read⟩

private theorem Extends.trans (h : Extends Γ ρ σ) (sub : Γ ⊆ Δ) (g : Extends Δ σ τ) :
    Extends Γ ρ τ := fun _ sc => (g _ (weaken sub sc)).trans (h _ sc)

private theorem fresh_bind {d : Nat} (fresh : d ∉ Γ) (p : PureVal) :
    Extends Γ ρ (ρ.bind d p) := by
  intro a sc
  cases a with
  | scalar => rfl
  | var i =>
    simp [Syntax.atom] at sc
    exact lookup_other (fun h : d = i => fresh (h.symm ▸ sc)) _ _

def Returns (m : AnfModule) (ρ : PureEnv) (k : AnfExp) (w : PureVal) :=
  ∃ bound, ∀ n ≥ bound, evalPureExp n m.funcs ρ [] k = some w

def Continues (m : AnfModule) (ρ σ : PureEnv) (f : Prefix) :=
  ∀ k w, Returns m σ k w → Returns m ρ (f k) w

private theorem ret {p} (h : evalPureAtom ρ a = some p) : Returns m ρ (.ret a) p :=
  ⟨1,fun n hn => by cases n with
    | zero => omega
    | succ => exact h⟩

private theorem let_cont {rhs : AnfRhs} {p : PureVal} {d : Nat} {k : Nat}
    (h : ∀ n ≥ k, evalPureRhs n m.funcs ρ rhs = some p) :
    Continues m ρ (ρ.bind d p) (fun e => .letVal d rhs e) := by
  rintro e w ⟨b,tail⟩
  refine ⟨max k b + 1,?_⟩
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [evalPureExp,h n (by omega)]
    exact tail n (by omega)

/-- One induction supplies the representation of the result and a
continuation lemma for every enclosing ANF context. In particular the
right operand cannot clobber the already computed left operand. -/
theorem Emits.simulate (h : Emits E m Γ c e v f a Δ) (input : Reads ds Γ ρ c) :
    ∃ σ p, Extends Γ ρ σ ∧ Represents ds v p ∧ evalPureAtom σ a = some p ∧
      Continues m ρ σ f := by
  induction h generalizing ρ with
  | var atI _ =>
    obtain ⟨_,p,hp,read⟩ := input _ (List.mem_of_getElem? atI)
    exact ⟨ρ,p,fun _ _ => rfl,hp,read,fun _ _ h => h⟩
  | immediate n small =>
    refine ⟨ρ,_,fun _ _ => rfl,nat_rep ds n,?_,fun _ _ h => h⟩
    rw [(small_nat small).1]
    rfl
  | nat n d fresh =>
    exact ⟨_,_,fresh_bind fresh _,nat_rep ds n,lookup_bind _ _ _,
      let_cont (k := 1) fun n hn => by cases n <;> first | omega | rfl⟩
  | str s d fresh =>
    exact ⟨_,_,fresh_bind fresh _,.string s,lookup_bind _ _ _,
      let_cont (k := 1) fun n hn => by cases n <;> first | omega | rfl⟩
  | move val fresh ih =>
    obtain ⟨σ,p,ex,hp,read,cont⟩ := ih input
    refine ⟨_,p,ex.trans val.scope.1 (fresh_bind fresh p),hp,lookup_bind _ _ _,?_⟩
    intro k w tail
    apply cont
    refine let_cont (k := 1) (rhs := .atom _) ?_ _ _ tail
    intro n hn
    cases n <;> first | omega | exact read
  | letE val _ i j | beta val _ i j =>
    obtain ⟨σ,p,ex,hp,read,cont⟩ := i input
    obtain ⟨τ,q,ex',hq,read',cont'⟩ := j (ρ := σ) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨val.scope.2.1,p,hp,read⟩
      · exact input.lift val.scope.1 ex z hz)
    exact ⟨τ,q,ex.trans val.scope.1 ex',hq,read',fun k w h => cont _ w (cont' k w h)⟩
  | delta _ _ ih => exact ih (by simp [Reads])
  | call _ _ slot ar code fresh ih =>
    obtain ⟨σ,p,_,hp,read,cont⟩ := ih (ρ := []) (by simp [Reads])
    obtain ⟨k,hk⟩ := cont _ _ (ret read)
    refine ⟨_,p,fresh_bind fresh p,hp,lookup_bind _ _ _,let_cont (k := k+1) ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [evalPureRhs,slot,evalPureAtoms]
      simp only [ar,code,List.length_nil,beq_self_eq_true,↓reduceIte]
      exact hk n (by omega)
  | binary left right rule fresh i j =>
    obtain ⟨σ,p,ex,hp,read,cont⟩ := i input
    obtain ⟨τ,q,ex',hq,read',cont'⟩ := j (input.lift left.scope.1 ex)
    obtain ⟨w,hw,op⟩ := rule.eval hp hq
    refine ⟨_,w,(ex.trans left.scope.1 ex').trans (left.scope.1.trans right.scope.1)
      (fresh_bind fresh w),hw,lookup_bind _ _ _,?_⟩
    intro k z tail
    apply cont
    apply cont'
    refine let_cont (k := 1) ?_ _ _ tail
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [evalPureRhs,atoms₂ ((ex' _ left.scope.2.1).trans read) read']
      exact op

private theorem deterministic {u : BoundaryValue} {scope : List BoundaryValue}
    (h : MathEval E scope e v) (g : MathEval E scope e u) : v = u := by
  induction h generalizing u with
  | var atI =>
    cases g with
    | var atI' => exact Option.some.inj (atI.symm.trans atI')
  | nat | str => cases g; rfl
  | letE _ _ i j =>
    cases g with
    | letE val body => cases i val; exact j body
  | beta _ _ i j =>
    cases g with
    | beta val body => cases i val; exact j body
  | delta decl _ ih =>
    cases g with
    | delta find body => rw [decl] at find; cases find; exact ih body
  | add _ _ i j =>
    generalize eq : KName.mkStr2 "Nat" "add" = n at g
    cases g with
    | add a b => cases i a; cases j b; rfl
    | _ => simp [KName.mkStr2] at eq
  | mul _ _ i j =>
    generalize eq : KName.mkStr2 "Nat" "mul" = n at g
    cases g with
    | mul a b => cases i a; cases j b; rfl
    | _ => simp [KName.mkStr2] at eq
  | signed _ _ _ _ _ i j =>
    generalize eq : KName.mkStr2 "Int" "add" = n at g
    cases g with
    | signed a b _ _ _ => cases i a; cases j b; rfl
    | _ => simp [KName.mkStr2] at eq

def peel : Nat → KExpr → Option KExpr
  | 0, e => some e
  | n+1, .lam _ _ body => peel n body
  | _, _ => none

theorem invoke_body {scope xs} (h : Invoke E scope e xs v) :
    ∃ body, peel xs.length e = some body ∧ MathEval E (xs.reverse ++ scope) body v := by
  induction h with
  | done h => exact ⟨_,rfl,h⟩
  | bind _ ih =>
    obtain ⟨body,eq,ev⟩ := ih
    exact ⟨body,eq,by simpa using ev⟩

theorem argument_length {xs vs} (h : Arguments ds xs vs) : xs.length = vs.length := by
  induction xs generalizing vs with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases h with
    | cons _ rest => exact congrArg Nat.succ (ih rest)

private theorem outside {d : Nat} (free : d ∉ Γ) (vs : List PureVal) :
    (ρ.bindMany Γ vs).lookup? d = ρ.lookup? d := by
  induction Γ generalizing ρ vs with
  | nil => rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons p ps =>
      simp only [List.mem_cons,not_or] at free
      exact (ih (ρ := ρ.bind x p) free.2 ps).trans (lookup_other (Ne.symm free.1) _ _)

def context (ps : Names) (xs : List BoundaryValue) : Context :=
  ((ps.map AnfAtom.var).zip xs).reverse

theorem argument_reads {xs vs} (args : Arguments ds xs vs) (nd : Γ.Nodup)
    (len : Γ.length = xs.length) :
    Reads ds Γ (ρ.bindMany Γ vs) (context Γ xs) := by
  induction xs generalizing Γ ρ vs with
  | nil => simp [Reads,context]
  | cons x xs ih =>
    cases args with
    | @cons _ p _ vs rel rest =>
      cases Γ with
      | nil => simp at len
      | cons d ps =>
        obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
        intro z hz
        simp only [context,List.mem_reverse,List.map_cons,List.zip_cons_cons,List.mem_cons] at hz
        rcases hz with rfl | hz
        · refine ⟨by simp [Syntax.atom],p,rel,?_⟩
          exact (outside (ρ := ρ.bind d p) fresh vs).trans (lookup_bind _ _ _)
        · obtain ⟨sc,w,r,h⟩ := ih (ρ := ρ.bind d p) rest unique (Nat.succ.inj len) z
            (List.mem_reverse.mpr hz)
          exact ⟨weaken (List.subset_cons_of_subset _ (List.Subset.refl _)) sc,w,r,h⟩

private theorem context_values {xs} (len : Γ.length = List.length (α := BoundaryValue) xs) :
    (context Γ xs).map Prod.snd = xs.reverse := by
  unfold context
  rw [List.map_reverse]
  congr 1
  induction Γ generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons d ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => simp [ih (Nat.succ.inj len)]

/-- The telescope and code match are purely structural. This statement
uses any number of computational arguments in declaration order. -/
theorem math_spine {xs vs} {body : KExpr} {d : AnfFunDecl} {u : BoundaryValue}
    (src : Invoke E [] e xs v) (args : Arguments ds xs vs)
    (entry : m.funcs[m.entryFunc]? = some d)
    (nodup : (d.params.map Prod.fst).Nodup) (arity : d.params.length = xs.length)
    (strip : peel xs.length e = some body)
    (plan : Emits E m (d.params.map Prod.fst) (context (d.params.map Prod.fst) xs) body u f a Δ)
    (code : d.body = f (.ret a)) :
    Syntax.body m (d.params.map Prod.fst) [] d.body = true ∧
    ∃ p, Represents ds v p ∧ ∃ k, evalPureModule k m vs = some p := by
  obtain ⟨b,eq,run⟩ := invoke_body src
  rw [strip] at eq
  cases eq
  have length : (d.params.map Prod.fst).length = xs.length := by simpa using arity
  have origin := plan.source
  rw [context_values length] at origin
  rw [List.append_nil] at run
  have same := deterministic run origin
  subst u
  obtain ⟨σ,p,_,rel,read,cont⟩ := plan.simulate (argument_reads (ρ := []) args nodup length)
  obtain ⟨k,hk⟩ := cont _ _ (ret read)
  refine ⟨?_,p,rel,k,?_⟩
  · rw [code]
    exact plan.scope.2.2 _ (by rw [Syntax.body]; exact plan.scope.2.1)
  · rw [evalPureModule,entry]
    simpa only [arity,argument_length args,beq_self_eq_true,↓reduceIte,code] using hk k (Nat.le_refl k)

end Sinter.Assurance.Erasure
