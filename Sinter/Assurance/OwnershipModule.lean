/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipFlow
import Sinter.Perceus.RcFuel

/-! An insertion theorem from source syntax alone. Only lexical
scoping is required before renaming. Repeated parameters, shadowed
let binders and unrelated names on the two arms are all allowed. -/
set_option autoImplicit false
namespace Sinter.Perceus.Production
open RcSound AlphaHygiene

def Scoped (d : AnfFunDecl) : Prop :=
  Flow d.body ∧ ∀ i, expMentionsVar i d.body = true → i ∈ d.params.map Prod.fst

private theorem atom_src (s : State) (a : AnfAtom) (i : Nat)
    (h : atomTouchesVar i (atom s.vars a) = true) :
    ∃ j, atomTouchesVar j a = true ∧ i = s.vars.read j := by
  cases a with
  | scalar => contradiction
  | var x => exact ⟨x,by simp [atomTouchesVar],eq_of_beq h⟩

private theorem atoms_src (s : State) (xs : List AnfAtom) (i : Nat)
    (h : (xs.map (atom s.vars)).any (atomTouchesVar i) = true) :
    ∃ j, xs.any (atomTouchesVar j) = true ∧ i = s.vars.read j := by
  obtain ⟨_,m,t⟩ := List.any_eq_true.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  obtain ⟨j,hj,e⟩ := atom_src s a i t
  exact ⟨j,List.any_eq_true.mpr ⟨a,ha,hj⟩,e⟩

private theorem Op.renamed {r as} (op : Op r as) (s : State) :
    Op (rhs s r) (as.map (atom s.vars)) ∧ ∀ i, rhsTouchesVar i (rhs s r) = true →
      ∃ j, rhsTouchesVar j r = true ∧ i = s.vars.read j := by
  constructor
  · cases op <;> simp only [rhs,List.map_nil,List.map_cons,FlatOp.ownedArgs,List.map_take] <;> constructor <;> assumption
  intro i hi
  cases op with
  | move a => exact atom_src s a i hi
  | prim op a b =>
    simp only [rhs,rhsTouchesVar,Bool.or_eq_true] at hi
    rcases hi with h | h
    · obtain ⟨j,t,e⟩ := atom_src s a _ h
      exact ⟨j,by simp [rhsTouchesVar,t],e⟩
    · obtain ⟨j,t,e⟩ := atom_src s b _ h
      exact ⟨j,by simp [rhsTouchesVar,t],e⟩
  | apply f xs | dispatch _ f xs => exact atoms_src s (f::xs) i hi
  | ctor | array | pap | data | numeric => exact atoms_src s as i hi
  | nat | bytes => contradiction
  | length x => exact atom_src s (.var x) i hi
  | reserve cap => exact atom_src s cap i hi
  | flat _ _ args _ => exact atoms_src s args i hi

private theorem Flow.rename {b} (src : Flow b) (s : State) (xs : Vars)
    (scope : ∀ i, expMentionsVar i b = true → s.vars.read i ∈ xs) :
    Flow (visit b s).1 ∧ ∀ i, expMentionsVar i (visit b s).1 = true → i ∈ xs := by
  induction src generalizing s xs with
  | ret a =>
    refine ⟨.ret _,fun i hi => ?_⟩
    obtain ⟨j,t,rfl⟩ := atom_src s a i hi
    exact scope j t
  | @bind x r as b rep op _ ih =>
    obtain ⟨r',hr⟩ := op.renamed s
    have next (i : Nat) (hi : expMentionsVar i b = true) :
        (s.bind x).vars.read i ∈ fresh s.next :: xs := by
      simp only [State.bind,Names.read_write]
      split
      · exact List.mem_cons_self ..
      · rename_i ne
        exact List.mem_cons_of_mem _ (scope i (by simp [expMentionsVar,ne,hi]))
    obtain ⟨b',hb⟩ := ih _ _ next
    refine ⟨.bind r' b',fun i hi => ?_⟩
    simp only [visit,expMentionsVar,Bool.or_eq_true] at hi
    rcases hi with h | h
    · obtain ⟨j,t,rfl⟩ := hr _ h
      exact scope j (by simp [expMentionsVar,t])
    · split at h <;> try contradiction
      exact (List.mem_cons.mp (hb _ h)).resolve_left (by intro e; subst i; simp_all)
  | @branch a l r _ _ left right =>
    obtain ⟨l',hl⟩ := left s xs (fun i hi => scope i (by simp [expMentionsVar,hi]))
    obtain ⟨r',hr⟩ := right (visit l s).2 xs (by
      intro i hi
      rw [(visit_done l s).vars]
      exact scope i (by simp [expMentionsVar,hi]))
    refine ⟨.branch l' r',fun i hi => ?_⟩
    simp only [visit,readCond,expMentionsVar,Bool.or_eq_true] at hi
    rcases hi with (h | h) | h
    · obtain ⟨j,t,rfl⟩ := atom_src s a i h
      exact scope j (by simp [expMentionsVar,t])
    · exact hl i h
    · exact hr i h

private theorem entered (xs : Vars) (s : State) (i : Nat) :
    if i ∈ xs then (enter xs s).state.vars.read i ∈ (enter xs s).ids
    else (enter xs s).state.vars.read i = s.vars.read i := by
  induction xs generalizing s with
  | nil => simp [enter]
  | cons x xs ih =>
    have h := ih (s.bind x)
    by_cases mem : i ∈ xs
    · simp only [mem,↓reduceIte] at h
      simp [enter,mem,h]
    rw [ite_eq_right mem] at h
    simp only [enter,h]
    by_cases eq : x = i <;> simp [State.bind,Names.read_write,eq,mem,Ne.symm]

theorem Scoped.freshen {d : AnfFunDecl} (src : Scoped d) : Scoped (freshenDecl d) := by
  unfold Scoped
  rw [formal_names]
  apply src.1.rename (formals d).state (formals d).ids
  intro i hi
  have e := entered (d.params.map Prod.fst) (State.start d) i
  rwa [ite_eq_left (src.2 i hi)] at e

theorem marks {xs : Vars} {s t : BitSet} (ok : markAll xs s = some t) :
    xs.Nodup ∧ (∀ i ∈ xs, s.contains i = false) ∧
    ∀ i, i ∈ xs ∨ s.contains i = true → t.contains i = true := by
  induction xs generalizing s with
  | nil => cases ok; simp
  | cons x xs ih =>
    simp only [markAll,mark] at ok
    split at ok <;> try contradiction
    rename_i ne
    obtain ⟨nd,none,all⟩ := ih (s := s.insert x) ok
    simp only [BitSet.contains_insert] at none all
    refine ⟨List.nodup_cons.mpr ⟨fun h => by simpa using none x h,nd⟩,?_,?_⟩
    · intro i h
      rcases List.mem_cons.mp h with rfl | h
      · exact Bool.eq_false_iff.mpr ne
      · simpa using (Bool.or_eq_false_iff.mp (none i h)).2
    · intro i h
      apply all
      simp only [List.mem_cons] at h
      simp [Bool.or_eq_true]
      grind

theorem formalNames (ps : Params) (i : Nat) :
    i ∈ ps.map Prod.fst ↔ i ∈ (formal ps).owned ∨ i ∈ (formal ps).borrowed := by
  induction ps with
  | nil => simp [formal]
  | cons p ps ih =>
    obtain ⟨x,m⟩ := p
    cases m <;> simp [formal,ih] <;> grind

theorem Scoped.check {d : AnfFunDecl} (src : Scoped d) (clean : NoShadowDecl d = true)
    (D : Decls) : checkDecl D d (perceusCompileDecl D d) = true := by
  obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp clean
  obtain ⟨seen,hs,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nd,_,mark⟩ := marks hs
  obtain ⟨eq,sub⟩ := ownerFilter d.params
  have read : Reads (formal d.params).owned (formal d.params).borrowed d.body :=
    fun i hi => (formalNames _ i).mp (src.2 i hi)
  have bound (i) (hi : i ∈ (formal d.params).owned ∨ i ∈ (formal d.params).borrowed) :=
    mark i (.inl ((formalNames _ i).mpr hi))
  rw [checkDecl,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨rfl,rfl,nd⟩,?_⟩
  unfold perceusCompileDecl compileDeclWith
  have owners := sub.nodup nd
  rw [formalPlain d.params]
  rw [← eq] at owners read bound ⊢
  exact src.1.linear owners read hb bound D _ _ _ (Nat.le_max_right _ _)
    _ (.refl _) [] _ (Nat.le_refl _)

/-- A mixed table may also contain functions from the recursive tree,
join and direct-call grammar. All callees share the same verified table. -/
def Covered (D : Decls) (d : AnfFunDecl) :=
  Supported D d ∨ (Scoped d ∧ NoShadowDecl d = true)

theorem table_sound {m : AnfModule} {args : List PureVal} {v : PureVal} {fuel : Nat}
    (decl : ∀ d ∈ m.funcs, checkDecl m.funcs d (perceusCompileDecl m.funcs d) = true)
    (run : evalPureModule fuel m args = some v) : Sound m args v := by
  have table (ds : Decls) (sub : ds ⊆ m.funcs) :
      checkDecls m.funcs ds (ds.map (fun d => perceusCompileDecl m.funcs d)) = true := by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons,checkDecls,decl d (sub (List.mem_cons_self ..))]
      exact ih (fun _ hi => sub (List.mem_cons_of_mem _ hi))
  apply finish _ run
  unfold evalPureModule at run
  split at run <;> try contradiction
  rename_i d hd
  have one := decl d (List.mem_of_getElem? hd)
  rw [checkDecl,Bool.and_eq_true,decide_eq_true_eq] at one
  simp only [checkPerceusModule,perceusCompileModule,compileDeclsIndexed_eq,
    hd,Option.any_some,Bool.and_eq_true]
  exact ⟨⟨rfl,entry_total hd one.1.2.2⟩,table _ (by exact fun _ h => h)⟩

theorem covered_sound {m : AnfModule} {args : List PureVal} {v : PureVal} {fuel : Nat}
    (source : ∀ d ∈ m.funcs, Covered m.funcs d)
    (run : evalPureModule fuel m args = some v) : Sound m args v := by
  have decl (d) (hd : d ∈ m.funcs) : checkDecl m.funcs d (perceusCompileDecl m.funcs d) = true :=
    (source _ hd).elim Supported.check (fun h => h.1.check h.2 _)
  exact table_sound decl run

theorem freshen_sound {m : AnfModule} {args : List PureVal} {v : PureVal} {fuel : Nat}
    (source : ∀ d ∈ m.funcs, Scoped d)
    (run : evalPureModule fuel m args = some v) : Sound (freshenModule m) args v := by
  rw [← freshenModule_evalPure_eq] at run
  refine covered_sound (fun d hd => .inr ⟨?_,freshenModule_noShadow m d hd⟩) run
  obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hd
  exact (source _ mem).freshen

end Sinter.Perceus.Production
