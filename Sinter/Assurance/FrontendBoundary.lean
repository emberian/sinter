/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! Properties of the actual output after specialization and freshening.
Two independent tests distinguish binder hygiene, recursive join scope,
and the arity at which the two source semantics call the same entry. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance
open Frontend Perceus Perceus.AlphaHygiene Cert Frontend.CicErasureSim

namespace Erasure

theorem distinct {ps : List Nat} {s t : BitSet} (ok : markAll ps s = some t) :
    ps.Nodup ∧ ∀ x ∈ ps, s.contains x = false := by
  induction ps generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [markAll,mark] at ok
    split at ok
    · contradiction
    next h =>
      obtain ⟨nd,free⟩ := ih (s := s.insert x) ok
      simp only [BitSet.contains_insert,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at free
      refine ⟨List.nodup_cons.mpr ⟨fun hx => (free x hx).1 rfl,nd⟩,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Bool.eq_false_iff.mpr h
      · exact (free y hy).2

private theorem formals {d : AnfFunDecl} (ok : NoShadowDecl d = true) :
    (d.params.map Prod.fst).Nodup := by
  unfold NoShadowDecl at ok
  cases h : markAll (d.params.map Prod.fst) {} with
  | none => rw [h] at ok; cases ok
  | some _ => exact (distinct h).1

mutual
private theorem raw_body {p : AnfModule} {Γ : Syntax.Scope} {js : Syntax.Joins} (e : AnfExp)
    (h : Syntax.body p Γ js e = true) : Syntax.body p Γ js e false = true := by
  cases e with
  | letVal _ _ b _ =>
    rw [Syntax.body,Bool.and_eq_true] at h ⊢
    exact ⟨h.1,raw_body b h.2⟩
  | ifScalar _ a b =>
    simp only [Syntax.body,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,raw_body a h.1.2⟩,raw_body b h.2⟩
  | jp _ _ a b =>
    simp only [Syntax.body,Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨rfl,h.1.1.2⟩,raw_body a h.1.2⟩,raw_body b h.2⟩
  | cases _ as d =>
    cases d with
    | none =>
      simp only [Syntax.body,Bool.and_true,Bool.and_eq_true] at h ⊢
      exact ⟨h.1,raw_arms as h.2⟩
    | some b =>
      simp only [Syntax.body,Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1,raw_arms as h.1.2⟩,raw_body b h.2⟩
  | _ => exact h
private theorem raw_arms {p : AnfModule} {Γ : Syntax.Scope} {js : Syntax.Joins} (as : List AnfAlt)
    (h : Syntax.arms p Γ js as = true) : Syntax.arms p Γ js as false = true := by
  match as with
  | [] => rfl
  | .mk _ _ _ a :: bs =>
    simp only [Syntax.arms,Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1,raw_body a h.1.2⟩,raw_arms bs h.2⟩
end

/-- The post-freshening check implies every original lexical condition. -/
theorem lexical {p : AnfModule} (scope : PureScope p) : LexicalScope p :=
  ⟨scope.1,fun d hd => ⟨formals (scope.2 d hd).1,raw_body _ (scope.2 d hd).2⟩⟩

/-- The production frontend runs the same freshener as the ownership pass. -/
theorem hygienic {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) :
    ∀ d ∈ p.funcs, NoShadowDecl d = true := by
  obtain ⟨_,_,_,_,hp,_⟩ := frontendStages env entry p rc compiled
  rw [hp]
  unfold Frontend.Specialize.compileAnf
  exact freshenModule_noShadow _

/-- All formals are distinct, including those of nested and specialized workers.
There is no typing, input, scope check or execution premise. -/
theorem parameters {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) :
    rc = perceusCompileModule p ∧ ∀ d ∈ p.funcs, (d.params.map Prod.fst).Nodup := by
  obtain ⟨_,_,_,_,_,hr⟩ := frontendStages env entry p rc compiled
  exact ⟨hr,fun d hd => formals (hygienic compiled d hd)⟩

/-- A terminating invocation certifies the entry and the *exact* arity,
even when other procedures are unreachable. -/
theorem entry_of_run {p : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (run : evalPureModule k p xs = some v) :
    ∃ d, p.funcs[p.entryFunc]? = some d ∧ d.params.length = xs.length := by
  unfold evalPureModule at run
  split at run
  · contradiction
  next d hd =>
    split at run
    next h => exact ⟨d,hd,eq_of_beq h⟩
    · contradiction

def bodies (p : AnfModule) :=
  p.funcs.all fun d => Syntax.body p (d.params.map Prod.fst) [] d.body

theorem scoped_iff {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) :
    PureScope p ↔ p.entryFunc < p.funcs.length ∧ bodies p = true := by
  refine ⟨fun h => ⟨h.1,List.all_eq_true.mpr fun d hd => (h.2 d hd).2⟩,?_⟩
  exact fun h => ⟨h.1,fun d hd => ⟨hygienic compiled d hd,List.all_eq_true.mp h.2 d hd⟩⟩

/-- Where both semantics apply, the consumed lambda telescope has the
same mask as the corresponding prefix of the decoded function. -/
theorem invoke_mask_prefix {env ρ e xs v resolve self ctx fn}
    (call : Invoke env ρ e xs v) (read : readExpr env resolve self ctx e = .ok fn) :
    fn.mask.take xs.length = invokeMask env ctx e := by
  induction call generalizing ctx fn with
  | done ev => cases ev <;> rfl
  | @bind ρ n ty body x xs v _ ih =>
    simp only [readExpr] at read
    cases h : readExpr env resolve self (binder env ctx ty :: ctx) body with
    | error => rw [h] at read; contradiction
    | ok f =>
      rw [h] at read
      cases read
      exact congrArg (List.cons (binder env ctx ty).zero) (ih h)

theorem masked_core (env : KEnv) (body : KExpr) (xs : List CicVal) :
    mathArgs env body (xs.map BoundaryValue.core) = runtimeArgs (invokeMask env [] body) xs := by
  unfold mathArgs runtimeArgs
  generalize invokeMask env [] body = ms
  induction ms generalizing xs with
  | nil => rfl
  | cons bit ms ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases bit
      · exact congrArg (List.cons (BoundaryValue.core x)) (ih xs)
      · exact ih xs

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

def digitsName := KName.mkSimple "digits"

open CicErasureSim.Examples in
/-- Append each predecessor to the decimal accumulator, starting at 1. -/
def digitsEnv : KEnv :=
  let product := call (.mkStr2 "Nat" "mul") [] [.bvar 0,num 10]
  let step := lam nat (lam nat (call (.mkStr2 "Nat" "add") [] [product,.bvar 1]))
  let loop := call (.mkStr2 "Nat" "rec") [one] [lam nat nat,num 1,step,.bvar 0]
  {decls := [.defn digitsName [] (piE nat nat) (lam nat loop) none]}

namespace Nonrecursive

/- Mutation of Syntax.body that withholds the join from its own body. -/
mutual
def body (p : AnfModule) (Γ : Syntax.Scope) (js : Syntax.Joins) : AnfExp → Bool
  | .ret a => Syntax.atom Γ a
  | .jmp i xs => js.lookup i == some xs.length && xs.all (Syntax.atom Γ)
  | .tailCall i xs => Syntax.arity p i xs.length && xs.all (Syntax.atom Γ)
  | .letVal x r b _ => Syntax.rhs p Γ r && body p (x::Γ) js b
  | .ifScalar c a b => Syntax.atom Γ c && body p Γ js a && body p Γ js b
  | .jp j ps a b => (js.lookup j).isNone && decide ps.Nodup && body p (ps++Γ) js a &&
      body p Γ ((j,ps.length)::js) b
  | .cases x as d => Γ.contains x && arms p Γ js as && match d with
      | none => true
      | some b => body p Γ js b
  | _ => false
def arms (p : AnfModule) (Γ : Syntax.Scope) (js : Syntax.Joins) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ ps b :: bs => decide ps.Nodup && body p (ps++Γ) js b && arms p Γ js bs
end

def allBodies (p : AnfModule) :=
  p.funcs.all fun d => body p (d.params.map Prod.fst) [] d.body

def wf (p : AnfModule) :=
  p.entryFunc < p.funcs.length ∧ ∀ d ∈ p.funcs,
    NoShadowDecl d = true ∧ body p (d.params.map Prod.fst) [] d.body = true

end Nonrecursive

/-- #tooth. A real Nat.rec loop passes the recursive scope check.
Removing just the binding from the loop step rejects the same output. -/
theorem tooth_recursive_join :
    ConePure digitsEnv digitsName ∧
    ∃ p rc, compileKernelToAnf digitsEnv digitsName = .ok (p,rc) ∧
      evalPureModule 128 p [.scalar 4] = some (.scalar 10123) ∧
      PureWf p ∧ ¬ Nonrecursive.wf p := by
  have check : (match compileKernelToAnf digitsEnv digitsName with
    | .ok (m,_) => decide (m.entryFunc < m.funcs.length) && bodies m && m.funcs.all scalarDecl &&
        !Nonrecursive.allBodies m && match evalPureModule 128 m [.scalar 4] with
      | some (.scalar n) => n == 10123
      | _ => false
    | _ => false) = true := by decide +kernel
  constructor
  · refine ⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · split at check
    next m rc h =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨ok,abi⟩,bad⟩,run⟩ := check
      refine ⟨m,rc,h,?_,⟨(scoped_iff h).mpr ok,abi⟩,fun wf => ?_⟩
      · split at run
        next n ev => exact (eq_of_beq run : n = 10123) ▸ ev
        · contradiction
      · have yes : Nonrecursive.allBodies m = true :=
          List.all_eq_true.mpr fun d hd => (wf.2 d hd).2
        rw [yes] at bad
        contradiction
    · contradiction

theorem join_obstruction :
    ¬ (∀ {env name p rc}, ConePure env name →
      compileKernelToAnf env name = .ok (p,rc) → Nonrecursive.wf p) := by
  obtain ⟨cone,_,_,compiled,_,_,bad⟩ := tooth_recursive_join
  exact fun scope => bad (scope cone compiled)

def ignoreName := KName.mkSimple "ignoreType"
def ignoreType : KEnv :=
  let u := KExpr.sort (.succ .zero)
  { decls := [.defn ignoreName [] (.forallE .anonymous u (.const (.mkSimple "Nat") []))
      (.lam .anonymous u (.lit (.natVal 42))) none] }

/-- Original event relation with the full source argument vector on
the mathematical branch. The kernel branch is unchanged. -/
inductive Unmasked (env : KEnv) (entry : KName) : Event → Prop where
  | kernel {fuel xs v us fn} :
      CicErasureSim.decode env (.const entry us) = .ok fn → fn.mask.length = xs.length →
      evalCicApp fuel env entry xs us = some v →
      Unmasked env entry ⟨runtimeArgs fn.mask xs,.core v⟩
  | math {ps ty body xs v} : env.findDecl? entry = some (.defn entry ps ty body none) →
      Invoke env [] body xs v → Unmasked env entry ⟨xs,v⟩

/-- #tooth. The repaired events are both nullary. Exposing the erased
binder changes just the mathematical event to a unary call. -/
theorem tooth_erased_arity :
    ConePure ignoreType ignoreName ∧
    (compileKernelToAnf ignoreType ignoreName).toOption.isSome = true ∧
    CicSemantics ignoreType ignoreName ⟨[],.core (.nat 42)⟩ ∧
    CicSemantics ignoreType ignoreName ⟨[],.nat 42⟩ ∧
    Unmasked ignoreType ignoreName ⟨[],.core (.nat 42)⟩ ∧
    Unmasked ignoreType ignoreName ⟨[.core .erasedTypeOrProp],.nat 42⟩ := by
  let ty := KExpr.forallE .anonymous (.sort (.succ .zero)) (.const (.mkSimple "Nat") [])
  let body := KExpr.lam .anonymous (.sort (.succ .zero)) (.lit (.natVal 42))
  have decl : ignoreType.findDecl? ignoreName = some (.defn ignoreName [] ty body none) := rfl
  have call : Invoke ignoreType [] body [.core .erasedTypeOrProp] (.nat 42) :=
    .bind (.done (.nat _))
  refine ⟨⟨⟨_,_,_,decl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,by decide +kernel,
    ?_,.math (xs := [.core .erasedTypeOrProp]) decl call,?_,.math decl call⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  all_goals
    exact .kernel (fuel := 8) (us := []) (xs := [.erasedTypeOrProp])
      (fn := ⟨.delta (.lam true (.nat 42)),[true]⟩) rfl rfl rfl

/-- Even the execution part of the unmasked contract alone forces the
unique ANF entry to have both arity zero and arity one. -/
def UnmaskedSimulation : Prop :=
  ∀ {env entry p rc}, ConePure env entry → compileKernelToAnf env entry = .ok (p,rc) →
    ∀ e xs, Unmasked env entry e → Arguments p.funcs e.args xs →
      ∃ v, Represents p.funcs e.reply v ∧ ∃ fuel, evalPureModule fuel p xs = some v

theorem arity_obstruction : ¬ UnmaskedSimulation := by
  intro sound
  obtain ⟨pureCone,ok,_,_,kernel,math⟩ := tooth_erased_arity
  cases h : compileKernelToAnf ignoreType ignoreName with
  | error => rw [h] at ok; contradiction
  | ok out =>
    obtain ⟨p,rc⟩ := out
    have sim := sound pureCone h
    obtain ⟨_,_,_,r⟩ := sim _ [] kernel .nil
    obtain ⟨_,_,_,s⟩ := sim _ _ math (.cons (.core .erased) .nil)
    obtain ⟨d,hd,ha⟩ := entry_of_run r
    obtain ⟨d',hd',hb⟩ := entry_of_run s
    rw [hd] at hd'
    cases hd'
    exact Nat.zero_ne_one (ha.symm.trans hb)

open CicErasureSim.Examples in
/-- A proposition and its proof disappear between two live arguments.
The original de Bruijn indices still select the first and last inputs. -/
theorem dependent_mask (a b : Nat) :
    let body := lam nat (lam (.sort .zero) (lam (.bvar 0) (lam nat
      (call (.mkStr2 "Nat" "add") [] [.bvar 3,.bvar 0]))))
    let xs := [BoundaryValue.nat a,.core .erasedTypeOrProp,.core .erasedTypeOrProp,.nat b]
    invokeMask ignoreType [] body = [false,true,true,false] ∧
    mathArgs ignoreType body xs = [.nat a,.nat b] ∧
    Invoke ignoreType [] body xs (.nat (a+b)) :=
  ⟨rfl,rfl,.bind (.bind (.bind (.bind (.done (.add (.var rfl) (.var rfl))))))⟩

end Erasure
end Sinter.Assurance
