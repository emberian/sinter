/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AnfRules
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance
open Frontend Perceus

def testEnv (ρ : PureEnv) (test : Nat) (b : Bool) := ρ.bind test (flag b)

def intFrame (ρ : PureEnv) (test mag pred : Nat) (z : Int) :=
  let ρ' := (testEnv ρ test (decide (z < 0))).bind mag (natural z.natAbs)
  if z < 0 then ρ'.bind pred (natural (z.natAbs-1)) else ρ'

/-- The minor IH sees the source constructor field, even on the asymmetric
endpoint of the signed immediate interval. No proof depends on its size. -/
def IntSite (a : AnfAtom) (test mag pred : Nat) (pos neg : AnfExp) (s : Site) :=
  ∃ k us m x l r extra z,
    s.term = elimExpr "Int" k us m x l r extra ∧
    CicEval s.env s.scope x (.int z) ∧
    CicEval s.env s.scope (intMinor l r extra z) s.value ∧
    evalPureAtom s.regs a = some (integer z) ∧
    evalPureAtom (testEnv s.regs test (decide (z < 0))) a = some (integer z) ∧
    mag ≠ test ∧
    Runs (intFrame s.regs test mag pred z) (if z < 0 then neg else pos) s.out

def intRule (a : AnfAtom) (test mag pred : Nat) (pos neg : AnfExp) :
    VerifiedLoweringRule (IntSite a test mag pred pos neg) where
  code :=
    .letVal test (.runtimeCall (.numeric .ilt) [a,.scalar 0]) <|
    .letVal mag (.runtimeCall (.numeric .abs) [a]) <|
    .ifScalar (.var test)
      (.letVal pred (.runtimeCall (.numeric .sub) [.var mag,.scalar 1]) neg) pos
  simulation := by
    rintro s ⟨k,us,m,x,l,r,extra,z,eq,major,minor,input,still,ne,arm⟩
    constructor
    · rw [eq]; exact .intElim major minor
    · refine .bind (.num (atoms₂ input (show evalPureAtom s.regs (.scalar 0) =
          some (integer 0) from rfl)) (.ilt z 0)) ?_
      refine .bind (.num (vs := [integer z]) ?_ (.abs z)) ?_
      · simp only [evalPureAtoms,still,testEnv] at *
      · refine .branch (b := decide (z < 0)) ?_ ?_
        · simp only [evalPureAtom,lookup_other ne,lookup_bind]
        · by_cases hz : z < 0
          · simp only [hz,decide_true,↓reduceIte] at arm ⊢
            refine .bind (.num (atoms₂ ?_ (show evalPureAtom _ (.scalar 1) =
              some (natural 1) from rfl)) (.minus z.natAbs 1)) ?_
            · exact lookup_bind _ _ _
            · simpa only [intFrame,testEnv,hz,decide_true,↓reduceIte] using arm
          · simpa only [intFrame,testEnv,hz,decide_false,↓reduceIte,Bool.false_eq_true] using arm

def BoolSite (a : AnfAtom) (yes no : AnfExp) (s : Site) :=
  ∃ k us m x l r extra b,
    s.term = elimExpr "Bool" k us m x l r extra ∧
    CicEval s.env s.scope x (.bool b) ∧
    CicEval s.env s.scope (betaApps (if b then r else l) extra) s.value ∧
    evalPureAtom s.regs a = some (flag b) ∧ Runs s.regs (if b then yes else no) s.out

def boolRule (a : AnfAtom) (yes no : AnfExp) :
    VerifiedLoweringRule (BoolSite a yes no) where
  code := .ifScalar a yes no
  simulation := by
    rintro s ⟨k,us,m,x,l,r,extra,b,eq,major,minor,input,arm⟩
    refine ⟨?_,.branch input arm⟩
    rw [eq]; exact .boolElim major minor

def NatSite (a : AnfAtom) (test pred : Nat) (succ zero : AnfExp) (s : Site) :=
  ∃ us m x l r extra n,
    s.term = elimExpr "Nat" .cases us m x l r extra ∧
    CicEval s.env s.scope x (.nat n) ∧ CicEval s.env s.scope (natMinor l r extra n) s.value ∧
    evalPureAtom s.regs a = some (natural n) ∧
    let ρ := testEnv s.regs test (decide (0 < n))
    evalPureAtom ρ a = some (natural n) ∧
    (if 0 < n then Runs (ρ.bind pred (natural (n-1))) succ s.out else Runs ρ zero s.out)

def natRule (a : AnfAtom) (test pred : Nat) (succ zero : AnfExp) :
    VerifiedLoweringRule (NatSite a test pred succ zero) where
  code := .letVal test (.runtimeCall (.numeric .lt) [.scalar 0,a]) <|
    .ifScalar (.var test) (.letVal pred (.runtimeCall (.numeric .sub) [a,.scalar 1]) succ) zero
  simulation := by
    rintro s ⟨us,m,x,l,r,extra,n,eq,major,minor,input,still,arm⟩
    constructor
    · rw [eq]; exact .natCases major minor
    · refine .bind (.num (atoms₂ (show evalPureAtom s.regs (.scalar 0) =
          some (natural 0) from rfl) input) (.lt 0 n)) ?_
      refine .branch (b := decide (0 < n)) (lookup_bind _ _ _) ?_
      by_cases hn : 0 < n
      · simp only [hn,decide_true,↓reduceIte] at arm still ⊢
        exact .bind (.num (atoms₂ still rfl) (.minus n 1)) arm
      · simpa only [testEnv,hn,decide_false,↓reduceIte,Bool.false_eq_true] using arm

/-- The lexical loop used by lowerNatRecFixpoint. A step can be arbitrary
ANF, including a nested join. Its contract is to jump with the next pair. -/
structure Loop where
  label : Nat
  i : Nat
  acc : Nat
  test : Nat
  bound : AnfAtom
  init : AnfAtom
  step : AnfExp
  finish : AnfExp

def Loop.frame (l : Loop) (s : Site) (f : Nat → Value) (i : Nat) :=
  s.regs.bindMany [l.i,l.acc] [natural i,encode s.closures (f i)]

def Loop.body (l : Loop) : AnfExp :=
  .letVal l.test (.runtimeCall (.numeric .lt) [.var l.i,l.bound])
    (.ifScalar (.var l.test) l.step l.finish)

structure FoldSite (l : Loop) (s : Site) (us : List KLevel) (m x z step : KExpr)
    (n : Nat) (f : Nat → Value) : Prop where
  expr : s.term = elimExpr "Nat" .inductionRec us m x z step []
  major : CicEval s.env s.scope x (.nat n)
  base : CicEval s.env s.scope z (f 0)
  ih : ∀ i, i < n → CicEval s.env (f i :: s.scope)
    (betaApps (liftBVar 0 1 step) [.lit (.natVal i),.bvar 0]) (f (i+1))
  value : s.value = f n
  init : evalPureAtom s.regs l.init = some (encode s.closures (f 0))
  index : ∀ i, i ≤ n → (l.frame s f i).lookup? l.i = some (natural i)
  bound : ∀ i, i ≤ n → evalPureAtom (l.frame s f i) l.bound = some (natural n)
  next : ∀ i, i < n → Runs (testEnv (l.frame s f i) l.test true) l.step
    (.jump l.label [natural (i+1),encode s.closures (f (i+1))])
  done : Runs (testEnv (l.frame s f n) l.test false) l.finish s.out
  escapes : ∀ vs, s.out ≠ .jump l.label vs

def foldRule (l : Loop) :
    VerifiedLoweringRule (fun s => ∃ us m x z step n f, FoldSite l s us m x z step n f) where
  code := .jp l.label [l.i,l.acc] l.body (.jmp l.label [.scalar 0,l.init])
  simulation := by
    rintro s ⟨us,m,x,z,step,n,f,H⟩
    constructor
    · rw [H.expr,H.value]
      refine .natRec H.major ?_
      suffices ∀ i, i ≤ n → CicFold s.env s.scope z step i (f i) from this n (Nat.le_refl n)
      intro i
      induction i with
      | zero => exact fun _ => .zero H.base
      | succ i ih => exact fun hi => .succ (ih (by omega)) (H.ih i hi)
    · refine .jp (.jump (atoms₂ (show evalPureAtom s.regs (.scalar 0) =
          some (natural 0) from rfl) H.init)) ?_
      suffices ∀ d i, i + d = n → Drive s.regs l.label [l.i,l.acc] l.body
          (.jump l.label [natural i,encode s.closures (f i)]) s.out from this n 0 (by omega)
      intro d
      induction d with
      | zero =>
        intro i hi
        simp only [Nat.add_zero] at hi
        subst i
        refine .next rfl (e := s.out) ?_ ?_
        · refine .bind (.num (atoms₂ (H.index n (by omega)) (H.bound n (by omega))) (.lt n n)) ?_
          refine .branch (b := decide (n < n)) (lookup_bind _ _ _) ?_
          simpa only [Loop.frame,testEnv,Nat.lt_irrefl,decide_false,↓reduceIte,Bool.false_eq_true] using H.done
        · cases eq : s.out with
          | done v => exact .done v
          | jump k vs =>
            refine .outer ?_ vs
            intro h
            subst k
            exact H.escapes vs eq
      | succ d ih =>
        intro i hi
        have lt : i < n := by omega
        refine .next rfl ?_ (ih (i+1) (by omega))
        refine .bind (.num (atoms₂ (H.index i (Nat.le_of_lt lt)) (H.bound i (Nat.le_of_lt lt))) (.lt i n)) ?_
        refine .branch (b := decide (i < n)) (lookup_bind _ _ _) ?_
        simpa only [Loop.frame,testEnv,lt,decide_true,↓reduceIte] using H.next i lt

/-- A sparse case split constructs an alternative continuation for
    each predecessor, without inspecting its IH. Only discard delayed
    values: the zero arm, successor result and final argument must all
    be genuine lambdas under the current erasure policy. -/
def natCaseStep? (skipped : KExpr → Bool) (zero step : KExpr) (extra : List KExpr) :
    Option KExpr :=
  match zero, step, extra with
  | .lam _ zty _, .lam p pty (.lam _ _ (body@(.lam _ sty _))), [.lam _ aty _] =>
    if skipped zty || skipped sty || skipped aty then none else
      -- Inverse weakening checks the whole body, including domains
      -- and nested binders. No free occurrence of the IH can survive.
      let arm := substBVar0 0 (.sort .zero) body
      if liftBVar 0 1 arm = body then some (.lam p pty arm) else none
  | _, _, _ => none

private theorem undoWeakening (depth : Nat) (value e : KExpr) :
    substBVar0 depth value (liftBVar depth 1 e) = e := by
  induction e generalizing depth with
  | bvar i =>
    by_cases h : depth ≤ i
    · have hn : i + 1 ≠ depth := by omega
      simp [liftBVar,substBVar0,h,show i + 1 > depth by omega,hn]
    · simp [liftBVar,substBVar0,h,show i ≠ depth by omega,show ¬ i > depth by omega]
  | _ => simp_all only [liftBVar,substBVar0]

/-- Supply an arbitrary recursive result under the predecessor binder. -/
def supplyIH (step ih : KExpr) : KExpr :=
  match step with
  | .lam p pt (.lam _ _ body) => .lam p pt (substBVar0 0 ih body)
  | _ => step

theorem natCaseStep?_sound {skipped : KExpr → Bool} {zero step reduced : KExpr} {extra}
    (ok : natCaseStep? skipped zero step extra = some reduced) (ih : KExpr) :
    supplyIH step ih = reduced := by
  unfold natCaseStep? at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i h
  cases Option.some.inj ok
  unfold supplyIH
  simp only
  congr 1
  exact (congrArg (substBVar0 0 ih) h).symm.trans (undoWeakening _ _ _)

/-- For every interpretation of a predecessor minor and every encoding
    of the IH, the checked step makes the dependent fold a single case.
    This also covers function-valued motives with a delayed default. -/
theorem natCaseStep?_rec.{u} {skipped : KExpr → Bool} {zero step reduced : KExpr} {extra}
    (ok : natCaseStep? skipped zero step extra = some reduced)
    {motive : Nat → Sort u} (base : motive 0)
    (encode : ∀ i, motive i → KExpr) (arm : KExpr → ∀ i, motive (i+1)) (n : Nat) :
    Nat.rec (motive := motive) base
      (fun i ih => arm (supplyIH step (encode i ih)) i) n =
      Nat.casesOn (motive := motive) n base (arm reduced) := by
  cases n with
  | zero => rfl
  | succ n => simp only [natCaseStep?_sound ok]

end Sinter.Assurance
