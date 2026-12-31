/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendArithmetic

/-! A family of natural recursors at the production module boundary.
Both operands of the step and the trip count are runtime data. The step
reads the index before incrementing it. The two joins capture the same
entry environment across iterations. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 600000
namespace Sinter.Assurance.Erasure
open Frontend Perceus CicErasureSim

theorem applyArgs_more {f v : CicVal} {xs : List CicVal} {k n : Nat}
    (h : applyArgs k f xs = some v) (le : k ≤ n) : applyArgs n f xs = some v := by
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih =>
    cases f <;> try contradiction
    rw [applyArgs] at h ⊢
    obtain ⟨g,step,rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨g,reduce_mono step le,ih rest⟩

theorem evalCicApp_more {E : KEnv} {entry : KName} {us : List KLevel}
    {v : CicVal} {xs : List CicVal} {k n : Nat}
    (h : evalCicApp k E entry xs us = some v) (le : k ≤ n) :
    evalCicApp n E entry xs us = some v := by
  unfold evalCicApp evalCic at h ⊢
  obtain ⟨f,hd,app⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨fn,dec,head⟩ := Option.bind_eq_some_iff.mp hd
  exact Option.bind_eq_some_iff.mpr
    ⟨f,Option.bind_eq_some_iff.mpr ⟨fn,dec,reduce_mono head le⟩,applyArgs_more app le⟩

namespace Fold
open CicErasureSim.Examples Production

private def opName : NatArith → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"

private def expression (p q : NatArith) : KExpr :=
  let x := op2 "Nat" (opName p) (.bvar 0) (.bvar 3)
  let step := lam nat (lam nat (op2 "Nat" (opName q) x (.bvar 1)))
  call (.mkStr2 "Nat" "rec") [one] [lam nat nat,.bvar 2,step,.bvar 0]

def source (p q : NatArith) : KEnv :=
  {decls := [.defn root [] (piE nat (piE nat (piE nat nat)))
    (lam nat (lam nat (lam nat (expression p q)))) none]}

def iterate (p q : NatArith) (base : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, i, acc => iterate p q base n (i+1) (q.compute (p.compute acc base) i)

private def body (p q : NatArith) : AnfExp :=
  .letVal 12 (.runtimeCall (.numeric .lt) [.var 8,.var 4])
    (.ifScalar (.var 12)
      (.letVal 14 (.runtimeCall (.numeric p.numOp) [.var 10,.var 2])
        (.letVal 16 (.runtimeCall (.numeric q.numOp) [.var 14,.var 8])
          (.letVal 18 (.runtimeCall (.numeric .add) [.var 8,.scalar 1])
            (.jmp 0 [.var 18,.var 16]))))
      (.jmp 1 [.var 10]))

private def program (p q : NatArith) : AnfModule :=
  ⟨[{name := "entry", params := [(0,.owned),(2,.owned),(4,.owned)], nextFreshId := 20
     signature := {slots := [(0,.scannedPtr 0,false),(2,.scannedPtr 0,false),(4,.scannedPtr 0,false)]}
     origin := some {decl := root}
     body := .jp 1 [6] (.ret (.var 6)) (.jp 0 [8,10] (body p q) (.jmp 0 [.scalar 0,.var 0]))}],0⟩

private def prim (op : NatArith) (a b : Term) :=
  Term.app false (.app false (.lam false (.lam false (.natPrim op))) a) b

private def step (p q : NatArith) :=
  Term.lam false (prim q (prim p (.var 0) (.var 3)) (.var 1))

private def decoder (p q : NatArith) : CicErasureSim.Source :=
  let recFn := Term.lam true (.lam false (.lam false (.lam false (.natLoop 0))))
  let x := Term.app false (.app true recFn .erased) (.var 2)
  let y := Term.app false (.app false x (.lam false (step p q))) (.var 0)
  ⟨.delta (.lam false (.lam false (.lam false y))),[false,false,false]⟩

variable (p q : NatArith)

private def Builds : Prop :=
    compileKernelToAnf (source p q) root =
      .ok (program p q,perceusCompileModule (program p q))

-- Keep independent conversions separate so the kernel can release the
-- compiled syntax before checking the next operator.
private theorem adds : Builds .add q := by cases q <;> unfold Builds <;> witness_refl
private theorem subs : Builds .sub q := by cases q <;> unfold Builds <;> witness_refl
private theorem muls : Builds .mul q := by cases q <;> unfold Builds <;> witness_refl

private theorem compiles : Builds p q := by
  cases p
  · exact adds q
  · exact subs q
  · exact muls q

private theorem decodes :
    CicErasureSim.decode (source p q) (.const root []) = .ok (decoder p q) := by
  cases p <;> cases q <;> witness_refl

private def closure (p q : NatArith) (x b n : CicVal) :=
  CicVal.closure false (step p q) [n,b,x]

private theorem expose (k : Nat) (x b n : CicVal) :
    evalCicApp (k+12) (source p q) root [x,b,n] =
      reduce (k+11) [n,closure p q x b n,x,.erasedTypeOrProp,n,b,x] (.natLoop 0) := by
  unfold evalCicApp evalCic
  rw [decodes]
  let u := reduce (k+11) [n,closure p q x b n,x,.erasedTypeOrProp,n,b,x] (.natLoop 0)
  change (u.bind fun w => some w) = u
  cases u <;> rfl

private def enterStep := Term.app false (.app false (.var 0) (.var 1)) (.var 2)

private theorem step_eval (k i a b : Nat) (x n : CicVal) :
    reduce (k+10) [closure p q x (.nat b) n,.nat i,.nat a] enterStep =
      some (.nat (q.compute (p.compute a b) i)) := rfl

private theorem step_inv {k i : Nat} {a b x n w : CicVal}
    (ev : reduce k [closure p q x b n,.nat i,a] enterStep = some w) :
    ∃ u v, a = .nat u ∧ b = .nat v := by
  have h := reduce_mono ev (Nat.le_add_right k 10)
  cases a <;> first | contradiction | skip
  cases b <;> first | contradiction | exact ⟨_,_,rfl,rfl⟩

private def initial (x b : PureVal) (n : Nat) : PureEnv :=
  [(4,.nat n),(2,b),(0,x)]

private def joins (p q : NatArith) (x b : PureVal) (n : Nat) : List PureJp :=
  [⟨0,[8,10],initial x b n,body p q⟩,⟨1,[6],initial x b n,.ret (.var 6)⟩]

private def run (p q : NatArith) (ds : List AnfFunDecl) (x b : PureVal)
    (n k i : Nat) (a : PureVal) :=
  evalPureExp k ds ((initial x b n).bindMany [8,10] [.nat i,a])
    (joins p q x b n) (body p q)

variable (ds : List AnfFunDecl)

private theorem finish (x b : PureVal) (n : Nat) (a : PureVal) :
    run p q ds x b n 4 n a = some a := by
  have h : evalPureRhs 3 ds ((initial x b n).bindMany [8,10] [.nat n,a])
      (.runtimeCall (.numeric .lt) [.var 8,.var 4]) = some (.scalar 0) :=
    (RuntimeOp.numeric_lt n n).trans (by rw [ite_eq_right (Nat.lt_irrefl n)])
  unfold run
  rw [body,evalPureExp,h]
  rfl

private theorem advance (x : PureVal) (n k i a b : Nat) (lt : i < n) :
    run p q ds x (.nat b) n (k+6) i (.nat a) =
      run p q ds x (.nat b) n k (i+1) (.nat (q.compute (p.compute a b) i)) := by
  let ρ := (initial x (.nat b) n).bindMany [8,10] [.nat i,.nat a]
  let js := joins p q x (.nat b) n
  have test : evalPureRhs (k+5) ds ρ (.runtimeCall (.numeric .lt) [.var 8,.var 4]) =
      some (.scalar 1) := (RuntimeOp.numeric_lt i n).trans (by rw [ite_eq_left lt])
  let σ := ρ.bind 12 (.scalar 1)
  have first : evalPureRhs (k+3) ds σ (.runtimeCall (.numeric p.numOp) [.var 10,.var 2]) =
      some (.nat (p.compute a b)) := RuntimeOp.numeric_arithmetic p a b
  let τ := σ.bind 14 (.nat (p.compute a b))
  have second : evalPureRhs (k+2) ds τ (.runtimeCall (.numeric q.numOp) [.var 14,.var 8]) =
      some (.nat (q.compute (p.compute a b) i)) := RuntimeOp.numeric_arithmetic q _ _
  let υ := τ.bind 16 (.nat (q.compute (p.compute a b) i))
  have inc : evalPureRhs (k+1) ds υ (.runtimeCall (.numeric .add) [.var 8,.scalar 1]) =
      some (.nat (i+1)) := RuntimeOp.numeric_arithmetic .add i 1
  unfold run
  rw [body,evalPureExp,test]
  change evalPureExp (k+4) ds σ js
    (.letVal 14 (.runtimeCall (.numeric p.numOp) [.var 10,.var 2])
      (.letVal 16 (.runtimeCall (.numeric q.numOp) [.var 14,.var 8])
        (.letVal 18 (.runtimeCall (.numeric .add) [.var 8,.scalar 1])
          (.jmp 0 [.var 18,.var 16])))) = _
  rw [evalPureExp,first]
  change evalPureExp (k+3) ds τ js _ = _
  rw [evalPureExp,second]
  change evalPureExp (k+2) ds υ js _ = _
  rw [evalPureExp,inc]
  rfl

private theorem execute (x : PureVal) (n i a b : Nat) :
    run p q ds x (.nat b) (i+n) (6*n+4) i (.nat a) =
      some (.nat (iterate p q b n i a)) := by
  induction n generalizing i a with
  | zero => exact finish ..
  | succ n ih =>
    rw [show 6*(n+1)+4 = 6*n+4+6 by omega,advance (lt := by omega),iterate,
      show i+(n+1) = i+1+n by omega]
    exact ih _ _

private theorem pure (a b n : Nat) :
    evalPureModule (6*n+7) (program p q) [.nat a,.nat b,.nat n] =
      some (.nat (iterate p q b n 0 a)) := by
  have h := execute p q (program p q).funcs (.nat a) n 0 a b
  rw [Nat.zero_add] at h
  exact h

private theorem loopNext {k n i : Nat} {f a w z : CicVal} {rest : List CicVal}
    (first : reduce k [f,.nat i,a] enterStep = some w)
    (tail : reduce k [.nat n,f,w] (.natLoop (i+1)) = some z) :
    reduce (k+1) (.nat (n+1) :: f :: a :: rest) (.natLoop i) = some z := by
  change ((reduce k [f,.nat i,a] enterStep).bind
    fun acc => reduce k [.nat n,f,acc] (.natLoop (i+1))) = _
  rw [first]
  exact tail

private theorem reduceLoop (x y : CicVal) (b n i a : Nat) (rest : List CicVal) :
    reduce (n+11) (.nat n :: closure p q x (.nat b) y :: .nat a :: rest) (.natLoop i) =
      some (.nat (iterate p q b n i a)) := by
  induction n generalizing i a rest with
  | zero => rfl
  | succ n ih =>
    exact loopNext (k := n+11) (n := n) (i := i) (rest := rest)
      (step_eval p q (n+1) i a b x y)
      (ih (i+1) (q.compute (p.compute a b) i) [])

theorem kernel (a b n : Nat) :
    evalCicApp (n+12) (source p q) root [.nat a,.nat b,.nat n] =
      some (.nat (iterate p q b n 0 a)) := by
  rw [expose]
  exact reduceLoop p q (.nat a) (.nat n) b n 0 a [.erasedTypeOrProp,.nat n,.nat b,.nat a]

/-- The zero arm only needs the bound. Even nonnumeric seeds and
functional values must pass through it without inspecting the radix. -/
inductive Answer (p q : NatArith) : Event → Prop where
  | zero (x b : CicVal) :
      Answer p q ⟨[.core x,.core b,.core (.nat 0)],.core x⟩
  | numeric (a b n : Nat) :
      Answer p q ⟨[.core (.nat a),.core (.nat b),.core (.nat n)],.core (.nat (iterate p q b n 0 a))⟩

private theorem result {x b n v : CicVal} {k : Nat}
    (ev : evalCicApp k (source p q) root [x,b,n] = some v) :
    Answer p q ⟨[.core x,.core b,.core n],.core v⟩ := by
  have app := evalCicApp_more ev (Nat.le_add_right k 12)
  rw [expose] at app
  obtain ⟨u,f,z,hn,hf,hz,arms⟩ := loop_inv app
  change some n = some (.nat u) at hn
  change some (closure p q x b n) = some f at hf
  change some x = some z at hz
  cases hn; cases hf; cases hz
  rcases arms with ⟨rfl,rfl⟩ | ⟨_,_,stepOk,_⟩
  · exact .zero _ _
  obtain ⟨a,b,rfl,rfl⟩ := step_inv p q stepOk
  have r := kernel p q a b u
  rw [expose] at r
  cases reduce_unique app r
  exact .numeric _ _ _

theorem event (e : Event) : CicSemantics (source p q) root e ↔ Answer p q e := by
  constructor
  · intro ev
    cases ev with
    | @kernel fuel xs v us fn dec len app =>
      cases us with
      | cons u us =>
        have bad : CicErasureSim.decode (source p q) (.const root (u::us)) = .error .unsupported := rfl
        rw [bad] at dec
        contradiction
      | nil =>
        rw [decodes] at dec
        cases dec
        change 3 = xs.length at len
        match xs with
        | [x,b,n] => exact result p q app
        | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    | @math ps ty body xs v decl call =>
      have d : (source p q).findDecl? root = some (.defn root [] (piE nat (piE nat (piE nat nat)))
          (lam nat (lam nat (lam nat (expression p q)))) none) := rfl
      rw [d] at decl
      cases decl
      obtain ⟨_,eq,eval⟩ := invoke_body call
      rw [← call.mask_length []] at eq
      change some (expression p q) = _ at eq
      cases eq
      cases eval
  · intro ev
    cases ev with
    | zero x b =>
      exact .kernel (fuel := 12) (fn := decoder p q) (us := []) (xs := [x,b,.nat 0])
        (decodes p q) rfl (by rw [expose]; rfl)
    | numeric a b n =>
      exact .kernel (fuel := n+12) (fn := decoder p q) (us := []) (xs := [.nat a,.nat b,.nat n])
        (decodes p q) rfl (kernel p q a b n)

set_option maxHeartbeats 400000

private theorem simulation {e : Event} {vs : List PureVal} (h : Answer p q e)
    (args : Arguments (program p q).funcs e.args vs) :
    ∃ w, Represents (program p q).funcs e.reply w ∧ ∃ k, evalPureModule k (program p q) vs = some w := by
  cases h with
  | zero x b =>
    cases args with
    | @cons _ a _ _ first tail =>
      cases tail with
      | @cons _ base _ _ _ more =>
        cases more with
        | cons count last =>
          cases last
          cases count with
          | core rc =>
            cases rc
            exact ⟨a,first,7,finish p q (program p q).funcs a base 0 a⟩
  | numeric x b n =>
    cases args with
    | cons first tail =>
      cases tail with
      | cons second more =>
        cases more with
        | cons count last =>
          cases last
          cases first with
          | core ra =>
            cases second with
            | core rb =>
              cases count with
              | core rc =>
                cases ra; cases rb; cases rc
                exact ⟨_,.core (.nat _),_,pure p q x b n⟩

private theorem wellFormed :
    (bodies (program p q) && (program p q).funcs.all scalarDecl &&
      RcSound.accepted (program p q)) = true := by
  cases p <;> cases q <;> witness_refl

private theorem stagesOf
    (compiled : compileKernelToAnf (source p q) root =
      .ok (program p q,perceusCompileModule (program p q))) :
    let m := program p q
    let rc := perceusCompileModule m
    PureWf m ∧ Realized (source p q) root m rc ∧
      ∀ {xs v k}, evalPureModule k m xs = some v → ∃ r h, Owned rc xs v r h := by
  intro m rc
  have ok := wellFormed p q
  simp only [Bool.and_eq_true] at ok
  have scope := (scoped_iff compiled).mpr ⟨Nat.zero_lt_succ _,ok.1.1⟩
  exact ⟨⟨scope,ok.1.2⟩,⟨scope,rfl,fun e _ ev => simulation p q ((event p q e).mp ev)⟩,
    fun run => owned_of_checked ok.2 run⟩

private theorem output_eq : output (source p q) = program p q := by
  have h := compiles p q
  unfold Builds at h
  rw [output,h]
  rfl

/-- All nine choices of natural arithmetic in the two positions.
No bound on the seed, radix, loop count or intermediate results. -/
theorem stages :
    let m := output (source p q)
    let rc := perceusCompileModule m
    ConePure (source p q) root ∧ Accepted (source p q) ∧ Realized (source p q) root m rc ∧
      ∀ {xs v k}, evalPureModule k m xs = some v → ∃ r h, Owned rc xs v r h := by
  have compiled := compiles p q
  obtain ⟨wf,rest⟩ := stagesOf p q compiled
  unfold Accepted
  rw [output_eq]
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,?_,checkRules_sound rfl⟩,⟨wf,compiled⟩,rest⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    trivial
  · change [root].Nodup
    simp

/-- Both entry joins execute on the optimized table. The RC execution
has the same result, including any promotion to a fresh magnitude. -/
theorem evaluate (a b n : Nat) :
    let m := output (source p q)
    let r := iterate p q b n 0 a
    let xs := [PureVal.nat a,.nat b,.nat n]
    CicSemantics (source p q) root ⟨[.core (.nat a),.core (.nat b),.core (.nat n)],.core (.nat r)⟩ ∧
      evalPureModule (6*n+7) m xs = some (.nat r) ∧
      ∃ v h, Owned (perceusCompileModule m) xs (.nat r) v h := by
  intro m r xs
  have run : evalPureModule (6*n+7) m xs = some (.nat r) := by
    unfold m
    rw [output_eq]
    exact pure p q a b n
  exact ⟨(event p q _).mpr (.numeric a b n),run,(stages p q).2.2.2 run⟩

end Fold
end Sinter.Assurance.Erasure
