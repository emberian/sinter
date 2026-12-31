/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendRecursor

/-! The source evaluates a casesOn minor to a closure, then passes the
selected field. Production jumps into an alternative with a fresh local.
Recover the exact substitution and simulate arithmetic in either arm. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 350000
namespace Sinter.Assurance.Erasure.Cases
open Frontend Perceus CicErasureSim Production

inductive Kind where
  | nat
  | option

private def splitTerm :=
  Term.split 2 0 0 (.var 1) (.split 2 1 1
    (.app false (.var 0) (.proj 0 (.var 2))) .stuck)

def minor (kind : Kind) (z s : Term) : Term :=
  let t := match kind with | .nat => Term.natCases | .option => splitTerm
  let f := Term.lam false (.lam false (.lam false t))
  let first := match kind with
    | .nat => Term.app true (.lam true f) .erased
    | .option => Term.app true (.app true (.lam true (.lam true f)) .erased) .erased
  .app false (.app false (.app false first (.var 0)) z) (.lam false s)

def code (kind : Kind) (z s : AnfExp) : AnfExp :=
  match kind with
  | .option => .cases 0 [.mk 0 true [] z,.mk 1 false [2] s] none
  | .nat => .letVal 2 (.runtimeCall (.numeric .lt) [.scalar 0,.var 0])
      (.ifScalar (.var 2) (.letVal 4 (.runtimeCall (.numeric .sub) [.var 0,.scalar 1]) s) z)

inductive Takes (z s : Term) (v : CicVal) : Kind → CicVal → Prop where
  | zero {k} : reduce k [.nat 0] z = some v → Takes z s v .nat (.nat 0)
  | succ {k n} : reduce k [.nat n,.nat (n+1)] s = some v → Takes z s v .nat (.nat (n+1))
  | none {k np} : reduce k [.indCtor 0 np []] z = some v → Takes z s v .option (.indCtor 0 np [])
  | someField {k np a} : reduce k [a,.indCtor 1 np [a]] s = some v →
      Takes z s v .option (.indCtor 1 np [a])

variable {k : Nat} {kind : Kind} {x v : CicVal} {z s : Term}

private theorem selected
    (ev : reduce (k+12) [x] (minor kind z s) = some v) : Takes z s v kind x := by
  unfold minor at ev
  obtain ⟨_,_,_,fn,f,tail⟩ := app_inv ev
  cases f
  obtain ⟨_,_,a,partialFn,base,head⟩ := app_inv fn
  change reduce (k+10) [x] z = some a at base
  cases kind with
  | nat =>
    cases partialFn
    cases head
    cases x with
    | nat n =>
      cases n with
      | zero =>
        change some a = some v at tail
        cases tail
        exact .zero base
      | succ n =>
        exact .succ (k := k+9) tail
    | _ => contradiction
  | option =>
    cases partialFn
    cases head
    obtain ⟨tag,np,fs,read,more⟩ := split_inv tail
    change some x = some (.indCtor tag np fs) at read
    cases read
    split at more
    next h =>
      simp at h
      obtain ⟨rfl,hlen⟩ := h
      obtain rfl := List.length_eq_zero_iff.mp hlen.symm
      change some a = some v at more
      cases more
      exact .none base
    next =>
      obtain ⟨t,n,ys,same,last⟩ := split_inv more
      change some (.indCtor tag np fs : CicVal) = some (.indCtor t n ys) at same
      cases same
      split at last
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨rfl,hlen⟩ := h
        obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hlen.symm
        exact .someField (k := k+8) last
      · contradiction

def Branch (env : KEnv) (Γ : Names) (c : List AnfAtom) (t : Term) (body : AnfExp) :=
  ∃ e f a Δ, Plan env Γ c e t f a Δ ∧ body = f (.ret a)

private theorem Branch.run {env Γ c t b} {σ : List CicVal} {p : AnfModule} {ρ : PureEnv}
    (branch : Branch env Γ c t b) (source : reduce k σ t = some v)
    (input : Reads p.funcs Γ ρ (c.zip (σ.map view))) :
    ∃ w, Related p.funcs v w ∧ ∃ n, evalPureExp (n+1) p.funcs ρ [] b = some w := by
  obtain ⟨e,f,a,Δ,plan,rfl⟩ := branch
  obtain ⟨τ,w,_,rep,read,cont⟩ := (plan.emits (m := p) (plan.math source)).simulate input
  have ret : Returns p τ (.ret a) w := by
    refine ⟨1,?_⟩
    intro n hn
    cases n with
    | zero => contradiction
    | succ => exact read
  obtain ⟨j,hj⟩ := cont _ _ ret
  cases view_iff.mp rep with
  | core r => exact ⟨w,r,j,hj (j+1) (Nat.le_succ _)⟩

def zeroScope : Kind → Names
  | .nat => [2,0]
  | .option => [0]

def fieldScope : Kind → Names
  | .nat => [4,2,0]
  | .option => [2,0]

def field : Kind → AnfAtom
  | .nat => .var 4
  | .option => .var 2

variable {env : KEnv} {p : AnfModule} {Z S : AnfExp}

private theorem Takes.run {w : PureVal}
    (arm : Takes z s v kind x)
    (zero : Branch env (zeroScope kind) [.var 0] z Z)
    (next : Branch env (fieldScope kind) [field kind,.var 0] s S)
    (input : Related p.funcs x w) :
    ∃ y, Related p.funcs v y ∧ ∃ fuel,
      evalPureExp fuel p.funcs [(0,w)] [] (code kind Z S) = some y := by
  cases arm with
  | zero src =>
    cases input
    obtain ⟨y,r,j,run⟩ := zero.run (p := p) (ρ := [(2,.scalar 0),(0,.nat 0)]) src (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨rfl,_,view_iff.mpr (.core (.nat 0)),rfl⟩)
    exact ⟨y,r,j+3,run⟩
  | @succ _ n src =>
    cases input
    let ρ : PureEnv := [(4,.nat n),(2,.scalar 1),(0,.nat (n+1))]
    obtain ⟨y,r,j,run⟩ := next.run (p := p) (ρ := ρ) src (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨rfl,_,view_iff.mpr (.core (.nat n)),rfl⟩
      · obtain rfl := List.mem_singleton.mp ha
        exact ⟨rfl,_,view_iff.mpr (.core (.nat (n+1))),rfl⟩)
    refine ⟨y,r,j+4,?_⟩
    have lt : evalPureRhs (j+3) p.funcs [(0,.nat (n+1))]
        (.runtimeCall (.numeric .lt) [.scalar 0,.var 0]) = some (.scalar 1) :=
      (RuntimeOp.numeric_lt 0 (n+1)).trans (by rw [ite_eq_left (Nat.zero_lt_succ _)])
    let σ : PureEnv := [(2,.scalar 1),(0,.nat (n+1))]
    have sub : evalPureRhs (j+1) p.funcs σ (.runtimeCall (.numeric .sub) [.var 0,.scalar 1]) =
        some (.nat n) := RuntimeOp.numeric_arithmetic .sub (n+1) 1
    rw [code,evalPureExp,lt]
    change evalPureExp (j+2) p.funcs σ [] (.letVal 4 (.runtimeCall (.numeric .sub)
      [.var 0,.scalar 1]) S) = some y
    rw [evalPureExp,sub]
    exact run
  | @none _ np src =>
    cases input
    obtain ⟨y,r,j,run⟩ := zero.run (p := p) (ρ := [(0,.scalar 0)]) src (by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨rfl,_,view_iff.mpr (.core (.enum 0 np)),rfl⟩)
    exact ⟨y,r,j+2,run⟩
  | @someField _ np a src =>
    cases input with
    | box fields =>
      cases fields with
      | @cons _ b _ _ rel tail =>
        cases tail
        let ρ : PureEnv := [(2,b),(0,.ctor 1 [b])]
        obtain ⟨y,r,j,run⟩ := next.run (p := p) (ρ := ρ) src (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · exact ⟨rfl,_,view_iff.mpr (.core rel),rfl⟩
          · obtain rfl := List.mem_singleton.mp hu
            exact ⟨rfl,_,view_iff.mpr (.core (.box (.cons rel .nil))),rfl⟩)
        exact ⟨y,r,j+2,run⟩

def header (kind : Kind) (z s : Term) : CicErasureSim.Source :=
  ⟨.delta (.lam false (minor kind z s)),[false]⟩

/-- A fully applied elimination has at least three arguments and thus
cannot be an arithmetic or beta rule of the mathematical evaluator. -/
structure Program (env : KEnv) (entry : KName) (p : AnfModule) (kind : Kind) : Prop where
  shape : ∃ ps ty name dom f a b c, env.findDecl? entry =
    some (.defn entry ps ty (.lam name dom (.app (.app (.app f a) b) c)) none)
  branches : ∃ z s Z S d,
    (∀ us fn, CicErasureSim.decode env (.const entry us) = .ok fn → fn = header kind z s) ∧
    Branch env (zeroScope kind) [.var 0] z Z ∧
    Branch env (fieldScope kind) [field kind,.var 0] s S ∧
    p.funcs[p.entryFunc]? = some d ∧ d.params.map Prod.fst = [0] ∧ d.body = code kind Z S ∧
    ∀ w ∈ p.funcs, w = d

theorem Branch.scope (p : AnfModule) {Γ c} (b : Branch env Γ c z Z) :
    Syntax.body p Γ [] Z = true := by
  obtain ⟨_,_,_,_,plan,rfl⟩ := b
  exact (plan.scope p).2.2 _ (by rw [Syntax.body]; exact (plan.scope p).2.1)

theorem Program.realized {entry : KName} {rc : AnfModule}
    (prog : Program env entry p kind)
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) :
    Realized env entry p rc := by
  obtain ⟨z,s,Z,S,d,head,zero,next,atEntry,params,body,only⟩ := prog.branches
  have scope : PureScope p := by
    refine ⟨(List.getElem?_eq_some_iff.mp atEntry).choose,fun w hw =>
      ⟨hygienic compiled w hw,?_⟩⟩
    rw [only w hw,params,body]
    have hz := zero.scope p
    have hs := next.scope p
    cases kind <;> simp [code,Syntax.body,Syntax.rhs,Syntax.arms,Syntax.atom,
      zeroScope,fieldScope] at hz hs ⊢ <;> first | exact ⟨hs,hz⟩ | exact ⟨hz,hs⟩
  refine ⟨scope,(parameters compiled).1,?_⟩
  intro e vs ev args
  cases ev with
  | @kernel fuel xs v us fn dec len app =>
    obtain rfl := head _ _ dec
    change 1 = xs.length at len
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len.symm
    have h := evalCicApp_more app (Nat.le_add_right fuel 12)
    unfold evalCicApp evalCic at h
    rw [dec] at h
    obtain ⟨g,hg,tail⟩ := Option.bind_eq_some_iff.mp h
    cases hg
    rw [applyArgs] at tail
    obtain ⟨_,r,t⟩ := Option.bind_eq_some_iff.mp tail
    cases t
    change Arguments p.funcs [.core x] vs at args
    cases args with
    | cons val last =>
      cases last
      cases val with
      | core rel =>
        obtain ⟨y,r,j,run⟩ := (selected (kind := kind) (z := z) (s := s)
          (x := x) (k := fuel) r).run (p := p) zero next rel
        have size : d.params.length = 1 := by simpa using congrArg List.length params
        refine ⟨y,.core r,j,?_⟩
        rw [evalPureModule,atEntry]
        simp only [size,List.length_cons,List.length_nil,beq_self_eq_true,↓reduceIte,params,body]
        exact run
  | @math ps ty b xs v decl call =>
    obtain ⟨_,_,_,_,_,_,_,_,d⟩ := prog.shape
    rw [d] at decl
    cases decl
    obtain ⟨_,eq,ev⟩ := invoke_body call
    rw [← call.mask_length []] at eq
    cases eq
    cases ev

private def main (E : KEnv) :=
  ((output E).funcs[(output E).entryFunc]?).getD default

private theorem lookupOne {E : KEnv} (one : (output E).funcs = [main E]) :
    ∀ d ∈ (output E).funcs, d = main E := by
  intro d hd
  rw [one] at hd
  exact List.mem_singleton.mp hd

open CicErasureSim.Examples

theorem predecessor : Program predEnv root (output predEnv) .nat := by
  refine ⟨⟨_,_,_,_,_,_,_,_,rfl⟩,⟨.nat 3,.var 0,.ret (.scalar 3),.ret (.var 4),main predEnv,
    ?_,⟨_,_,_,_,.immediate 3 (by decide),rfl⟩,⟨_,_,_,_,.var (i := 0) (a := .var 4) rfl rfl,rfl⟩,
    by witness_refl,by witness_refl,by witness_refl,lookupOne (by witness_refl)⟩⟩
  intro us fn h
  cases us with
  | nil =>
    have dec : CicErasureSim.decode predEnv (.const root []) = .ok (header .nat (.nat 3) (.var 0)) := rfl
    rw [dec] at h
    exact (Except.ok.inj h).symm
  | cons => contradiction

theorem unpack : Program optEnv root (output optEnv) .option := by
  refine ⟨⟨_,_,_,_,_,_,_,_,rfl⟩,⟨.nat 5,.var 0,.ret (.scalar 5),.ret (.var 2),main optEnv,
    ?_,⟨_,_,_,_,.immediate 5 (by decide),rfl⟩,⟨_,_,_,_,.var (i := 0) (a := .var 2) rfl rfl,rfl⟩,
    by witness_refl,by witness_refl,by witness_refl,lookupOne (by witness_refl)⟩⟩
  intro us fn h
  cases us with
  | nil =>
    have dec : CicErasureSim.decode optEnv (.const root []) =
        .ok (header .option (.nat 5) (.var 0)) := rfl
    rw [dec] at h
    exact (Except.ok.inj h).symm
  | cons => contradiction

def Stages (E : KEnv) :=
  let m := output E
  let rc := perceusCompileModule m
  ConePure E root ∧ Accepted E ∧ Realized E root m rc ∧
    ∀ {xs v k}, evalPureModule k m xs = some v → ∃ r h, Owned rc xs v r h

private theorem proof {E : KEnv} (cone : ConePure E root) (ok : Accepted E)
    (prog : Program E root (output E) kind) (ck : RcSound.accepted (output E) = true) :
    Stages E :=
  ⟨cone,ok,prog.realized ok.2,fun run => owned_of_checked ck run⟩

theorem pred_stages : Stages predEnv := by
  refine proof ⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩
    programs.2.2.2.2.2.2 predecessor (by witness_refl)
  intro d hd
  simp only [predEnv,unary,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> trivial

theorem opt_stages : Stages optEnv := by
  refine proof ⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩
    programs.1 unpack (by witness_refl)
  intro d hd
  simp only [optEnv,unary,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> trivial

private theorem Branch.flow {Γ c} (b : Branch env Γ c z Z) :
    Perceus.Production.Flow Z := by
  obtain ⟨_,_,_,_,plan,rfl⟩ := b
  exact plan.flow _ (.ret _)

theorem Program.natOwnership {entry : KName} {rc : AnfModule}
    (prog : Program env entry p .nat)
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) {xs v fuel}
    (run : evalPureModule fuel p xs = some v) :
    ∃ r h, Owned rc xs v r h := by
  have er := prog.realized compiled
  rw [er.2.1]
  refine insert_owned er.1 ?_ run
  obtain ⟨_,_,_,_,_,_,zero,next,_,_,body,only⟩ := prog.branches
  intro w hw
  right
  rw [only w hw,body,code]
  exact .bind (.numeric _ _) (.branch (.bind (.numeric _ _) next.flow) zero.flow)

/-- Mutation restoring the old comparison path through the scalar-only
interpreter. It rejected even a zero test on the first boxed value. -/
private def scalarLt (a b : NatPayload) : Option NatPayload := do
  let ws ← [a,b].mapM fun | .small w => some w | _ => none
  return .small (← NumOp.lt.evalSmall ws)

theorem boxed_predecessor (n : Nat) (big : 2^62 ≤ n) :
    let m := output predEnv
    let r := n-1
    scalarLt (.small 0) (.encode n) = none ∧
    (RuntimeOp.numeric .lt).evalPure (some [.scalar 0,.nat n]) = some (.scalar 1) ∧
    CicSemantics predEnv root ⟨[.core (.nat n)],.core (.nat r)⟩ ∧
    evalPureModule 4 m [.nat n] = some (.nat r) ∧
    ∃ v h, Owned (perceusCompileModule m) [.nat n] (.nat r) v h := by
  intro m r
  have test := RuntimeOp.numeric_lt 0 n
  rw [ite_eq_left (show 0 < n by omega)] at test
  have ev := nat_cases n
  dsimp only at ev
  rw [ite_eq_right (show n ≠ 0 by omega)] at ev
  refine ⟨?_,test,ev.1,ev.2.2.2,predecessor.natOwnership pred_stages.2.1.2 ev.2.2.2⟩
  rw [NatPayload.encode,ite_eq_right (Nat.not_lt.mpr big)]
  rfl

/-- The payload is used twice on the live arm. The field can already
be a boxed natural on entry. -/
def squareEnv : KEnv :=
  unary (opt one nat) (call (.mkStr2 "Option" "casesOn") [one,one]
    [nat,lam (opt one nat) nat,.bvar 0,num 5,lam nat (op2 "Nat" "mul" (.bvar 0) (.bvar 0))])

private def squareTerm : Term :=
  .app false (.app false (.lam false (.lam false (.natPrim .mul))) (.var 0)) (.var 0)

private def squareBody : AnfExp :=
  .letVal 4 (.runtimeCall (.numeric .mul) [.var 2,.var 2]) (.ret (.var 4))

theorem square : Program squareEnv root (output squareEnv) .option := by
  refine ⟨⟨_,_,_,_,_,_,_,_,rfl⟩,⟨.nat 5,squareTerm,.ret (.scalar 5),squareBody,main squareEnv,
    ?_,⟨_,_,_,_,.immediate 5 (by decide),rfl⟩,?_,
    by witness_refl,by witness_refl,by witness_refl,lookupOne (by witness_refl)⟩⟩
  · intro us fn h
    cases us with
    | nil =>
      have dec : CicErasureSim.decode squareEnv (.const root []) =
          .ok (header .option (.nat 5) squareTerm) := by witness_refl
      rw [dec] at h
      exact (Except.ok.inj h).symm
    | cons => contradiction
  · exact ⟨_,_,_,_,.binary (d := 4)
      (.var (i := 0) (a := .var 2) rfl rfl) (.var (i := 0) (a := .var 2) rfl rfl)
      .mul (by decide),rfl⟩

theorem square_stages : Stages squareEnv := by
  refine proof ⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩
    (accept (by decide +kernel)) square (by witness_refl)
  intro d hd
  simp only [squareEnv,unary,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> trivial

private theorem some_event {e : Event} (ev : CicSemantics someEnv root e) :
    ∃ x, e = ⟨[.core x],.core (.indCtor 1 1 [x])⟩ := by
  cases ev with
  | @kernel fuel xs v us fn dec len app =>
    cases us with
    | cons => contradiction
    | nil =>
      let found := ((CicErasureSim.decode someEnv (.const root [])).toOption.getD ⟨.erased,[]⟩)
      have key : CicErasureSim.decode someEnv (.const root []) = .ok found := by witness_refl
      rw [key] at dec
      have resolved := (Except.ok.inj dec).symm
      subst fn
      change 1 = xs.length at len
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len.symm
      have more := evalCicApp_more app (Nat.le_add_right fuel 12)
      have run : evalCicApp (fuel+12) someEnv root [x] = some (.indCtor 1 1 [x]) := by witness_refl
      rw [run] at more
      cases more
      exact ⟨x,rfl⟩
  | @math ps ty b xs v decl callSrc =>
    have h : someEnv.findDecl? root = some (.defn root [] (piE nat (opt one nat))
        (lam nat (call someName [one] [nat,.bvar 0])) none) := rfl
    rw [h] at decl
    cases decl
    obtain ⟨_,eq,ev⟩ := invoke_body callSrc
    rw [← callSrc.mask_length []] at eq
    cases eq
    change MathEval _ _ (.app (.app (.const someName [one]) nat) (.bvar 0)) _ at ev
    generalize nameEq : someName = n at ev
    cases ev

theorem pack_stages : Stages someEnv := by
  have ok := programs.2.1
  have ck : RcSound.accepted (output someEnv) = true := by witness_refl
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,ok,
    ⟨ok.1.1,rfl,?_⟩,fun run => owned_of_checked ck run⟩
  · intro d hd
    simp only [someEnv,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl <;> trivial
  intro e vs ev args
  obtain ⟨_,rfl⟩ := some_event ev
  cases args with
  | cons first tail =>
    cases tail
    cases first with
    | core rel =>
      obtain ⟨_,_,rep,run⟩ := pack_some rel
      exact ⟨_,rep,12,run⟩

/-- The result of the first production program is a valid argument
for the second, even when the repeated field is a multi-limb number.
The RC runs have separate heaps at this pure-value boundary. -/
theorem pack_square (n : Nat) :
    let m := output someEnv
    let p := output squareEnv
    let box := PureVal.ctor 1 [.nat n]
    let arg := BoundaryValue.core (.indCtor 1 1 [.nat n])
    CicSemantics someEnv root ⟨[.core (.nat n)],arg⟩ ∧
    evalPureModule 12 m [.nat n] = some box ∧
    (∃ r h, Owned (perceusCompileModule m) [.nat n] box r h) ∧
    CicSemantics squareEnv root ⟨[arg],.core (.nat (n*n))⟩ ∧
    (∃ k, evalPureModule k p [box] = some (.nat (n*n))) ∧
    ∃ r h, Owned (perceusCompileModule p) [box] (.nat (n*n)) r h := by
  intro m p box arg
  obtain ⟨src,_,_,run⟩ := pack_some (.nat n)
  have ev : CicSemantics squareEnv root ⟨[arg],.core (.nat (n*n))⟩ := by
    refine .kernel (fn := header .option (.nat 5) squareTerm) (us := [])
      (xs := [.indCtor 1 1 [.nat n]]) (fuel := 18) (by witness_refl) rfl ?_
    witness_refl
  obtain ⟨w,rep,k,sq⟩ := square_stages.2.2.1.2.2 _ [box] ev
    (.cons (.core (.box (.cons (.nat n) .nil))) .nil)
  cases rep with
  | core rel =>
    cases rel
    exact ⟨src,run,pack_stages.2.2.2 run,ev,⟨k,sq⟩,square_stages.2.2.2 sq⟩

theorem square_none :
    CicSemantics squareEnv root ⟨[.core (.indCtor 0 1 [])],.core (.nat 5)⟩ ∧
    evalPureModule 2 (output squareEnv) [.scalar 0] = some (.nat 5) := by
  refine ⟨.kernel (fn := header .option (.nat 5) squareTerm) (us := [])
    (xs := [.indCtor 0 1 []]) (fuel := 18) (by witness_refl) rfl ?_,?_⟩ <;> witness_refl

end Sinter.Assurance.Erasure.Cases
