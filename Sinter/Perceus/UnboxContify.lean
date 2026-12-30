-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Optimize

set_option autoImplicit false
namespace Sinter.Perceus.UnboxContify

/-!
A forward pass over pre-RC ANF. The environment maps a source variable to
either a target operand or a virtual constructor with target operands as
fields. A virtual constructor has no address and cannot be used as an atom.
The backward pass checks uses even in branches that will later disappear.
-/

mutual
def checkNonEscaping : AnfExp → AnfVar → Bool
  | .ret a, x => !atomTouchesVar x a
  | .jmp _ args, x | .tailCall _ args, x => !args.any (atomTouchesVar x)
  | .letVal y r e, x =>
    (match r with | .projField .. => true | _ => !rhsTouchesVar x r) &&
    (x == y || checkNonEscaping e x)
  | .dup y e, x | .drop y e, x | .dropReuse y e, x => x != y && checkNonEscaping e x
  | .reset r y _ ys e, x => x != y && x != r && (ys.contains x || checkNonEscaping e x)
  | .cases _ alts d, x => armsSafe alts x &&
    match d with | none => true | some e => checkNonEscaping e x
  | .ifScalar a t f, x => !atomTouchesVar x a && checkNonEscaping t x && checkNonEscaping f x
  | .jp _ ps loop e, x => (ps.contains x || checkNonEscaping loop x) && checkNonEscaping e x

def armsSafe : List AnfAlt → AnfVar → Bool
  | [], _ => true
  | .mk _ _ ps e :: rest, x => (ps.contains x || checkNonEscaping e x) && armsSafe rest x
end

def statePairLoopBench : AnfModule :=
  let step := AnfExp.letVal 2 (.prim .add (.var 1) (.scalar 10)) (
    .letVal 3 (.prim .sub (.var 0) (.scalar 1)) (
    .letVal 4 (.ctorBox 0 [.var 3, .var 2]) (
    .letVal 5 (.projField 4 0) (
    .cases 4 [.mk 0 false [6,7] (.tailCall 1 [.var 5, .var 7])] none))))
  ⟨[{ name := "runState", params := [(0,.owned)], body := .tailCall 1 [.scalar 4, .var 0] },
    { name := "step", params := [(0,.owned), (1,.owned)]
      body := .ifScalar (.var 0) step (.ret (.var 1)) }], 0⟩

def nestedMatch : AnfExp :=
  .cases 0 [.mk 2 false [1,2] (
    .letVal 3 (.projField 0 0) (
    .cases 0 [.mk 1 false [4] (.ret (.scalar 0)),
              .mk 2 false [5,6] (.letVal 7 (.prim .add (.var 3) (.var 6)) (.ret (.var 7)))]
      (some (.ret (.scalar 1)))))] none

example : checkNonEscaping nestedMatch 0 = true := rfl
example : evalPureModule 64 statePairLoopBench [.scalar 2] = some (.scalar 42) := rfl

/-- #tooth. Escape through a return, a closure environment and a jump. -/
theorem tooth_escape :
    checkNonEscaping (.ret (.var 1)) 1 = false ∧
    checkNonEscaping (.letVal 2 (.mkPap 0 2 [.var 1]) (.ret (.var 2))) 1 = false ∧
    checkNonEscaping (.ifScalar (.scalar 1) (.ret (.scalar 0)) (.jmp 3 [.var 1])) 1 = false :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_escape

inductive Rep where
  | atom (a : AnfAtom)
  | box (tag : UInt16) (fields : List AnfAtom)

abbrev Scope := List (AnfVar × Rep)

def Rep.read (ρ : PureEnv) : Rep → Option PureVal
  | .atom a => evalPureAtom ρ a
  | .box t fs => (evalPureAtoms ρ fs).map (.ctor t)

def get (s : Scope) (x : Nat) : Option Rep :=
  (s.find? (fun p => p.1 == x)).map Prod.snd

def arg (s : Scope) : AnfAtom → Option AnfAtom
  | .scalar n => some (.scalar n)
  | .var x => match get s x with | some (.atom a) => some a | _ => none

def args (s : Scope) : List AnfAtom → Option (List AnfAtom)
  | [] => some []
  | x::xs => do return (← arg s x) :: (← args s xs)

def fresh (s : Scope) (x : Nat) : Bool :=
  s.all fun p => match p.2 with
    | .atom a => !atomTouchesVar x a
    | .box _ fs => !fs.any (atomTouchesVar x)

def extend : Scope → List Nat → Option Scope
  | s, [] => some s
  | s, x::xs => if fresh s x then extend ((x,.atom (.var x))::s) xs else none

def alias : Scope → List Nat → List AnfAtom → Scope
  | s, x::xs, a::as => alias ((x,.atom a)::s) xs as
  | s, _, _ => s

def Valid (s : Scope) (ρ σ : PureEnv) :=
  ∀ x r, get s x = some r → ∃ v, ρ.lookup? x = some v ∧ r.read σ = some v

theorem valid_nil (ρ σ : PureEnv) : Valid [] ρ σ := by
  intro x r h
  cases h

theorem arg_ok {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {a b : AnfAtom} (h : arg s a = some b) :
    ∃ v, evalPureAtom ρ a = some v ∧ evalPureAtom σ b = some v := by
  cases a with
  | scalar n => cases h; exact ⟨_,rfl,rfl⟩
  | var x =>
    rw [arg] at h
    split at h <;> try contradiction
    next he => cases h; exact hs _ _ he

theorem args_ok {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {as bs : List AnfAtom} (h : args s as = some bs) :
    ∃ vs, evalPureAtoms ρ as = some vs ∧ evalPureAtoms σ bs = some vs := by
  induction as generalizing bs with
  | nil => cases h; exact ⟨_,rfl,rfl⟩
  | cons a as ih =>
    simp only [args, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b,hb,cs,hc,rfl⟩ := h
    obtain ⟨v,h₁,h₂⟩ := arg_ok hs hb
    obtain ⟨vs,h₃,h₄⟩ := ih hc
    exact ⟨v::vs, by rw [evalPureAtoms,h₁,h₃], by rw [evalPureAtoms,h₂,h₄]⟩

theorem atom_bind (σ : PureEnv) (x : Nat) (v : PureVal) (a : AnfAtom)
    (h : atomTouchesVar x a = false) : evalPureAtom (σ.bind x v) a = evalPureAtom σ a := by
  cases a with
  | scalar => rfl
  | var y => simp [evalPureAtom,PureEnv.bind,PureEnv.lookup?,List.find?,show (x == y) = false from h]

theorem atoms_bind (σ : PureEnv) (x : Nat) (v : PureVal) (as : List AnfAtom)
    (h : as.any (atomTouchesVar x) = false) :
    evalPureAtoms (σ.bind x v) as = evalPureAtoms σ as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at h
    rw [evalPureAtoms,atom_bind _ _ _ _ h.1,ih h.2,evalPureAtoms]

theorem same_bind {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {x : Nat} (hx : fresh s x = true) (v : PureVal) :
    Valid ((x,.atom (.var x))::s) (ρ.bind x v) (σ.bind x v) := by
  intro y r hr
  by_cases eq : x = y
  · subst y
    simp [get,List.find?] at hr
    subst r
    exact ⟨v,by simp [PureEnv.bind,PureEnv.lookup?,List.find?],
      by simp [Rep.read,evalPureAtom,PureEnv.bind,PureEnv.lookup?,List.find?]⟩
  · simp only [get,List.find?,beq_eq_false_iff_ne.mpr eq] at hr
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hr
    have h := List.all_eq_true.mp hx p (List.mem_of_find?_eq_some hp)
    obtain ⟨w,hw,hw'⟩ := hs y p.2 (by simp [get,hp])
    refine ⟨w,by simpa [PureEnv.bind,PureEnv.lookup?,List.find?,eq] using hw,?_⟩
    cases e : p.2 <;> rw [e] at hw' h <;> simp only [Bool.not_eq_true'] at h
    · rw [Rep.read,atom_bind _ _ _ _ h]; exact hw'
    · rw [Rep.read,atoms_bind _ _ _ _ h]; exact hw'

theorem shadow {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {x : Nat} {v : PureVal} {r : Rep} (hr : r.read σ = some v) :
    Valid ((x,r)::s) (ρ.bind x v) σ := by
  intro y q h
  by_cases eq : x = y
  · subst y
    simp [get,List.find?] at h
    subst q
    exact ⟨v,by simp [PureEnv.bind,PureEnv.lookup?,List.find?],hr⟩
  · have h' : get s y = some q := by simpa only [get,List.find?,beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true, ↓reduceIte] using h
    obtain ⟨w,hw,hw'⟩ := hs _ _ h'
    exact ⟨w,by simpa [PureEnv.bind,PureEnv.lookup?,List.find?,eq] using hw,hw'⟩

theorem extend_ok {s s' : Scope} {ρ σ : PureEnv} {xs : List Nat} {vs : List PureVal}
    (hs : Valid s ρ σ) (he : extend s xs = some s') (hl : xs.length = vs.length) :
    Valid s' (ρ.bindMany xs vs) (σ.bindMany xs vs) := by
  induction xs generalizing s ρ σ vs with
  | nil => cases he; exact hs
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [extend] at he
      split at he <;> try contradiction
      next hx => exact ih (same_bind hs hx v) he (Nat.succ.inj hl)

theorem vals_len {σ : PureEnv} {fs : List AnfAtom} {vs : List PureVal}
    (h : evalPureAtoms σ fs = some vs) : fs.length = vs.length := by
  induction fs generalizing vs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [evalPureAtoms] at h
    split at h <;> try contradiction
    next he => cases h; exact congrArg Nat.succ (ih he)

theorem alias_ok {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    (xs : List Nat) {fs : List AnfAtom} {vs : List PureVal} (h : evalPureAtoms σ fs = some vs) :
    Valid (alias s xs fs) (ρ.bindMany xs vs) σ := by
  induction xs generalizing ρ s fs vs with
  | nil => exact hs
  | cons x xs ih =>
    cases fs with
    | nil => cases h; exact hs
    | cons a as =>
      rw [evalPureAtoms] at h
      split at h <;> try contradiction
      next ha ht => cases h; exact ih (shadow hs (r := .atom a) ha) ht

theorem projection {σ : PureEnv} {fs : List AnfAtom} {vs : List PureVal}
    (h : evalPureAtoms σ fs = some vs) {i : Nat} {a : AnfAtom} (ha : fs[i]? = some a) :
    vs[i]? = evalPureAtom σ a := by
  induction fs generalizing i vs with
  | nil => cases i <;> cases ha
  | cons b bs ih =>
    rw [evalPureAtoms] at h
    split at h <;> try contradiction
    next hb ht =>
      cases h
      cases i with
      | zero => cases ha; exact hb.symm
      | succ i => exact ih ht ha


private theorem outside (ys : List Nat) (ws : List PureVal) (τ : PureEnv) (x : Nat) (h : x ∉ ys) :
    (τ.bindMany ys ws).lookup? x = τ.lookup? x := by
  induction ys generalizing τ ws with
  | nil => rfl
  | cons y ys ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [List.mem_cons,not_or] at h
      exact (ih ws (τ.bind y w) h.2).trans (by
        simp [PureEnv.bind,PureEnv.lookup?,List.find?,Ne.symm h.1])

theorem fields_read (σ : PureEnv) (xs : List Nat) (vs : List PureVal)
    (hn : xs.Nodup) (hl : xs.length = vs.length) :
    evalPureAtoms (σ.bindMany xs vs) (xs.map AnfAtom.var) = some vs := by
  induction xs generalizing vs σ with
  | nil => cases vs <;> first | rfl | contradiction
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
      change evalPureAtoms ((σ.bind x v).bindMany xs vs) (.var x :: _) = _
      rw [evalPureAtoms,evalPureAtom,outside _ _ _ _ hx,ih _ _ hn (Nat.succ.inj hl)]
      simp [PureEnv.bind,PureEnv.lookup?,List.find?]

/-- A successful match gives the branch the same facts as a virtual box.
    Do not overwrite a shadowing pattern variable. -/
def learn (s : Scope) (x : Nat) (t : UInt16) (sc : Bool) (ps : List Nat) (e : AnfExp) : Scope :=
  if !sc && !ps.contains x && decide ps.Nodup && checkNonEscaping e x then
    (x,.box t (ps.map .var))::s
  else s

private theorem learn_ok {s : Scope} {ρ σ : PureEnv} {x : Nat} {t : UInt16}
    {ps : List Nat} {vs : List PureVal} (e : AnfExp)
    (hs : Valid s (ρ.bindMany ps vs) (σ.bindMany ps vs))
    (hx : ρ.lookup? x = some (.ctor t vs)) (hl : ps.length = vs.length) :
    Valid (learn s x t false ps e) (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  unfold learn
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,
      decide_eq_false_iff_not,decide_eq_true_eq] at h
    have ho := (outside ps vs ρ x h.1.1.2).trans hx
    intro y r hr
    by_cases eq : x = y
    · subst y
      simp [get,List.find?] at hr
      subst r
      exact ⟨_,ho,by rw [Rep.read,fields_read _ _ _ h.1.2 hl]; rfl⟩
    · exact hs y r (by simpa only [get,List.find?,beq_eq_false_iff_ne.mpr eq] using hr)
  next => exact hs

def selectArm (t : UInt16) (n : Nat) : List AnfAlt → Option (List Nat × AnfExp)
  | [] => none
  | .mk tag sc ps e :: rest =>
    if !sc && t == tag && ps.length == n then some (ps,e) else selectArm t n rest

theorem select_ok (t : UInt16) (vs : List PureVal) (as : List AnfAlt) :
    findMatchingPureAlt (.ctor t vs) as =
      (selectArm t vs.length as).map fun (ps,e) => (ps,vs,e) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk tag sc ps e =>
      cases sc <;> simp [findMatchingPureAlt,selectArm,ih] <;> split <;> rfl

#trjitt_verify_axioms valid_nil
#trjitt_verify_axioms arg_ok
#trjitt_verify_axioms args_ok
#trjitt_verify_axioms atom_bind
#trjitt_verify_axioms atoms_bind
#trjitt_verify_axioms same_bind
#trjitt_verify_axioms shadow
#trjitt_verify_axioms extend_ok
#trjitt_verify_axioms vals_len
#trjitt_verify_axioms alias_ok
#trjitt_verify_axioms projection
#trjitt_verify_axioms fields_read
#trjitt_verify_axioms select_ok

inductive Action where
  | emit (r : AnfRhs)
  | forward (r : Rep)

/-- Specialize the return convention at a single direct call. A constructor
wrapper stays callable at its original slot, including through PAPs. Its
worker is just the field vector substituted at this call. Reject wide
arguments and results until their separate ABI can be reproduced here. -/
def tupleWorker (ds : List AnfFunDecl) (f : Nat) (bs : List AnfAtom) : Option Rep := do
  let d ← ds[f]?
  if d.params.length = bs.length ∧ d.layout.wide = [] ∧ d.layout.wideResult = false then
    match d.body with
    | .letVal x (.ctorBox t fs) (.ret (.var y)) =>
      if x = y then
        return .box t (← args (alias [] (d.params.map Prod.fst) bs) fs)
      else none
    | _ => none
  else none

def plan (ds : List AnfFunDecl) (s : Scope) (elim : Bool) : AnfRhs → Option Action
  | .ctorBox t fs => do
    let bs ← args s fs
    if elim then return .forward (.box t bs) else return .emit (.ctorBox t bs)
  | .projField x i => do
    match ← get s x with
    | .box _ fs => return .forward (.atom (← fs[i]?))
    | .atom (.var y) => return .emit (.projField y i)
    | _ => none
  | .atom a => do return .emit (.atom (← arg s a))
  | .prim op a b => do return .emit (.prim op (← arg s a) (← arg s b))
  | .directCall f as => do
    let bs ← args s as
    match if elim then tupleWorker ds f bs else none with
    | some p => return .forward p
    | none => return .emit (.directCall f bs)
  | .mkPap f n as => do return .emit (.mkPap f n (← args s as))
  | .runtimeCall op as => do return .emit (.runtimeCall op (← args s as))
  | .mkArray as => do return .emit (.mkArray (← args s as))
  | _ => none

def exitTo (loop : Option Nat) (f : Nat) (as : List AnfAtom) : AnfExp :=
  if loop == some f then .jmp 0 as else .tailCall f as

def lowerArm (visit : Scope → AnfExp → Option AnfExp) (s : Scope) (x : Nat) :
    AnfAlt → Option AnfAlt
  | .mk tag sc ps e => do
    let s' ← extend s ps
    return .mk tag sc ps (← visit (learn s' x tag sc ps e) e)

def lowerDefault (visit : Scope → AnfExp → Option AnfExp) (s : Scope) :
    Option AnfExp → Option (Option AnfExp)
  | none => some none
  | some d => (visit s d).map some

/-- A failed scope check, unsupported operation or exhausted depth budget
    leaves the enclosing declaration unchanged. -/
def rewriteExp (ds : List AnfFunDecl) (loop : Option Nat) : Nat → Scope → AnfExp → Option AnfExp
  | 0, _, _ => none
  | b+1, s, e =>
    let visit := rewriteExp ds loop b
    match e with
    | .ret a => do return .ret (← arg s a)
    | .tailCall f as => do return exitTo loop f (← args s as)
    | .ifScalar c l r => do return .ifScalar (← arg s c) (← visit s l) (← visit s r)
    | .letVal x r body => do
      match ← plan ds s (checkNonEscaping body x) r with
      | .forward rep => visit ((x,rep)::s) body
      | .emit rhs =>
        if fresh s x then
          return .letVal x rhs (← visit ((x,.atom (.var x))::s) body)
        else none
    | .cases x as d => do
      match ← get s x with
      | .box t fs =>
        match selectArm t fs.length as with
        | some (ps,body) => visit (alias s ps fs) body
        | none => d.bind (visit s)
      | .atom (.var y) =>
        return .cases y (← as.mapM (lowerArm visit s x)) (← lowerDefault visit s d)
      | _ => none
    | _ => none


/-! Each successful rewrite simulates a block in both directions. The caller
    supplies smaller calls as hypotheses, including any tail edge redirected
    to a lexical join. Bounds count evaluator steps, not machine instructions. -/

private def Dir (fw : Bool) (l r : Option PureVal) : Prop :=
  ∀ v, if fw then l = some v → r = some v else r = some v → l = some v

private theorem reflDir (fw : Bool) (v : Option PureVal) : Dir fw v v := by
  cases fw <;> simp [Dir]

private theorem bindDir {fw : Bool} {l r : Option PureVal} (h : Dir fw l r)
    (p q : PureVal → Option PureVal) (hb : ∀ v, Dir fw (p v) (q v)) :
    Dir fw (l.bind p) (r.bind q) := by
  cases fw
  · cases r with
    | none => simp [Dir]
    | some v => rw [show l = some v from h v rfl]; exact hb v
  · cases l with
    | none => simp [Dir]
    | some v => rw [show r = some v from h v rfl]; exact hb v

private def invoke (ds : List AnfFunDecl) (f i : Nat) (vs : List PureVal) :=
  evalPureModule i ⟨ds,f⟩ vs

private def jump (os : List AnfFunDecl) (js : List PureJp) (i : Nat) (vs : List PureVal) :=
  match js.find? (fun j => j.jpId == 0) with
  | some j =>
    if j.params.length == vs.length then
      evalPureExp i os (j.declEnv.bindMany j.params vs) js j.jpBody
    else none
  | none => none

private structure Frame where
  ds : List AnfFunDecl
  os : List AnfFunDecl
  loop : Option Nat
  js : List PureJp
  fw : Bool
  top : Nat
  base : Nat

private def Enough (c : Frame) (b i j : Nat) : Prop :=
  if c.fw then i ≤ c.top ∧ c.base + b ≤ j else j ≤ c.top ∧ c.base + b + 2 ≤ i

private def Calls (c : Frame) :=
  ∀ i j f vs, Enough c 1 (i+1) (j+1) →
    Dir c.fw (invoke c.ds f i vs) (invoke c.os f j vs) ∧
    (c.loop = some f → Dir c.fw (invoke c.ds f i vs) (jump c.os c.js j vs))

private theorem enough_pred {c : Frame} {b i j : Nat} (h : Enough c (b+1) (i+1) (j+1)) :
    Enough c b i j := by
  cases hfw : c.fw <;> simp [Enough,hfw] at h ⊢ <;> omega

private theorem enough_call {c : Frame} {b i j : Nat} (h : Enough c (b+1) i j) :
    Enough c 1 i j := by
  cases hfw : c.fw <;> simp [Enough,hfw] at h ⊢ <;> omega

private def Step (c : Frame) (ρ σ : PureEnv) (i j : Nat) (r : AnfRhs) : Action → Prop
  | .emit q => Dir c.fw (evalPureRhs (i+1) c.ds ρ r) (evalPureRhs (j+1) c.os σ q)
  | .forward p => ∃ v, evalPureRhs (i+1) c.ds ρ r = some v ∧ p.read σ = some v

private theorem tupleWorker_ok {ds : List AnfFunDecl} {f : Nat} {bs as : List AnfAtom}
    {ρ σ : PureEnv} {vs : List PureVal} {p : Rep}
    (h : tupleWorker ds f bs = some p) (hv : evalPureAtoms ρ as = some vs)
    (hb : evalPureAtoms σ bs = some vs) (i : Nat) :
    ∃ v, p.read σ = some v ∧
      evalPureRhs (i+1) ds ρ (.directCall f as) = (if i < 2 then none else some v) := by
  obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  next hl =>
    split at h <;> try contradiction
    next x t fs y he =>
      split at h <;> try contradiction
      next eq =>
        subst y
        obtain ⟨fields,ha,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        obtain ⟨ws,hw,hw'⟩ := args_ok (alias_ok (valid_nil [] σ) _ hb) ha
        have len := hl.1.trans (vals_len hb)
        refine ⟨.ctor t ws,by rw [Rep.read,hw']; rfl,?_⟩
        rw [evalPureRhs,hd,hv]
        simp only [len,beq_self_eq_true,ite_true,he]
        match i with
        | 0 | 1 => rfl
        | i+2 =>
          rw [evalPureExp,evalPureRhs,hw]
          simp [evalPureExp,evalPureAtom,PureEnv.lookup?,PureEnv.bind,List.find?]

private theorem plan_ok {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {c : Frame} (hc : Calls c) {i j : Nat} (hf : Enough c 1 (i+1) (j+1))
    {elim : Bool} {r : AnfRhs} {a : Action} (ha : plan c.ds s elim r = some a) :
    Step c ρ σ i j r a ∨ (c.fw = true ∧ evalPureRhs (i+1) c.ds ρ r = none) := by
  cases r <;> rw [plan] at ha <;> try contradiction
  case atom a =>
    left
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨v,hv,hv'⟩ := arg_ok hs hb
    rw [Step,evalPureRhs,evalPureRhs,hv,hv']
    exact reflDir _ _
  case prim op a b =>
    left
    simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ha
    obtain ⟨_,h₁,_,h₂,rfl⟩ := ha
    obtain ⟨_,h₃,h₄⟩ := arg_ok hs h₁
    obtain ⟨_,h₅,h₆⟩ := arg_ok hs h₂
    rw [Step,evalPureRhs,evalPureRhs,h₃,h₄,h₅,h₆]
    exact reflDir _ _
  case ctorBox t fs =>
    left
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    split at h <;> cases h
    · exact ⟨.ctor t vs,by rw [evalPureRhs,hv]; rfl,by rw [Rep.read,hv']; rfl⟩
    · rw [Step,evalPureRhs,evalPureRhs,hv,hv']
      exact reflDir _ _
  case projField x k =>
    left
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨v,hv,hv'⟩ := hs x p hp
    split at h <;> try contradiction
    next t fs =>
      obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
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
      exact reflDir _ _
  case directCall f as =>
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    split at h
    next p hp =>
      cases h
      split at hp <;> try contradiction
      obtain ⟨v,hr,he⟩ := tupleWorker_ok hp hv hv' i
      split at he
      · right
        exact ⟨by cases hw : c.fw <;> simp [Enough,hw] at hf ⊢ <;> omega, he⟩
      · exact .inl ⟨v,he,hr⟩
    next =>
      cases h
      left
      rw [Step,evalPureRhs,evalPureRhs,hv,hv']
      have := (hc i j f vs hf).1
      unfold invoke evalPureModule at this
      dsimp only at this
      cases hd : c.ds[f]? <;> cases ho : c.os[f]? <;> rw [hd,ho] at this <;> exact this
  case mkPap =>
    left
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    rw [Step,evalPureRhs,evalPureRhs,hv,hv']
    exact reflDir _ _
  case runtimeCall =>
    left
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    rw [Step,evalPureRhs,evalPureRhs,hv,hv']
    exact reflDir _ _
  case mkArray =>
    left
    obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp ha
    cases h
    obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
    rw [Step,evalPureRhs,evalPureRhs,hv,hv']
    exact reflDir _ _

private def Sim (c : Frame) (b : Nat) :=
  ∀ s ρ σ e e' i j, Valid s ρ σ → rewriteExp c.ds c.loop b s e = some e' → Enough c b i j →
    Dir c.fw (evalPureExp i c.ds ρ [] e) (evalPureExp j c.os σ c.js e')


private def arms (i : Nat) (ds : List AnfFunDecl) (ρ : PureEnv) (js : List PureJp)
    (v : PureVal) (as : List AnfAlt) (d : Option AnfExp) :=
  match findMatchingPureAlt v as with
  | some (ps,vs,e) => evalPureExp i ds (ρ.bindMany ps vs) js e
  | none => d.bind (evalPureExp i ds ρ js)

private theorem case_read {ρ : PureEnv} {x : Nat} {v : PureVal} (hx : ρ.lookup? x = some v)
    (i : Nat) (ds : List AnfFunDecl) (js : List PureJp) (as : List AnfAlt) (d : Option AnfExp) :
    evalPureExp (i+1) ds ρ js (.cases x as d) = arms i ds ρ js v as d := by
  rw [evalPureExp.eq_def]
  simp only [hx,arms]
  cases d <;> cases findMatchingPureAlt v as <;> rfl

private theorem arms_ok {c : Frame} {b : Nat} (ih : Sim c b)
    {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {x : Nat} {v : PureVal} (hx : ρ.lookup? x = some v)
    {i j : Nat} (hf : Enough c b i j) {as bs : List AnfAlt} {d d' : Option AnfExp}
    (ha : as.mapM (lowerArm (rewriteExp c.ds c.loop b) s x) = some bs)
    (hd : lowerDefault (rewriteExp c.ds c.loop b) s d = some d') :
    Dir c.fw (arms i c.ds ρ [] v as d) (arms j c.os σ c.js v bs d') := by
  induction as generalizing bs with
  | nil =>
    cases ha
    cases d with
    | none => cases hd; exact reflDir _ _
    | some e =>
      obtain ⟨e',he,rfl⟩ := Option.map_eq_some_iff.mp hd
      exact ih _ _ _ _ _ _ _ hs he hf
  | cons a as tail =>
    cases a with
    | mk t sc ps e =>
      simp only [List.mapM_cons,lowerArm,Bind.bind,Option.bind_eq_some_iff,pure,
        Option.some.injEq] at ha
      obtain ⟨_,⟨s',he,body,hb,rfl⟩,rest,hr,rfl⟩ := ha
      have ht := tail hr
      unfold arms at ht ⊢
      cases sc <;> cases v <;> try exact ht
      · rename_i tag fs
        by_cases h : (tag == t && ps.length == fs.length) = true
        · simp only [findMatchingPureAlt,h,ite_true]
          simp only [Bool.and_eq_true,beq_iff_eq] at h
          obtain ⟨rfl,hl⟩ := h
          exact ih _ _ _ _ _ _ _ (learn_ok e (extend_ok hs he hl) hx hl) hb hf
        · simpa only [findMatchingPureAlt,h,Bool.false_eq_true,ite_false] using ht
      · rename_i n
        by_cases h : (n == t.toUInt64 && ps.isEmpty) = true
        · simp only [findMatchingPureAlt,h,ite_true]
          have hl : ps = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
          subst ps
          cases he
          exact ih _ _ _ _ _ _ _ hs hb hf
        · simpa only [findMatchingPureAlt,h,Bool.false_eq_true,ite_false] using ht

private theorem exit_ok {c : Frame} (hc : Calls c)
    {i j : Nat} (hf : Enough c 1 (i+1) (j+1)) {ρ σ : PureEnv}
    {as bs : List AnfAtom} {vs : List PureVal} (ha : evalPureAtoms ρ as = some vs)
    (hb : evalPureAtoms σ bs = some vs) (f : Nat) :
    Dir c.fw (evalPureExp (i+1) c.ds ρ [] (.tailCall f as))
      (evalPureExp (j+1) c.os σ c.js (exitTo c.loop f bs)) := by
  have tail (ds : List AnfFunDecl) (k : Nat) (env : PureEnv) (js : List PureJp)
      (xs : List AnfAtom) (h : evalPureAtoms env xs = some vs) :
      evalPureExp (k+1) ds env js (.tailCall f xs) = invoke ds f k vs := by
    rw [evalPureExp,h,invoke,evalPureModule]
    dsimp only
    cases ds[f]? <;> rfl
  rw [tail _ _ _ _ _ ha,exitTo]
  split
  next h =>
    have ht := (hc i j f vs hf).2 (beq_iff_eq.mp h)
    rw [evalPureExp,hb]
    unfold jump at ht
    cases hj : c.js.find? (fun z => z.jpId == 0) <;> rw [hj] at ht <;> exact ht
  next =>
    rw [tail _ _ _ _ _ hb]
    exact (hc i j f vs hf).1


private theorem let_read (i : Nat) (ds : List AnfFunDecl) (ρ : PureEnv) (js : List PureJp)
    (x : Nat) (r : AnfRhs) (body : AnfExp) :
    evalPureExp (i+1) ds ρ js (.letVal x r body) =
      (evalPureRhs i ds ρ r).bind (fun v => evalPureExp i ds (ρ.bind x v) js body) := by
  rw [evalPureExp]
  cases evalPureRhs i ds ρ r <;> rfl

private theorem let_ok {c : Frame} (hc : Calls c) {b : Nat} (ih : Sim c b)
    {s : Scope} {ρ σ : PureEnv} (hs : Valid s ρ σ)
    {x : Nat} {r : AnfRhs} {e out : AnfExp}
    (h : rewriteExp c.ds c.loop (b+1) s (.letVal x r e) = some out)
    {i j : Nat} (hf : Enough c (b+1) (i+1) (j+1)) :
    Dir c.fw (evalPureExp (i+1) c.ds ρ [] (.letVal x r e)) (evalPureExp (j+1) c.os σ c.js out) := by
  rw [rewriteExp] at h
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
  have hf' := enough_pred hf
  rw [let_read]
  cases a with
  | emit rhs =>
    dsimp only at h
    split at h <;> try contradiction
    next hx =>
      obtain ⟨body,hb,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [let_read]
      apply bindDir _ _ _ (fun v => ih _ _ _ _ _ _ _ (same_bind hs hx v) hb hf')
      cases b with
      | zero => cases hb
      | succ b =>
        cases i with
        | zero =>
          cases hw : c.fw
          · simp [Enough,hw] at hf'
          · simp [Dir,evalPureRhs]
        | succ i =>
          cases j with
          | zero =>
            cases hw : c.fw
            · simp [Dir,evalPureRhs]
            · simp [Enough,hw] at hf'
          | succ j =>
            rcases plan_ok hs hc (enough_call hf') ha with h | ⟨hw,hn⟩
            · exact h
            · simp [Dir,hw,hn]
  | forward rep =>
    change rewriteExp c.ds c.loop b ((x,rep)::s) e = some out at h
    cases b with
    | zero => cases h
    | succ b =>
      cases i with
      | zero =>
        cases hw : c.fw
        · simp [Enough,hw] at hf'
        · simp [Dir,evalPureRhs]
      | succ i =>
        have he : Enough c (b+1) (i+1) (j+1) := by
          cases hw : c.fw <;> simp [Enough,hw] at hf ⊢ <;> omega
        rcases plan_ok hs hc (enough_call he) ha with ⟨v,hv,hr⟩ | ⟨hw,hn⟩
        · rw [hv]
          exact ih _ _ _ _ _ _ _ (shadow hs hr) h he
        · simp [Dir,hw,hn]

private theorem rewrite_ok {c : Frame} (hc : Calls c) (b : Nat) : Sim c b := by
  induction b with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ b ih =>
    intro s ρ σ e out i j hs h hf
    cases i with
    | zero =>
      cases hw : c.fw
      · simp [Enough,hw] at hf
      · simp [Dir,evalPureExp]
    | succ i =>
      cases j with
      | zero =>
        cases hw : c.fw
        · simp [Dir,evalPureExp]
        · simp [Enough,hw] at hf
      | succ j =>
        have hf' := enough_pred hf
        cases e <;> try exact let_ok hc ih hs h hf
        all_goals rw [rewriteExp] at h
        all_goals try contradiction
        case ret a =>
          obtain ⟨a',ha,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨v,hv,hv'⟩ := arg_ok hs ha
          rw [evalPureExp,evalPureExp,hv,hv']
          exact reflDir _ _
        case tailCall f as =>
          obtain ⟨bs,hb,h⟩ := Option.bind_eq_some_iff.mp h
          cases h
          obtain ⟨vs,hv,hv'⟩ := args_ok hs hb
          exact exit_ok hc (enough_call hf) hv hv' f
        case ifScalar a l r =>
          simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
          obtain ⟨a',ha,l',hl,r',hr,rfl⟩ := h
          obtain ⟨v,hv,hv'⟩ := arg_ok hs ha
          rw [evalPureExp,evalPureExp,hv,hv']
          cases v <;> try exact reflDir _ _
          dsimp only
          split
          · exact ih _ _ _ _ _ _ _ hs hl hf'
          · exact ih _ _ _ _ _ _ _ hs hr hf'
        case cases x as d =>
          obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨v,hv,hv'⟩ := hs x p hp
          rw [case_read hv]
          split at h <;> try contradiction
          next t fs =>
            obtain ⟨vs,he,rfl⟩ := Option.map_eq_some_iff.mp hv'
            have hfb : Enough c b i (j+1) := by
              cases hw : c.fw <;> simp [Enough,hw] at hf ⊢ <;> omega
            rw [arms,select_ok,← vals_len he]
            split at h
            next ps body hm =>
              rw [hm]
              exact ih _ _ _ _ _ _ _ (alias_ok hs ps he) h hfb
            next hm =>
              rw [hm]
              cases d with
              | none => cases h
              | some body => exact ih _ _ _ _ _ _ _ hs h hfb
          next y =>
            simp only [Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
            obtain ⟨bs,hb,d',hd,rfl⟩ := h
            change σ.lookup? y = some v at hv'
            rw [case_read hv']
            exact arms_ok ih hs hv hf' hb hd


mutual
private def tailTarget : AnfExp → Option Nat
  | .letVal _ _ e => tailTarget e
  | .ifScalar _ l r => tailTarget l <|> tailTarget r
  | .cases _ as d => tailInArms as <|> (match d with | none => none | some e => tailTarget e)
  | .tailCall f _ => some f
  | _ => none
private def tailInArms : List AnfAlt → Option Nat
  | [] => none
  | .mk _ _ _ e :: as => tailTarget e <|> tailInArms as
end

private def budget := 256

private def block (ds : List AnfFunDecl) (loop : Option Nat) (d : AnfFunDecl) : Option AnfExp := do
  let s ← extend [] (d.params.map Prod.fst)
  rewriteExp ds loop budget s d.body

/-- Loop parameters are owned block parameters. Keep other procedure indices
    stable for ordinary calls and for references stored in closures. -/
private def choose (ds : List AnfFunDecl) (d : AnfFunDecl) :
    Option (Nat × AnfFunDecl × AnfExp) := do
  let f ← tailTarget d.body
  let helper ← ds[f]?
  if helper.params.length > 5 || !helper.params.all (·.2 == .owned) ||
      helper.layout.rawCounts != d.layout.rawCounts || helper.layout.rawReads != d.layout.rawReads ||
      !helper.layout.wide.isEmpty || helper.layout.wideResult then none else
    return (f,helper,← block ds (some f) helper)

private def transformDecl (contify : Bool) (ds : List AnfFunDecl) (d : AnfFunDecl) :
    Option AnfFunDecl := do
  if !d.layout.wide.isEmpty || d.layout.wideResult then none else
  match if contify then choose ds d else none with
  | none => return {d with body := ← block ds none d}
  | some (f,helper,body) =>
    return {d with body := .jp 0 (helper.params.map Prod.fst) body (← block ds (some f) d)
                   nextFreshId := max d.nextFreshId helper.nextFreshId }

private def transform (contify : Bool) (m : AnfModule) : AnfModule :=
  {m with funcs := m.funcs.map fun d => (transformDecl contify m.funcs d).getD d}

def unboxKnownCtors (m : AnfModule) : AnfModule := transform false m

/-- Fuse constructor forwarding into the same traversal that rewrites all
    tail edges to the selected helper, including that helper's back edges. -/
def contifyTailHelpers (m : AnfModule) : AnfModule := transform true m

def unboxContify (m : AnfModule) : AnfModule := contifyTailHelpers m

def nestedBench : AnfModule :=
  ⟨[{ name := "nested", params := [(0,.owned)], body := nestedMatch }],0⟩

set_option maxRecDepth 32768 in
theorem nested_case_pruned :
    ((unboxKnownCtors nestedBench).funcs[0]!).body =
      .cases 0 [.mk 2 false [1,2] (.letVal 7 (.prim .add (.var 1) (.var 2)) (.ret (.var 7)))] none ∧
    evalPureModule 16 (unboxKnownCtors nestedBench) [.ctor 2 [.scalar 30,.scalar 12]] =
      some (.scalar 42) := ⟨rfl,rfl⟩

set_option maxRecDepth 32768 in
theorem statePairLoopBench_allocations :
    evalPureModule 64 statePairLoopBench [.scalar 2] = some (.scalar 42) ∧
    evalPureModule 64 (unboxContify statePairLoopBench) [.scalar 2] = some (.scalar 42) ∧
    Specialize.rcMeasure statePairLoopBench 2 = some (42,4) ∧
    Specialize.rcMeasure (unboxContify statePairLoopBench) 2 = some (42,0) ∧
    (match (unboxContify statePairLoopBench).funcs[0]!.body with
      | .jp 0 [0,1] (.ifScalar _ (.letVal _ _ (.letVal _ _ (.jmp 0 _))) _) (.jmp 0 _) => true
      | _ => false) = true := ⟨rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms nested_case_pruned
#trjitt_verify_axioms statePairLoopBench_allocations

/-- The same wrapper is called in three contexts. A field consumer gets
    the unboxed worker, a returning caller keeps the boxed ABI, and an
    unsupported array operation causes only its own declaration to fall back. -/
private def family : AnfModule :=
  let call := AnfRhs.directCall 1 [.var 0,.scalar 9]
  ⟨[{ name := "consume", params := [(0,.owned)],
      body := .letVal 1 call (.letVal 2 (.projField 1 0) (.ret (.var 2))) },
    { name := "pair", params := [(0,.owned),(1,.owned)],
      body := .letVal 2 (.ctorBox 0 [.var 0,.var 1]) (.ret (.var 2)) },
    { name := "escape", params := [(0,.owned)], body := .letVal 1 call (.ret (.var 1)) },
    { name := "fallback", params := [(0,.owned)],
      body := .letVal 1 (.arrayGet 0 (.scalar 0)) (.tailCall 1 [.var 1,.scalar 9]) }],0⟩

set_option maxRecDepth 32768 in
/-- #tooth. Neither an escape nor an unsupported caller can change the
    wrapper signature or disable an independent successful call rewrite. -/
theorem tooth_tuple_family_fallback :
    let out := unboxContify family
    out.funcs[0]!.body = .ret (.var 0) ∧
    out.funcs[1]? = family.funcs[1]? ∧ out.funcs[2]? = family.funcs[2]? ∧
    out.funcs[3]? = family.funcs[3]? ∧
    Specialize.rcMeasure family 13 = some (13,1) ∧
    Specialize.rcMeasure out 13 = some (13,0) ∧
    evalPureModule 16 {out with entryFunc := 2} [.scalar 13] =
      some (.ctor 0 [.scalar 13,.scalar 9]) ∧
    evalPureModule 16 {out with entryFunc := 3} [.array [.scalar 15]] =
      some (.ctor 0 [.scalar 15,.scalar 9]) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_tuple_family_fallback

private def Joined (ds : List AnfFunDecl) (f : Nat) (js : List PureJp) :=
  ∃ d body ρ, ds[f]? = some d ∧ block ds (some f) d = some body ∧
    js = [⟨0,d.params.map Prod.fst,ρ,body⟩]

private theorem choose_ok {ds : List AnfFunDecl} {d hd : AnfFunDecl} {f : Nat} {e : AnfExp}
    (h : choose ds d = some (f,hd,e)) (ρ : PureEnv) :
    Joined ds f [⟨0,hd.params.map Prod.fst,ρ,e⟩] := by
  simp only [choose,Bind.bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,h₁,h⟩ := h
  split at h <;> try contradiction
  next =>
    obtain ⟨_,h₂,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨_,_,_,h₁,h₂,rfl⟩

private theorem block_ok {c : Frame} (hc : Calls c) {d : AnfFunDecl} {e : AnfExp}
    (h : block c.ds c.loop d = some e) (σ : PureEnv) {vs : List PureVal} (hl : d.params.length = vs.length)
    {i j : Nat} (hf : Enough c budget i j) :
    Dir c.fw (evalPureExp i c.ds (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body)
      (evalPureExp j c.os (σ.bindMany (d.params.map Prod.fst) vs) c.js e) := by
  obtain ⟨s,he,hb⟩ := Option.bind_eq_some_iff.mp h
  exact rewrite_ok hc budget _ _ _ _ _ _ _ (extend_ok (valid_nil [] σ) he
    (by rw [List.length_map,hl])) hb hf

private def Runs (ds os : List AnfFunDecl) (fw : Bool) (n : Nat) :=
  ∀ i j f vs, (if fw then i ≤ n ∧ (budget+3)*n ≤ j else j ≤ n ∧ (budget+3)*n ≤ i) →
    Dir fw (invoke ds f i vs) (invoke os f j vs) ∧
    ∀ js, Joined ds f js → Dir fw (invoke ds f i vs) (jump os js j vs)

private theorem smaller {ds os : List AnfFunDecl} {fw : Bool} {n : Nat} (ih : Runs ds os fw n)
    (loop : Option Nat) (js : List PureJp) (ok : ∀ f, loop = some f → Joined ds f js) :
    Calls ⟨ds,os,loop,js,fw,n+1,(budget+3)*n⟩ := by
  intro i j f vs hf
  have h := ih i j f vs (by cases fw <;> simp [Enough] at hf ⊢ <;> omega)
  exact ⟨h.1,fun e => h.2 js (ok f e)⟩

/-- A skipped body still runs with the new declaration table. Simulate
    identical syntax at the same fuel bounds as calls, including PAPs that
    may invoke a rewritten function and then apply further arguments. -/
private def Unchanged (ds os : List AnfFunDecl) (fw : Bool) (n : Nat) :=
  ∀ i j, (if fw then i ≤ n ∧ (budget+3)*n ≤ j else j ≤ n ∧ (budget+3)*n ≤ i) →
    (∀ ρ js e, Dir fw (evalPureExp i ds ρ js e) (evalPureExp j os ρ js e)) ∧
    (∀ ρ r, Dir fw (evalPureRhs i ds ρ r) (evalPureRhs j os ρ r)) ∧
    (∀ v vs, Dir fw (evalPureApply i ds v vs) (evalPureApply j os v vs))

private theorem unchanged_succ {ds os : List AnfFunDecl} {fw : Bool} {n : Nat}
    (calls : Runs ds os fw n) (prev : Unchanged ds os fw n) : Unchanged ds os fw (n+1) := by
  intro i j hf
  rw [Nat.mul_succ] at hf
  cases i <;> cases j
  case zero.zero | zero.succ | succ.zero =>
    cases fw <;> simp [Dir,evalPureExp,evalPureRhs,evalPureApply] at hf ⊢
  rename_i i j
  have bound : if fw then i ≤ n ∧ (budget+3)*n ≤ j else j ≤ n ∧ (budget+3)*n ≤ i := by
    cases fw <;> simp at hf ⊢ <;> omega
  obtain ⟨exp,rhs,ap⟩ := prev i j bound
  have call (f : Nat) (vs : List PureVal) := (calls i j f vs bound).1
  have direct (ρ : PureEnv) (f : Nat) (xs : List AnfAtom) :
      Dir fw (evalPureRhs (i+1) ds ρ (.directCall f xs))
        (evalPureRhs (j+1) os ρ (.directCall f xs)) := by
    rw [evalPureRhs,evalPureRhs]
    cases evalPureAtoms ρ xs with
    | none => cases ds[f]? <;> cases os[f]? <;> exact reflDir _ _
    | some vs =>
      have h := call f vs
      simp only [invoke,evalPureModule] at h
      cases hd : ds[f]? <;> cases ho : os[f]? <;> rw [hd,ho] at h <;> exact h
  refine ⟨?_,?_,?_⟩
  · intro ρ js e
    cases e <;> simp only [evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1)] <;>
      try exact exp _ _ _
    case letVal x r e =>
      have h := bindDir (rhs ρ r) (fun v => evalPureExp i ds (ρ.bind x v) js e)
        (fun v => evalPureExp j os (ρ.bind x v) js e) (fun _ => exp _ _ _)
      cases hi : evalPureRhs i ds ρ r <;> cases hj : evalPureRhs j os ρ r <;>
        rw [hi,hj] at h <;> exact h
    case tailCall f xs => exact direct ρ f xs
    all_goals (repeat' first | exact exp _ _ _ | exact reflDir _ _ | split)
  · intro ρ r
    cases r <;> rw [evalPureRhs,evalPureRhs] <;> try exact reflDir _ _
    case directCall f xs => exact direct ρ f xs
    case applyN => split <;> first | exact ap _ _ | exact reflDir _ _
  · intro v vs
    cases v <;> try exact reflDir _ _
    rename_i f ar cs
    by_cases h : (cs ++ vs).length < ar
    · simp only [evalPureApply,h,ite_true]; exact reflDir _ _
    have run (fs : List AnfFunDecl) (k : Nat) :
        evalPureApply (k+1) fs (.pap f ar cs) vs =
          (invoke fs f k ((cs ++ vs).take ar)).bind fun w =>
            if ((cs ++ vs).drop ar).isEmpty then some w
            else evalPureApply k fs w ((cs ++ vs).drop ar) := by
      simp only [evalPureApply,h,ite_false,invoke,evalPureModule,List.length_take,
        Nat.min_eq_left (Nat.le_of_not_lt h)]
      cases fs[f]? with
      | none => rfl
      | some d =>
        by_cases he : d.params.length = ar
        · simp only [he,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
          cases evalPureExp k fs _ [] d.body <;> rfl
        · simp [he]
    rw [run,run]
    apply bindDir (call _ _)
    intro w
    split <;> first | exact ap _ _ | exact reflDir _ _

private theorem transfer {ds os : List AnfFunDecl} {flag fw : Bool}
    (h : os = ds.map fun d => (transformDecl flag ds d).getD d) (n : Nat) :
    Runs ds os fw n ∧ Unchanged ds os fw n := by
  induction n with
  | zero =>
    constructor
    case right =>
      intro i j hf
      cases fw <;> simp at hf <;> subst_vars <;> simp [Dir,evalPureExp,evalPureRhs,evalPureApply]
    intro i j f vs hf
    have empty (fs : List AnfFunDecl) : invoke fs f 0 vs = none := by
      unfold invoke evalPureModule
      dsimp only
      split
      · rfl
      · split <;> rfl
    cases fw
    · simp only [Bool.false_eq_true,ite_false,Nat.le_zero] at hf
      obtain ⟨rfl,_⟩ := hf
      refine ⟨by simp [Dir,empty],fun js hj => ?_⟩
      obtain ⟨d,e,ρ,_,_,rfl⟩ := hj
      simp [Dir,jump,List.find?,evalPureExp]
    · simp only [ite_true,Nat.le_zero] at hf
      obtain ⟨rfl,_⟩ := hf
      simp [Dir,empty]
  | succ n ih =>
    obtain ⟨ih,prev⟩ := ih
    have same := unchanged_succ ih prev
    refine ⟨?_,same⟩
    intro i j f vs hf
    have keep := (same i j hf).1
    rw [Nat.mul_succ] at hf
    have direct := smaller ih none [] (by intro _ h; contradiction)
    have loop (k : Nat) (js : List PureJp) (ok : Joined ds k js) :=
      smaller ih (some k) js (fun _ e => by cases e; exact ok)
    constructor
    · have ho := congrArg (fun fs : List AnfFunDecl => fs[f]?) h
      simp only [List.getElem?_map] at ho
      simp only [invoke,evalPureModule,ho]
      cases ds[f]?
      · exact reflDir _ _
      rename_i d
      simp only [Option.map_some]
      cases ht : transformDecl flag ds d
      · simp only [Option.getD_none]
        split <;> first | exact keep _ _ _ | exact reflDir _ _
      simp only [Option.getD_some]
      unfold transformDecl at ht
      split at ht <;> try contradiction
      split at ht
      next =>
        obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp ht
        cases ht
        dsimp only
        split
        next ha =>
          exact block_ok direct he [] (beq_iff_eq.mp ha)
            (by cases fw <;> simp [Enough] at hf ⊢ <;> omega)
        next => exact reflDir _ _
      next k helper body hk =>
        have hc : choose ds d = some (k,helper,body) := by
          split at hk <;> first | exact hk | contradiction
        obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp ht
        cases ht
        dsimp only
        split
        next ha =>
          cases j with
          | zero =>
            cases fw
            · simp [Dir,evalPureExp]
            · simp at hf
          | succ j =>
            rw [evalPureExp]
            exact block_ok (loop _ _ (choose_ok hc _)) he [] (beq_iff_eq.mp ha)
              (by cases fw <;> simp [Enough] at hf ⊢ <;> omega)
        next => exact reflDir _ _
    · intro js hj
      have hc := loop f js hj
      obtain ⟨d,e,ρ,hd,he,rfl⟩ := hj
      simp only [invoke,evalPureModule,hd,jump,List.find?,beq_self_eq_true,List.length_map]
      split
      next ha =>
        exact block_ok hc he ρ (beq_iff_eq.mp ha)
          (by cases fw <;> simp [Enough] at hf ⊢ <;> omega)
      next => exact reflDir _ _

private theorem transform_sound (flag : Bool) (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (transform flag m) xs = some v) := by
  let os := (transform flag m).funcs
  have runs (fw : Bool) (n : Nat) :=
    (transfer (ds := m.funcs) (os := os) (flag := flag) (fw := fw) rfl n).1
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨(budget+3)*i,(runs true i i ((budget+3)*i) m.entryFunc xs
      ⟨Nat.le_refl _,Nat.le_refl _⟩).1 v hi⟩
  · rintro ⟨j,hj⟩
    exact ⟨(budget+3)*j,(runs false j ((budget+3)*j) j m.entryFunc xs
      ⟨Nat.le_refl _,Nat.le_refl _⟩).1 v hj⟩

theorem unboxKnownCtors_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (unboxKnownCtors m) xs = some v) := transform_sound false m xs v

theorem unboxContify_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (unboxContify m) xs = some v) := transform_sound true m xs v

theorem optimize_unboxContify_sound (m : AnfModule) (l : Specialize.Limits)
    (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (unboxContify (Specialize.optimizeAnf m l)) xs = some v) :=
  (Specialize.optimizeAnf_sound m l xs v).trans (unboxContify_sound _ xs v)

#trjitt_verify_axioms unboxKnownCtors_sound
#trjitt_verify_axioms unboxContify_sound
#trjitt_verify_axioms optimize_unboxContify_sound


/-! Independent semantics of the escape test. The operand environment is
    split at the allocation site. Only field reads and case dispatch can
    consult the separate tag and fields. A binding in the inner segment
    shadows the virtual variable, also across lexical joins. -/
structure Virtual where
  x : Nat
  tag : UInt16
  fields : List PureVal
  outer : PureEnv

namespace Virtual

def plain (q : Virtual) (inner : PureEnv) := inner ++ q.outer

private def full (q : Virtual) (inner : PureEnv) :=
  inner ++ q.outer.bind q.x (.ctor q.tag q.fields)

def active (q : Virtual) (inner : PureEnv) := !(inner.map Prod.fst).contains q.x

def readRhs (q : Virtual) (inner : PureEnv) (ds : List AnfFunDecl) (k : Nat) (r : AnfRhs) :=
  match k, r with
  | _+1, .projField y i =>
    if q.active inner && q.x == y then q.fields[i]?
    else evalPureRhs k ds (q.plain inner) r
  | _, _ => evalPureRhs k ds (q.plain inner) r

def dispatch (q : Virtual) (inner : PureEnv) (y : Nat) (as : List AnfAlt) :
    Option (Option (List Nat × List PureVal × AnfExp)) :=
  if q.active inner && q.x == y then
    some ((selectArm q.tag q.fields.length as).map fun (ps,e) => (ps,q.fields,e))
  else ((q.plain inner).lookup? y).map (fun v => findMatchingPureAlt v as)

def eval (q : Virtual) (ds : List AnfFunDecl) : Nat → PureEnv → List PureJp → AnfExp → Option PureVal
  | 0, _, _, _ => none
  | k+1, inner, js, e =>
    match e with
    | .ret a => evalPureAtom (q.plain inner) a
    | .letVal x r body =>
      (q.readRhs inner ds k r).bind (fun v => q.eval ds k (inner.bind x v) js body)
    | .dup _ e | .drop _ e | .dropReuse _ e => q.eval ds k inner js e
    | .reset _ y n ps body =>
      match (q.plain inner).lookup? y with
      | some (.ctor _ fs) =>
        if fs.length == n && ps.length == n then q.eval ds k (inner.bindMany ps fs) js body
        else none
      | _ => none
    | .ifScalar a t f =>
      match evalPureAtom (q.plain inner) a with
      | some (.scalar v) => q.eval ds k inner js (if v != 0 then t else f)
      | _ => none
    | .cases y as d =>
      match q.dispatch inner y as with
      | some (some (ps,vs,body)) => q.eval ds k (inner.bindMany ps vs) js body
      | some none => d.bind (q.eval ds k inner js)
      | none => none
    | .jp id ps loop body => q.eval ds k inner (⟨id,ps,inner,loop⟩::js) body
    | .jmp id as =>
      match js.find? (·.jpId == id), evalPureAtoms (q.plain inner) as with
      | some jp, some vs =>
        if jp.params.length == vs.length then q.eval ds k (jp.declEnv.bindMany jp.params vs) js jp.jpBody
        else none
      | _, _ => none
    | .tailCall f as => (evalPureAtoms (q.plain inner) as).bind (invoke ds f k)

private theorem lookup (q : Virtual) (p : PureEnv) (y : Nat) :
    (q.full p).lookup? y =
      if q.active p && q.x == y then some (.ctor q.tag q.fields) else (q.plain p).lookup? y := by
  induction p with
  | nil => by_cases h : q.x = y <;> simp [full,plain,active,PureEnv.bind,PureEnv.lookup?,List.find?,h]
  | cons a p ih =>
    rcases a with ⟨z,v⟩
    by_cases h : z = y
    · subst z
      by_cases e : q.x = y <;> simp [full,plain,active,PureEnv.lookup?,List.find?,e]
    · by_cases e : q.x = y
      · have ha : q.active ((z,v)::p) = q.active p := by simp [active,e,Ne.symm h]
        rw [ha]
        simpa [full,plain,PureEnv.lookup?,List.find?,h] using ih
      · simpa [full,plain,active,PureEnv.lookup?,List.find?,e,h] using ih

private theorem lookup_safe {q : Virtual} {p : PureEnv} {y : Nat}
    (h : q.active p = true → q.x ≠ y) :
    (q.full p).lookup? y = (q.plain p).lookup? y := by
  rw [lookup]
  split
  next hh => exact False.elim (h (Bool.and_eq_true _ _ |>.mp hh).1
    (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hh).2))
  next => rfl

private theorem atom_safe {q : Virtual} {p : PureEnv} {a : AnfAtom}
    (h : q.active p = true → atomTouchesVar q.x a = false) :
    evalPureAtom (q.full p) a = evalPureAtom (q.plain p) a := by
  cases a with
  | scalar => rfl
  | var y => exact lookup_safe (by simpa [atomTouchesVar] using h)

private theorem atoms_safe {q : Virtual} {p : PureEnv} {as : List AnfAtom}
    (h : q.active p = true → as.any (atomTouchesVar q.x) = false) :
    evalPureAtoms (q.full p) as = evalPureAtoms (q.plain p) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at h
    rw [evalPureAtoms,atom_safe (fun e => (h e).1),ih (fun e => (h e).2),evalPureAtoms]

private theorem rhs_safe {q : Virtual} {p : PureEnv} (ds : List AnfFunDecl) (k : Nat)
    (r : AnfRhs) (h : q.active p = true →
      (match r with | .projField .. => true | _ => !rhsTouchesVar q.x r) = true) :
    evalPureRhs k ds (q.full p) r = q.readRhs p ds k r := by
  cases k with
  | zero => rfl
  | succ k =>
    have loc (y : Nat) (hy : q.active p = true → q.x ≠ y) := lookup_safe hy
    have one (a : AnfAtom) (ha : q.active p = true → atomTouchesVar q.x a = false) := atom_safe ha
    have many (as : List AnfAtom) (ha : q.active p = true → as.any (atomTouchesVar q.x) = false) :=
      atoms_safe ha
    cases r
    case projField y i =>
      rw [readRhs,evalPureRhs,lookup]
      cases he : q.active p && q.x == y <;> rfl
    all_goals
      simp only [rhsTouchesVar,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
      unfold readRhs
      simp (disch := grind) only [evalPureRhs,one,many,loc]

private theorem full_bind (q : Virtual) (p : PureEnv) (ps : List Nat) (vs : List PureVal) :
    (q.full p).bindMany ps vs = q.full (p.bindMany ps vs) := by
  induction ps generalizing p vs with
  | nil => rfl
  | cons x ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (p.bind x v) vs

private theorem active_bind {q : Virtual} {p : PureEnv} {ps : List Nat} {vs : List PureVal}
    (hl : ps.length = vs.length) (h : q.active (p.bindMany ps vs) = true) :
    q.active p = true ∧ ps.contains q.x = false := by
  induction ps generalizing p vs with
  | nil => exact ⟨h,rfl⟩
  | cons x ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨ha,hb⟩ := ih (p := p.bind x v) (vs := vs) (Nat.succ.inj hl) h
      simp [active,PureEnv.bind] at ha hb ⊢
      exact ⟨ha.2,ha.1,hb⟩


private theorem match_safe (v : PureVal) (as : List AnfAlt) {ps : List Nat} {vs : List PureVal}
    {e : AnfExp} (h : findMatchingPureAlt v as = some (ps,vs,e)) (x : Nat) :
    ps.length = vs.length ∧ (armsSafe as x = true → ps.contains x = false →
      checkNonEscaping e x = true) := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    cases a with
    | mk t sc ys body =>
      have rest (hr : findMatchingPureAlt v as = some (ps,vs,e)) :=
        And.intro (ih hr).1 (fun (ha : armsSafe (.mk t sc ys body :: as) x = true) =>
          (ih hr).2 (Bool.and_eq_true _ _ |>.mp ha).2)
      cases sc <;> cases v <;> try exact rest h
      · simp only [findMatchingPureAlt] at h
        split at h
        next hm =>
          cases h
          simp only [Bool.and_eq_true,beq_iff_eq] at hm
          exact ⟨hm.2,by simp [armsSafe]; grind⟩
        next => exact rest h
      · simp only [findMatchingPureAlt] at h
        split at h
        next hm =>
          cases h
          have := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hm).2
          subst ys
          exact ⟨rfl,by simp [armsSafe]; grind⟩
        next => exact rest h

private def liftJp (q : Virtual) (jp : PureJp) := {jp with declEnv := q.full jp.declEnv}

private def SafeJp (q : Virtual) (jp : PureJp) :=
  q.active jp.declEnv = true → jp.params.contains q.x = false →
    checkNonEscaping jp.jpBody q.x = true

private theorem lift_find (q : Virtual) (js : List PureJp) (id : Nat) :
    (js.map q.liftJp).find? (·.jpId == id) = (js.find? (·.jpId == id)).map q.liftJp := by
  induction js with
  | nil => rfl
  | cons a js ih =>
    simp only [List.map_cons,List.find?,liftJp] at *
    cases a.jpId == id <;> first | rfl | exact ih

private theorem dispatch_ok (q : Virtual) (p : PureEnv) (y : Nat) (as : List AnfAlt) :
    q.dispatch p y as = ((q.full p).lookup? y).map (fun v => findMatchingPureAlt v as) := by
  rw [dispatch,lookup]
  split <;> simp [select_ok]

private theorem eval_ok (q : Virtual) (ds : List AnfFunDecl) (k : Nat) (p : PureEnv)
    (js : List PureJp) (e : AnfExp) (hj : ∀ jp ∈ js, q.SafeJp jp)
    (h : q.active p = true → checkNonEscaping e q.x = true) :
    evalPureExp k ds (q.full p) (js.map q.liftJp) e = q.eval ds k p js e := by
  induction k generalizing p js e with
  | zero => rfl
  | succ k ih =>
    cases e <;> rw [eval] <;> rw [checkNonEscaping.eq_def] at h <;> dsimp only at h
    case ret a =>
      rw [evalPureExp]
      exact atom_safe (by simpa using h)
    case letVal x r e =>
      have hr := rhs_safe (q := q) (p := p) ds k r (fun ha => (Bool.and_eq_true _ _ |>.mp (h ha)).1)
      rw [let_read,hr]
      cases q.readRhs p ds k r with
      | none => rfl
      | some v =>
        apply ih (p.bind x v) js e hj
        simp [active,PureEnv.bind] at h ⊢
        grind
    case dup | drop | dropReuse =>
      rw [evalPureExp]
      apply ih _ _ _ hj
      exact fun ha => (Bool.and_eq_true _ _ |>.mp (h ha)).2
    case reset r y n ps e =>
      simp only [Bool.and_eq_true,bne_iff_ne] at h
      rw [evalPureExp,lookup_safe (fun ha => (h ha).1.1)]
      cases (q.plain p).lookup? y with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i t fs
        dsimp only
        split <;> try rfl
        rename_i he
        simp only [Bool.and_eq_true,beq_iff_eq] at he
        rw [full_bind]
        apply ih _ _ _ hj
        intro hv
        obtain ⟨h₁,h₂⟩ := active_bind (he.2.trans he.1.symm) hv
        simpa only [h₂,Bool.false_or] using (h h₁).2
    case ifScalar a l r =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      rw [evalPureExp,atom_safe (fun ha => (h ha).1.1)]
      cases evalPureAtom (q.plain p) a with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        dsimp only
        split
        · exact ih _ _ _ hj (fun ha => (h ha).1.2)
        · exact ih _ _ _ hj (fun ha => (h ha).2)
    case cases y as d =>
      rw [evalPureExp.eq_def,dispatch_ok]
      dsimp only
      simp only [Bool.and_eq_true] at h
      cases (q.full p).lookup? y with
      | none => rfl
      | some v =>
        simp only [Option.map_some]
        cases hm : findMatchingPureAlt v as with
        | none =>
          cases d with
          | none => rfl
          | some body => exact ih _ _ _ hj (fun ha => (h ha).2)
        | some a =>
          rcases a with ⟨ps,vs,body⟩
          obtain ⟨hl,hb⟩ := match_safe v as hm q.x
          dsimp only
          rw [full_bind]
          exact ih _ _ _ hj (fun h' => hb (h (active_bind hl h').1).1 (active_bind hl h').2)
    case jp id ps loop e =>
      simp only [Bool.and_eq_true] at h
      rw [evalPureExp]
      apply ih _ (⟨id,ps,p,loop⟩::js) _ _ (fun ha => (h ha).2)
      intro jp hm
      rcases List.mem_cons.mp hm with rfl | ht
      · intro ha hn
        change ps.contains q.x = false at hn
        simpa only [hn,Bool.false_or] using (h ha).1
      · exact hj _ ht
    case jmp id as =>
      rw [evalPureExp,lift_find,atoms_safe (by simpa using h)]
      cases hm : js.find? (·.jpId == id) with
      | none => rfl
      | some jp =>
        cases evalPureAtoms (q.plain p) as with
        | none => rfl
        | some vs =>
          dsimp only [Option.map_some,liftJp]
          split <;> try rfl
          next he =>
            rw [full_bind]
            apply ih _ _ _ hj
            intro hv
            obtain ⟨ha,hn⟩ := active_bind (beq_iff_eq.mp he) hv
            exact hj jp (List.mem_of_find?_eq_some hm) ha hn
    case tailCall f as =>
      rw [evalPureExp,atoms_safe (by simpa using h)]
      unfold invoke evalPureModule
      dsimp only
      cases ds[f]? <;> cases evalPureAtoms (q.plain p) as <;> rfl
end Virtual

example : Virtual.eval ⟨0,2,[.scalar 30,.scalar 12],[]⟩ [] 16 [] [] nestedMatch = some (.scalar 42) := rfl

/-- For every fuel, even with pre-existing shadowed bindings, execution needs
    no operand for the box. Its two observations are implemented by indexing
    the fields and selecting by tag and arity. -/
theorem checkNonEscaping_sound (body : AnfExp) (x : Nat) (h : checkNonEscaping body x = true)
    (ds : List AnfFunDecl) (ρ : PureEnv) (t : UInt16) (vs : List PureVal) (k : Nat) :
    evalPureExp k ds (ρ.bind x (.ctor t vs)) [] body =
      Virtual.eval ⟨x,t,vs,ρ⟩ ds k [] [] body :=
  Virtual.eval_ok ⟨x,t,vs,ρ⟩ ds k [] [] body (by simp) (fun _ => h)

#trjitt_verify_axioms checkNonEscaping_sound


def statePairSSA :=
  lowerAnfToSinterModule (perceusCompileModule (unboxContify statePairLoopBench))

set_option maxRecDepth 65536 in
theorem statePairLoopBench_lowered :
    Sinter.Ir.checkModuleWf statePairSSA = true ∧
    Scalar.runWord statePairSSA 2 = some (tagScalar 42) := by decide +kernel

#trjitt_verify_axioms statePairLoopBench_lowered

end Sinter.Perceus.UnboxContify
