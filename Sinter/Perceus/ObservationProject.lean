-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

/-!
# Project the answer through a recursive persistent update

A recursive walk can return an answer together with a compressed index.
Consumers of the answer alone can tail-call the walk without performing
the stores on the way back. Other clients, including all materializing
calls and exported entry points, retain the original producer.

Run on boxed, well-formed functional ANF before ownership inference.
The recognizer checks every exit, retains prefix reads (including
potentially failing reads), and never drops arbitrary rhs computations.
The only update it removes is a total functional array replacement whose
result goes exclusively to the other field of the returned pair.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationProject

/-- The answer can be either field. -/
inductive Side where
  | first | second
  deriving DecidableEq, Inhabited, Repr

def Side.index : Side → Nat | .first => 0 | .second => 1

def Side.pair {α : Type} (s : Side) (answer state : α) : List α :=
  match s with | .first => [answer,state] | .second => [state,answer]

def Side.select {α : Type} (s : Side) (x y : α) : α :=
  match s with | .first => x | .second => y

/-- The exact suffix removed after a recursive return. -/
structure Write where
  answer : AnfVar
  state : AnfVar
  index : AnfAtom
  updated : AnfVar
  pair : AnfVar

def Write.suffix (w : Write) (s : Side) : AnfExp :=
  .letVal w.updated (.arraySetCow w.state w.index (.var w.answer)) (
    .letVal w.pair (.ctorBox 0 (s.pair (.var w.answer) (.var w.updated))) (.ret (.var w.pair)))

/-- Local transport at a recursive exit in the ANF interpreter.
    The actual state contents, index and answer are unconstrained.
    Out-of-bounds writes obey the same projection law. -/
theorem Write.project (w : Write) (s : Side) (ds : List AnfFunDecl)
    (env : PureEnv) (js : List PureJp) (fuel : Nat)
    (es : List PureVal) (i : UInt64) (v : PureVal)
    (a : env.lookup? w.state = some (.array es))
    (b : evalPureAtom env w.index = some (.scalar i))
    (c : env.lookup? w.answer = some v)
    (fresh : w.updated ≠ w.answer) :
    ∃ u, evalPureExp (fuel+3) ds env js (w.suffix s) =
      some (.ctor 0 (s.pair v (.array u))) := by
  refine ⟨(if i.toNat < es.length then es.set i.toNat v else es), ?_⟩
  have h : ∀ z, (env.bind w.updated z).lookup? w.answer = some v := by
    intro z
    simpa [PureEnv.lookup?, PureEnv.bind, fresh] using c
  have self : ∀ (l : PureEnv) x z, (l.bind x z).lookup? x = some z := by
    intros; simp [PureEnv.lookup?, PureEnv.bind]
  simp [evalPureAtom] at b
  cases s <;> by_cases valid : i.toNat < es.length <;>
    simp [suffix, Side.pair, evalPureExp, evalPureRhs, evalPureAtoms, evalPureAtom, a,b,c,
      valid,h,self]

/-- A successful parse is a witness for the exact suffix accepted,
    including that the update's binder cannot overwrite the answer. -/
structure Exit (s : Side) (x y : AnfVar) (b : AnfExp) where
  write : Write
  answer : write.answer = s.select x y
  state : write.state = s.select y x
  fresh : write.updated ≠ write.answer
  exactBody : b = write.suffix s

/-- Parse only a write of the retained answer itself into its sibling.
    The interpreter law for this precise, checked suffix is Write.project. -/
def inspect? (s : Side) (x y : AnfVar) (b : AnfExp) : Option (Exit s x y b) := do
  match shape : b with
  | .letVal u (.arraySetCow arr i (.var v))
      (.letVal p (.ctorBox 0 [.var a,.var c]) (.ret (.var out)) (.scannedPtr 0)) (.scannedPtr 0) =>
    if valid : v = s.select x y ∧ arr = s.select y x ∧ u ≠ v ∧
        s.select a c = v ∧ s.select c a = u ∧ p = out then
      return ⟨⟨v,arr,i,u,p⟩,valid.1,valid.2.1,valid.2.2.1,by
        rw [shape]
        rcases valid with ⟨_,_,_,ha,hc,hp⟩
        cases s <;> simp only [Side.select] at ha hc <;>
          simp only [ha,hc,hp,Write.suffix,Side.pair]⟩
    else none
  | _ => none

theorem Exit.project {s : Side} {x y : AnfVar} {b : AnfExp}
    (e : Exit s x y b) (ds : List AnfFunDecl)
    (env : PureEnv) (js : List PureJp) (fuel : Nat)
    (es : List PureVal) (i : UInt64) (v : PureVal)
    (arr : env.lookup? (s.select y x) = some (.array es))
    (idx : evalPureAtom env e.write.index = some (.scalar i))
    (ans : env.lookup? (s.select x y) = some v) :
    ∃ u, evalPureExp (fuel+3) ds env js b = some (.ctor 0 (s.pair v (.array u))) := by
  rw [e.exactBody]
  apply e.write.project s ds env js fuel es i v _ idx _ e.fresh
  · rwa [e.state]
  · rwa [e.answer]


/-- An execution has already reached the backward continuation of a
    recursive call. Save the lexical bindings, just as the interpreter
    does at a case arm. The contract is indexed by the executable check. -/
structure Frame (s : Side) where
  x : AnfVar
  y : AnfVar
  distinct : x ≠ y
  env : PureEnv
  body : AnfExp
  checked : (inspect? s x y body).isSome

variable {s : Side}

def Frame.valid (f : Frame s) (v : PureVal) : Prop :=
  ∀ es, ∃ i, evalPureAtom (f.env.bindMany [f.x,f.y] (s.pair v (.array es)))
    ((inspect? s f.x f.y f.body).get f.checked).write.index = some (.scalar i)

def unwind (ds : List AnfFunDecl) (js : List PureJp) (fuel : Nat)
    (res : PureVal) (f : Frame s) : Option PureVal :=
  match res with
  | .ctor 0 [x,y] => evalPureExp (fuel+3) ds (f.env.bindMany [f.x,f.y] [x,y]) js f.body
  | _ => none

/-- Every finite sequence of discarded recursive returns forwards the
    selected answer. Only the index's scalar representation is required.
    In particular the proof assumes no disjointness, in-bounds condition,
    bound on the depth or equality of intermediate array values. This is
    a theorem about the unwinding trace, not about native ownership. -/
theorem unwind_project (ds : List AnfFunDecl) (js : List PureJp) (fuel : Nat)
    (v : PureVal) (fs : List (Frame s)) (es : List PureVal)
    (valid : ∀ f ∈ fs, f.valid v) :
    ∃ us, fs.foldlM (unwind ds js fuel) (.ctor 0 (s.pair v (.array es))) =
      some (.ctor 0 (s.pair v (.array us))) := by
  induction fs generalizing es with
  | nil => exact ⟨es,rfl⟩
  | cons f fs ih =>
    obtain ⟨i,idx⟩ := valid f (by simp) es
    let env := f.env.bindMany [f.x,f.y] (s.pair v (.array es))
    have d := f.distinct.symm
    have fields : env.lookup? (s.select f.y f.x) = some (.array es) ∧
        env.lookup? (s.select f.x f.y) = some v := by
      cases s <;> simp [env,Side.pair,Side.select,PureEnv.lookup?,PureEnv.bindMany,PureEnv.bind,d]
    obtain ⟨us,step⟩ := ((inspect? s f.x f.y f.body).get f.checked).project
      ds env js fuel es i v fields.1 idx fields.2
    have first : unwind ds js fuel (.ctor 0 (s.pair v (.array es))) f =
        some (.ctor 0 (s.pair v (.array us))) := by
      cases s <;> exact step
    rw [List.foldlM_cons, first]
    exact ih us (fun g hg => valid g (by simp [hg]))

private def backEdge (s : Side) (r : Nat) : AnfExp → Bool
  | .cases scr [.mk 0 false [x,y] b] none =>
    scr == r && x != y && (inspect? s x y b).isSome
  | _ => false

-- Keep all of these in place. Reject effects, open calls, joins and
-- unknown return shapes throughout the producer, even on a rare exit.
private def prefixOK : AnfRhs → Bool
  | .arrayGet .. | .arrayLen .. | .atom .. | .prim .. | .projField ..
  | .runtimeCall (.numeric _) _ => true
  | _ => false

mutual
private def extract (s : Side) (src dst arity : Nat) : AnfExp → Option (AnfExp × Bool)
  | .letVal r (.ctorBox 0 [x,y]) (.ret (.var out)) (.scannedPtr 0) => do
    guard (r == out)
    return (.ret (s.select x y),false)
  | .letVal r (.directCall f args) b (.scannedPtr 0) => do
    guard (f == src && args.length == arity && backEdge s r b)
    return (.tailCall dst args,true)
  | .letVal x rhs b rep => do
    guard (prefixOK rhs)
    let (v,hit) ← extract s src dst arity b
    return (.letVal x rhs v rep,hit)
  | .ifScalar x a b => do
    let (t,f) ← extract s src dst arity a
    let (e,g) ← extract s src dst arity b
    return (.ifScalar x t e,f || g)
  | .cases x as d => do
    let (arms,hit) ← branches s src dst arity as
    match d with
    | none => return (.cases x arms none,hit)
    | some b =>
      let (e,h) ← extract s src dst arity b
      return (.cases x arms (some e),hit || h)
  | _ => none
private def branches (s : Side) (src dst arity : Nat) :
    List AnfAlt → Option (List AnfAlt × Bool)
  | [] => some ([],false)
  | .mk tag raw xs b :: as => do
    let (e,h) ← extract s src dst arity b
    let (rest,other) ← branches s src dst arity as
    return (.mk tag raw xs e :: rest,h || other)
end

structure Plan where
  source : Nat
  worker : Nat
  side : Side
  arity : Nat
  deriving Repr, Inhabited

-- Rewrite either a single projection or a one-arm pattern match. The
-- second check matters for clients that branch immediately on the answer.
private def consumer? (p : Plan) (r : AnfVar) : AnfExp → Option (AnfVar × AnfExp)
  | .letVal x (.projField t k) b (.scannedPtr 0) => do
    guard (t == r && k == p.side.index && !expMentionsVar r b)
    return (x,b)
  | .cases t [.mk 0 false [x,y] b] none => do
    guard (t == r && x != y && !expMentionsVar r b &&
      !expMentionsVar (p.side.select y x) b)
    return (p.side.select x y,b)
  | _ => none

mutual
private def rewrite (p : Plan) : AnfExp → AnfExp × Nat
  | .letVal x rhs body rep =>
    let (b,n) := rewrite p body
    match rhs with
    | .directCall f args =>
      if f == p.source && rep == .scannedPtr 0 && args.length == p.arity then
        if let some (y,k) := consumer? p x b then
          (.letVal y (.directCall p.worker args) k,n+1)
        else (.letVal x rhs b rep,n)
      else (.letVal x rhs b rep,n)
    | _ => (.letVal x rhs b rep,n)
  | .ifScalar x a b =>
    let (u,n) := rewrite p a
    let (v,m) := rewrite p b
    (.ifScalar x u v,n+m)
  | .jp j xs a b =>
    let (u,n) := rewrite p a
    let (v,m) := rewrite p b
    (.jp j xs u v,n+m)
  | .cases x as d =>
    let (arms,n) := rewriteArms p as
    match d with
    | none => (.cases x arms none,n)
    | some b =>
      let (v,m) := rewrite p b
      (.cases x arms (some v),n+m)
  | b => (b,0)
private def rewriteArms (p : Plan) : List AnfAlt → List AnfAlt × Nat
  | [] => ([],0)
  | .mk tag raw xs b :: as =>
    let (e,n) := rewrite p b
    let (rest,m) := rewriteArms p as
    (.mk tag raw xs e :: rest,n+m)
end

structure Receipt extends Plan where
  clients : Nat
  deriving Repr, Inhabited

/-- Reuse a single projected worker at every eligible site. Never allocate
    an ordinal or change an existing worker if no client can use it.
    Check slot metadata after the syntactic filter and allow at most
    eight whole-table scans, even when every consumer escapes. -/
def analyze (m : AnfModule) : AnfModule × Array Receipt := Id.run do
  let mut ds := m.funcs
  let mut dst := ds.length
  let mut receipts := #[]
  let mut trials := 0
  for (d,i) in m.funcs.zipIdx do
    if trials ≥ 8 || dst ≥ 65535 then break
    if d.signature.result != .scannedPtr 0 then continue
    for s in [Side.first,Side.second] do
      let some (b,true) := extract s i dst d.params.length d.body | continue
      if !d.layout.isEmpty then break
      trials := trials+1
      let p : Plan := ⟨i,dst,s,d.params.length⟩
      let mut hits := 0
      let mut changed := #[]
      for c in ds do
        let (k,n) := rewrite p c.body
        hits := hits+n
        changed := changed.push (if n == 0 then c else {c with body := k})
      if hits == 0 then break
      let worker := {d with
        body := b
        name := d.name ++ "$project" ++ toString s.index
        origin := d.origin.map (·.child "project" s.index)}
      ds := changed.toList ++ [worker]
      receipts := receipts.push {p with clients := hits}
      dst := dst+1
      break
  return ({m with funcs := ds},receipts)

def run (m : AnfModule) : AnfModule := (analyze m).1

end Sinter.Perceus.ObservationProject
