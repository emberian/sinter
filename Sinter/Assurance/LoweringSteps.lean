/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LinkedOwnership

/-! Unfold a successful RC execution into local obligations at actual
control transfers. The stack explicitly describes both ordinary returns
and the release of borrowed PAP arguments before over-application.
Administrative RC edges can consume zero SSA instructions. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

theorem Walk.append {α : Type} {R : α → α → Prop} {x y z : α}
    (a : Walk R x y) (b : Walk R y z) : Walk R x z := by
  induction a with
  | refl => exact b
  | step edge _ ih => exact .step edge (ih b)

/-- Local rules for the source range obligation. Only reachable
continuations need a proof, even if the source has many branches. -/
theorem Along.step {ds p} {P : Point → Prop} (here : P p)
    (more : ∀ q, Edge ds p q → Along ds q P) : Along ds p P := by
  intro q path
  cases path with
  | refl => exact here
  | step edge tail => exact more _ edge q tail

theorem InRange.step {ds p} (here : Point.inRange p)
    (more : ∀ q, Edge ds p q → InRange ds q) : InRange ds p :=
  Along.step here more

theorem FitsAtom.literal {e : RcEnv} {x : UInt64} (hx : Taggable x) :
    FitsAtom e (.scalar x) := by
  intro y read
  change Except.ok (RcVal.scalar x) = Except.ok (RcVal.scalar y) at read
  cases read
  exact hx

theorem Along.ret {ds h e js a} (fit : FitsAtom e a) :
    Along ds (.exp h e js (.ret a) []) Point.representable := by
  refine Along.step fit ?_
  intro _ edge
  cases edge
  refine Along.step (by trivial) ?_
  intro _ edge
  cases edge

theorem Along.drop {ds h e js x b}
    (cont : ∀ g rest, Along ds (.exp g rest js b []) Point.representable) :
    Along ds (.exp h e js (.drop x b) []) Point.representable := by
  refine Along.step (by trivial) ?_
  intro _ edge
  cases edge
  exact cont _ _

/-- Keep the actual bound value when crossing a literal binding. Its
width matters again at every subsequent read, even in another block. -/
theorem Along.bindLiteral {ds h e js v x b rep}
    (fit : SlotRep.wide rep = false → Taggable x)
    (cont : Along ds (.exp h (e.bindOwned v (.scalar x)) js b []) Point.representable) :
    Along ds (.exp h e js (.letVal v (.atom (.scalar x)) b rep) []) Point.representable := by
  refine Along.step (fun narrow => FitsAtom.literal (fit narrow)) ?_
  intro _ edge
  cases edge with
  | @rhs k _ _ _ _ _ _ _ _ _ _ _ _ eval =>
    cases k with
    | zero => contradiction
    | succ k =>
      change Except.ok (RcVal.scalar x,h,e) = Except.ok _ at eval
      cases eval
      exact cont
  | invoke form => rcases form with h | ⟨_,h⟩ <;> contradiction

theorem InRange.ret {ds h e js a} : InRange ds (.exp h e js (.ret a) []) := by
  refine step (by trivial) ?_
  intro q edge
  cases edge
  refine step (by trivial) ?_
  intro _ edge
  cases edge

theorem InRange.drop {ds h e js x b}
    (cont : ∀ g rest, InRange ds (.exp g rest js b [])) :
    InRange ds (.exp h e js (.drop x b) []) := by
  refine step (by trivial) ?_
  intro _ edge
  cases edge
  exact cont _ _

theorem InRange.bind {ds h e js x rhs b rep}
    (localOp : localRhs rhs = true)
    (here : Point.inRange (.exp h e js (.letVal x rhs b rep) []))
    (cont : ∀ g rest, InRange ds (.exp g rest js b [])) :
    InRange ds (.exp h e js (.letVal x rhs b rep) []) := by
  apply step here
  intro _ edge
  cases edge with
  | rhs => exact cont _ _
  | call => contradiction
  | invoke form _ _ => rcases form with rfl | ⟨_,rfl⟩ <;> contradiction

private theorem seq {α β : Type} {a : Except RcFault α} {f : α → Except RcFault β} {y}
    (ok : (a >>= f) = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,ok⟩

def ExpPath (ds : List AnfFunDecl) (k : Nat) : Prop :=
  ∀ {h e js b v g}, evalRcExp k ds h e js b = .ok (v,g) → ∀ s,
    Walk (Edge ds) (.exp h e js b s) (.done g v s)

def RhsPath (ds : List AnfFunDecl) (k : Nat) : Prop :=
  ∀ {h e r v g rest}, evalRcRhs k ds h e r = .ok (v,g,rest) → ∀ js x b rep s,
    Walk (Edge ds) (.exp h e js (.letVal x r b rep) s)
      (.exp g (bindResult rest x v r) js b s)

def ApplyPath (ds : List AnfFunDecl) (k : Nat) : Prop :=
  ∀ {h f args v g}, evalRcApply k ds h f args = .ok (v,g) → ∀ s,
    Walk (Edge ds) (.ap h f args s) (.done g v s)

variable {ds : List AnfFunDecl} {k : Nat}

private theorem let_eq (h e js x r b rep) :
    evalRcExp (k+1) ds h e js (.letVal x r b rep) =
      (evalRcRhs k ds h e r >>= fun (v,g,rest) =>
        evalRcExp k ds g (bindResult rest x v r) js b) := by
  cases r <;> rfl

set_option maxHeartbeats 1400000 in
private theorem exp_step (exp : ExpPath ds k) (rhs : RhsPath ds k) : ExpPath ds (k+1) := by
  intro h e js b v g ok s
  cases b with
  | ret a =>
    rw [evalRcExp] at ok
    obtain ⟨⟨_,_⟩,read,eq⟩ := seq ok
    cases eq
    exact .step (.ret read) .refl
  | letVal x r b rep =>
    rw [let_eq] at ok
    obtain ⟨⟨u,mid,rest⟩,head,tail⟩ := seq ok
    exact (rhs head js x b rep s).append (exp tail s)
  | dup x b =>
    rw [evalRcExp] at ok
    split at ok <;> try contradiction
    rename_i u peek
    obtain ⟨_,inc,tail⟩ := seq ok
    exact .step (.dup peek inc) (exp tail s)
  | drop x b =>
    rw [evalRcExp] at ok
    obtain ⟨⟨_,_⟩,take,ok⟩ := seq ok
    obtain ⟨_,dec,tail⟩ := seq ok
    exact .step (.drop take dec) (exp tail s)
  | dropReuse x b =>
    rw [evalRcExp] at ok
    obtain ⟨⟨_,_⟩,take,ok⟩ := seq ok
    obtain ⟨_,free,tail⟩ := seq ok
    exact .step (.cancel take free) (exp tail s)
  | reset x y n xs b =>
    rw [evalRcExp] at ok
    split at ok <;> try contradiction
    rename_i size
    obtain ⟨⟨_,_⟩,take,ok⟩ := seq ok
    obtain ⟨⟨_,_,_⟩,cell,tail⟩ := seq ok
    exact .step (.reset (by simpa using size) take cell) (exp tail s)
  | ifScalar a t f =>
    rw [evalRcExp] at ok
    obtain ⟨u,read,tail⟩ := seq ok
    cases u with
    | ptr => contradiction
    | scalar => exact .step (.branch read) (exp tail s)
  | jp j xs target b =>
    rw [evalRcExp] at ok
    exact .step .join (exp ok s)
  | jmp j args =>
    rw [evalRcExp] at ok
    split at ok <;> try contradiction
    rename_i jp find
    split at ok <;> try contradiction
    rename_i size
    obtain ⟨⟨_,_⟩,take,tail⟩ := seq ok
    exact .step (.jump find (by simpa using size) take) (exp tail s)
  | tailCall i args =>
    rw [evalRcExp] at ok
    split at ok <;> try contradiction
    rename_i d find
    obtain ⟨⟨_,_⟩,take,tail⟩ := seq ok
    exact .step (.tail find take) (exp tail s)
  | cases x alts d =>
    rw [evalRcExp.eq_def] at ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i u read
    obtain ⟨choice,pick,tail⟩ := seq ok
    cases choice with
    | none =>
      cases d with
      | none => contradiction
      | some => exact .step (.miss read pick) (exp tail s)
    | some pair =>
      obtain ⟨xs,b⟩ := pair
      cases xs with
      | nil => exact .step (.arm read pick) (exp tail s)
      | cons x xs =>
        cases u with
        | scalar => contradiction
        | ptr a =>
          cases cell : h.getCell a with
          | free | reuseHole => simp [cell] at tail
          | live n obj =>
            cases obj with
            | array | pap => simp [cell] at tail
            | ctor =>
              simp only [cell] at tail
              exact .step (.project read pick cell) (exp tail s)

set_option maxHeartbeats 1200000 in
private theorem rhs_step (exp : ExpPath ds k) (app : ApplyPath ds k) : RhsPath ds (k+1) := by
  intro h e r v g rest ok js x b rep s
  cases r <;> try exact .step (.rhs rfl ok) .refl
  case directCall i args =>
    rw [evalRcRhs] at ok
    split at ok <;> try contradiction
    rename_i d find
    obtain ⟨⟨_,_⟩,take,ok⟩ := seq ok
    obtain ⟨⟨_,_⟩,body,eq⟩ := seq ok
    cases eq
    refine .step (.call find take) ?_
    exact (exp body _).append (.step .resume .refl)
  all_goals
    rw [evalRcRhs] at ok
    obtain ⟨⟨_,_⟩,fn,ok⟩ := seq ok
    obtain ⟨⟨_,_⟩,take,ok⟩ := seq ok
    obtain ⟨⟨_,_⟩,invoke,eq⟩ := seq ok
    cases eq
    refine .step (.invoke (by first | exact .inl rfl | exact .inr ⟨_,rfl⟩) fn take) ?_
    exact (app invoke _).append (.step .resume .refl)

set_option maxHeartbeats 1000000 in
private theorem apply_step (exp : ExpPath ds k) (app : ApplyPath ds k) : ApplyPath ds (k+1) := by
  intro h f args v g ok s
  cases f with
  | scalar => contradiction
  | ptr a =>
    have ev := ok
    rw [evalRcApply] at ok
    split at ok <;> try contradiction
    rename_i rc i n cap cell
    split at ok <;> try contradiction
    rename_i live
    dsimp only at ok
    split at ok
    · rename_i under
      exact .step (.partialApp cell under ev) .refl
    rename_i full
    split at ok <;> try contradiction
    rename_i d find
    split at ok <;> try contradiction
    rename_i arity
    split at ok
    case' isTrue =>
      rename_i unique
      obtain ⟨⟨vs,mid⟩,eq,ok⟩ := seq ok
      have transfer : openPap h a rc i n cap args = .ok (vs,mid) := by
        rw [openPap,ite_eq_left unique]; exact eq
      revert ok
    case' isFalse =>
      rename_i shared
      obtain ⟨dup,inc,ok⟩ := seq ok
      obtain ⟨⟨vs,mid⟩,eq,ok⟩ := seq ok
      have transfer : openPap h a rc i n cap args = .ok (vs,mid) := by
        rw [openPap,ite_eq_right shared,inc]; exact eq
      revert ok
    all_goals
      intro ok
      obtain ⟨⟨u,after⟩,body,ok⟩ := seq ok
      obtain ⟨clean,drop,tail⟩ := seq ok
      refine .step (.saturate cell (by simpa using live) (Nat.le_of_not_lt full)
        find (by simpa using arity) transfer) ?_
      refine (exp body _).append (.step (.cleanup drop) ?_)
      split at tail
      · rename_i empty
        cases tail
        rw [ite_eq_left empty]
        exact .refl
      · rename_i more
        rw [ite_eq_right more]
        exact app tail s

/-- Mutual induction on the interpreter's *source* fuel. No termination
or acyclicity assumption on the call graph or join targets is needed. -/
theorem decompose (ds : List AnfFunDecl) (k : Nat) :
    ExpPath ds k ∧ RhsPath ds k ∧ ApplyPath ds k := by
  induction k with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro _ _ _ _ _ _ h; contradiction
    · intro _ _ _ _ _ _ h; contradiction
    · intro _ _ _ _ _ h; contradiction
  | succ k ih =>
    exact ⟨exp_step ih.1 ih.2.1,rhs_step ih.1 ih.2.2,apply_step ih.1 ih.2.2⟩

theorem module_path {p : AnfModule} {xs v g} (run : evalRcModule k p xs = .ok (v,g)) :
    ∃ d, p.funcs[p.entryFunc]? = some d ∧ d.params.length = xs.length ∧
      Walk (Edge p.funcs) (initial p xs d) (.done g v []) := by
  unfold evalRcModule at run
  split at run <;> try contradiction
  rename_i d find
  split at run <;> try contradiction
  rename_i len
  exact ⟨d,find,beq_iff_eq.mp len,(decompose p.funcs k).1 run []⟩

inductive Tick (m : SinterModule) : StepOutcome → StepOutcome → Prop where
  | step {s t} : stepState m s = some t → Tick m (.next s) t

abbrev Segment (m : SinterModule) := Walk (Tick m)

variable {m : SinterModule}

/-- Extract the actual number of SSA steps, independently of the source
fuel. A terminal observation is absorbing even with additional fuel. -/
theorem Segment.run {o : StepOutcome} {r : Result} {vs log}
    (seg : Segment m o (r.outcome vs log)) :
    ∃ n, ∀ more, match o with
      | .next s => runSteps (n+more) m s = some (r.outcome vs log)
      | other => other = r.outcome vs log := by
  generalize eq : r.outcome vs log = last at seg
  induction seg with
  | refl => cases eq; cases r <;> exact ⟨0,fun _ => rfl⟩
  | @step x t z tick _ ih =>
    cases tick with
    | step ev =>
      rename_i s
      obtain ⟨n,h⟩ := ih eq
      refine ⟨n+1,fun more => ?_⟩
      change runSteps (n+1+more) m s = _
      rw [Nat.succ_add,runSteps,ev]
      specialize h more
      cases t
      · exact h
      · exact congrArg some h
      · exact congrArg some h

/-- The invariant is at cuts, so one instruction sequence may implement
several RC actions. A terminal allocation failure can match the remaining
RC computation by zero steps. The postcondition can constrain both the
returned word and the physical heap. -/
abbrev Invariant := Point → StepOutcome → Prop
abbrev Post := RcVal → RcHeap → Result → Arenas → Prop

structure Simulation (ds : List AnfFunDecl) (m : SinterModule) (I : Invariant) (post : Post) : Prop where
  advance : ∀ {p q s}, I p s → Edge ds p q → ∃ t, Segment m s t ∧ I q t
  finish : ∀ {h v s}, I (.done h v []) s → ∃ r vs log, s = Result.outcome vs log r ∧ post v h r vs

variable {I : Invariant} {post : Post}

theorem Simulation.walk (sim : Simulation ds m I post) {p q s} (trace : Walk (Edge ds) p q)
    (atP : I p s) : ∃ t, Segment m s t ∧ I q t := by
  induction trace generalizing s with
  | refl => exact ⟨_,.refl,atP⟩
  | step edge _ ih =>
    obtain ⟨_,first,next⟩ := sim.advance atP edge
    obtain ⟨t,tail,done⟩ := ih next
    exact ⟨t,first.append tail,done⟩

def Entry (p : AnfModule) (xs : List PureVal) (m : SinterModule) (args : AbiWords)
    (w : World) (I : Invariant) : Prop :=
  ∀ d, p.funcs[p.entryFunc]? = some d → d.params.length = xs.length →
    ∃ s, start (CompositionalLink.closedEnv m) m.entryFunc args #[] w.views = some s ∧
      I (initial p xs d) (.next s)

/-- Forward simulation from the production RC interpreter to the actual
SSA module. The only execution premises about SSA are local steps and the
argument bind at entry. -/
theorem Simulation.lower {p : AnfModule} {xs v g args w}
    (sim : Simulation p.funcs m I post) (enter : Entry p xs m args w I)
    (run : evalRcModule k p xs = .ok (v,g)) :
    ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec m ∧ post v g r.result r.final ∧
      ∀ more, evalModule (r.fuel + more) m args w.views = some (r.result.outcome r.final r.log) := by
  obtain ⟨d,find,len,trace⟩ := module_path run
  obtain ⟨s,init,atP⟩ := enter d find len
  obtain ⟨o,path,done⟩ := sim.walk trace atP
  obtain ⟨r,vs,log,rfl,out⟩ := sim.finish done
  obtain ⟨n,ev⟩ := Segment.run path
  refine ⟨⟨args,w,n,vs,log,r⟩,rfl,rfl,?_,out,fun more => ?_⟩
  · exact (Run.entered init n).trans (ev 0)
  · exact (Run.entered init (n+more)).trans (ev more)

def running : Point → Bool
  | .done _ _ [] => false
  | _ => true

/-- Group several RC edges between cuts, for example a fused scalar
prefix or the setup and teardown of a call. The target still has to
follow the actual instruction stream on every segment. -/
inductive Between (ds : List AnfFunDecl) (m : SinterModule) (base : Invariant) : Invariant where
  | cut {p o} : base p o → Between ds m base p o
  | before {p o t} : running p = true → Segment m o t →
      (∀ q, Edge ds p q → Between ds m base q t) → Between ds m base p o

theorem Between.simulation {base : Invariant}
    (step : ∀ {p q o}, base p o → Edge ds p q → ∃ t, Segment m o t ∧ Between ds m base q t)
    (done : ∀ {h v o}, base (.done h v []) o → ∃ r vs log,
      o = Result.outcome vs log r ∧ post v h r vs) :
    Simulation ds m (Between ds m base) post where
  advance := by
    intro p q o inv edge
    cases inv with
    | cut atBase => exact step atBase edge
    | before _ seg next => exact ⟨_,seg,next q edge⟩
  finish := by
    intro h v o inv
    cases inv with
    | cut atBase => exact done atBase
    | before live => contradiction

namespace Between
variable {h : RcHeap} {e rest : RcEnv} {js : List RcJp} {stack : List Saved} {b : AnfExp}
  {s t : StepOutcome} {d : AnfFunDecl} {args : List AnfAtom} {i x : Nat} {v : RcVal}

theorem ret {a} (read : e.consumeAtom a = .ok (v,rest))
    (seg : Segment m s t) (next : Between ds m I (.done h v stack) t) :
    Between ds m I (.exp h e js (.ret a) stack) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge with
  | ret pick => rw [read] at pick; cases pick; exact next

theorem dropScalar {w : UInt64} (take : e.consumeOwned x = .ok (.scalar w,rest))
    (next : Between ds m I (.exp h rest js b stack) s) :
    Between ds m I (.exp h e js (.drop x b) stack) s := by
  refine .before rfl .refl ?_
  intro q edge
  cases edge with
  | drop read dec =>
    rw [take] at read
    cases read
    rw [RcHeap.dropVal] at dec
    cases dec
    exact next

theorem tail {callee : RcEnv} (find : ds[i]? = some d)
    (take : prepareCallArgs e d.params args = .ok (callee,rest))
    (seg : Segment m s t) (next : Between ds m I (.exp h callee [] d.body stack) t) :
    Between ds m I (.exp h e js (.tailCall i args) stack) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge with
  | tail decl actual =>
    rw [find] at decl
    cases decl
    rw [take] at actual
    cases actual
    exact next

theorem call {callee : RcEnv} {rep : SlotRep} (find : ds[i]? = some d)
    (take : prepareCallArgs e d.params args = .ok (callee,rest))
    (seg : Segment m s t)
    (next : Between ds m I (.exp h callee [] d.body (.caller x rest js b::stack)) t) :
    Between ds m I (.exp h e js (.letVal x (.directCall i args) b rep) stack) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge with
  | rhs leaf => contradiction
  | invoke form => rcases form with h | ⟨_,h⟩ <;> contradiction
  | call decl actual =>
    rw [find] at decl
    cases decl
    rw [take] at actual
    cases actual
    exact next

theorem resume (seg : Segment m s t)
    (next : Between ds m I (.exp h (e.bindOwned x v) js b stack) t) :
    Between ds m I (.done h v (.caller x e js b::stack)) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge
  exact next

theorem jump {jp : RcJp} {vs : List RcVal}
    (find : js.find? (fun p => p.jpId == i) = some jp)
    (take : e.consumeAtoms args = .ok (vs,rest))
    (seg : Segment m s t)
    (next : Between ds m I (.exp h (rest.bindOwnedMany jp.params vs) js jp.jpBody stack) t) :
    Between ds m I (.exp h e js (.jmp i args) stack) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge with
  | jump target _ actual =>
    rw [find] at target
    cases target
    rw [take] at actual
    cases actual
    exact next

theorem primitive {op a c l r rep}
    (left : e.peekAtom a = .ok (.scalar l)) (right : e.peekAtom c = .ok (.scalar r))
    (seg : Segment m s t)
    (next : Between ds m I (.exp h (e.bindOwned x (.scalar (evalAnfPrim op l r))) js b stack) t) :
    Between ds m I (.exp h e js (.letVal x (.prim op a c) b rep) stack) s := by
  refine .before rfl seg ?_
  intro q edge
  cases edge with
  | invoke form => rcases form with h | ⟨_,h⟩ <;> contradiction
  | rhs _ ev =>
    rw [evalRcRhs.eq_def] at ev
    split at ev <;> try contradiction
    simp only [left,right] at ev
    cases ev
    exact next

end Between
end Sinter.Assurance.Lowering
