/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoopCode

/-! Check the pure loop independently of the ownership pass and the
machine. Its join reinstalls a captured environment, while the RC
backedge consumes the old owners before transferring the new values. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Lowering.ScalarFlow.Loop
open Ir Perceus Perceus.RcSound Generate

namespace Reference

/-- Captured arguments retain their entry values across every trip.
The first two indices in the symbolic environment are loop parameters. -/
def captured (j : Join) : Env := [(j.second,.arg 3),(j.first,.arg 2)]

def saved (j : Join) (xs : AbiWords) := Pure.environment xs (captured j)

def label (j : Join) (xs : AbiWords) : PureJp :=
  ⟨j.id,j.params,saved j xs,j.body⟩

def outer (j : Join) (xs : AbiWords) : List PureJp :=
  j.outer.toList.map fun d => ⟨d.jpId,d.params,saved j xs,d.jpBody⟩

def Head (ds : List AnfFunDecl) (j : Join) (xs : AbiWords) (x y v : UInt64) :=
  ∃ k, evalPureExp (k+1) ds ((saved j xs).bindMany j.params [.scalar x,.scalar y])
    (label j xs :: outer j xs) j.body = some (.scalar v)

def Post (ds : List AnfFunDecl) (j : Join) (xs : AbiWords) (v : UInt64) : Exit → Prop
  | .done t => t = v
  | .again x y => Head ds j xs x y v

abbrev Body (j : Join) (e : Env) (b : AnfExp) :=
  {shape : Shape // ∀ xs ds v, Post ds j xs v (shape.eval xs) →
    ∃ k, evalPureExp (k+1) ds (Pure.environment xs e) (label j xs :: outer j xs) b = some (.scalar v)}

abbrev Build (j : Join) := (e : Env) → (b : AnfExp) → Option (Body j e b)

def terminal : Generate.Shape → Shape
  | .ret t => .ret t
  | .test a l r => .test a (terminal l) (terminal r)

theorem terminal_eval (t : Generate.Shape) (xs : AbiWords) :
    (terminal t).eval xs = .done (t.eval xs) := by
  induction t with
  | ret => rfl
  | test a l r hl hr =>
    simp only [terminal,Shape.eval,Generate.Shape.eval,hl,hr]
    split <;> rfl

def step {j : Join} (fuel : Nat) (more : Build j) : Build j
  | e,.ret a => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    return ⟨.ret t,fun xs ds v endAt => by
      have eq : t.eval xs = v := endAt
      subst v
      exact ⟨0,Pure.read_eval h xs⟩⟩
  | e,.letVal dst (.atom a) body _ => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    let ⟨out,next⟩ ← more ((dst,t)::e) body
    return ⟨out,by
      intro xs ds v last
      obtain ⟨k,run⟩ := next xs ds v last
      refine ⟨k+1,?_⟩
      rw [evalPureExp,evalPureRhs,Pure.read_eval h]
      exact run⟩
  | e,.letVal dst (.prim op a b) body _ => do
    let ⟨x,l⟩ ← obtainSome (atom e a)
    let ⟨y,r⟩ ← obtainSome (atom e b)
    let ⟨out,next⟩ ← more ((dst,.bin op x y)::e) body
    return ⟨out,by
      intro xs ds v last
      obtain ⟨k,run⟩ := next xs ds v last
      refine ⟨k+1,?_⟩
      rw [evalPureExp,evalPureRhs,Pure.read_eval l,Pure.read_eval r]
      exact run⟩
  | e,.ifScalar a y n => do
    let ⟨t,h⟩ ← obtainSome (atom e a)
    let ⟨yes,hy⟩ ← more e y
    let ⟨no,hn⟩ ← more e n
    return ⟨.test t yes no,by
      intro xs ds v last
      rw [Shape.eval] at last
      by_cases zero : t.eval xs = 0
      · rw [ite_eq_left zero] at last
        obtain ⟨k,run⟩ := hn xs ds v last
        refine ⟨k+1,?_⟩
        rw [evalPureExp,Pure.read_eval h]
        simpa [zero] using run
      · rw [ite_eq_right zero] at last
        obtain ⟨k,run⟩ := hy xs ds v last
        refine ⟨k+1,?_⟩
        rw [evalPureExp,Pure.read_eval h]
        simpa [zero] using run⟩
  | e,.jmp id as => do
    if hit : j.id = id then
      let some ⟨[a,b],got⟩ := Pure.arguments e as | none
      return ⟨.back a b,by
        intro xs ds v last
        subst id
        obtain ⟨k,run⟩ := last
        refine ⟨k+1,?_⟩
        rw [evalPureExp,got,List.find?_cons]
        simp only [label,beq_self_eq_true,↓reduceIte]
        exact run⟩
    else
      let js := j.stack.map fun t => Pure.Join.mk t.jpId t.params (captured j) t.jpBody
      let ⟨out,proof⟩ ← Pure.build fuel e js (.jmp id as)
      return ⟨terminal out,by
        intro xs ds v last
        rw [terminal_eval] at last
        have eq : out.eval xs = v := last
        subst v
        have full := proof xs ds
        simp only [js,Join.stack,List.map_cons,List.map_map,Function.comp_def,Pure.Join.eval] at full
        exact full⟩
  | _,_ => none

def build (j : Join) : Nat → Build j
  | 0 => fun _ _ => none
  | k+1 => step k (build j k)

theorem iterate {j : Join} {flow : Flow}
    (proof : Body j (bind (captured j) j.params [.arg 0,.arg 1]) j.body)
    (eq : proof.val = flow.shape) (ds : List AnfFunDecl) (a b : UInt64)
    {x y v} (run : Runs flow x y v) : Head ds j [x,y,a,b] x y v := by
  induction run with
  | @done x y v hit =>
    have out := proof.property [x,y,a,b] ds v (by rw [eq,(hit.2.2 [a,b]).2]; rfl)
    rw [Pure.bind_eval] at out
    exact out
  | @step x y u t v hit _ ih =>
    have out := proof.property [x,y,a,b] ds v (by rw [eq,(hit.2.2 [a,b]).2]; exact ih)
    rw [Pure.bind_eval] at out
    exact out

def certify (fuel : Nat) (p : AnfModule) (flow : Flow) :
    Option { _ok : Unit // ∀ x y v, Runs flow x y v →
      ∃ k, evalPureModule k p [.scalar x,.scalar y] = some (.scalar v)} := do
  let ⟨d,get⟩ ← obtainSome p.funcs[p.entryFunc]?
  let ⟨j,params,body⟩ ← inspect d
  let proof ← build j fuel (bind (captured j) j.params [.arg 0,.arg 1]) j.body
  if same : proof.val = flow.shape then
    return ⟨(),by
      intro x y v run
      obtain ⟨k,first⟩ := iterate proof same p.funcs x y run
      let input : PureEnv := [(j.second,.scalar y),(j.first,.scalar x)]
      have args : evalPureAtoms input [.var j.first,.var j.second] =
          some [.scalar x,.scalar y] := by
        simp [input,evalPureAtoms,evalPureAtom,PureEnv.lookup?,Ne.symm j.distinct]
      have inside : evalPureExp (k+3) p.funcs input (outer j [x,y,x,y]) j.enter =
          some (.scalar v) := by
        rw [Join.enter,evalPureExp,evalPureExp,List.find?_cons,args]
        simp only [beq_self_eq_true,↓reduceIte]
        exact first
      unfold Join.enter at inside
      simp only [evalPureModule,get,params,body,Join.formals,List.length_cons,List.length_nil,
        beq_self_eq_true,↓reduceIte,Join.start]
      unfold outer at inside
      cases h : j.outer <;> rw [h] at inside
      · exact ⟨k+3,inside⟩
      · exact ⟨k+4,inside⟩⟩
  else none

end Reference

/-- Analyze the real linked row, independently match the pure recurrence,
and verify the full user suffix. The residual Runs predicate contains
only the generated word expressions and their arithmetic bounds. -/
def derive (fuel : Nat) (p : AnfModule) :
    Option {flow : Flow // ∀ x y v, Runs flow x y v →
      Entry (perceusCompileModule p) [x,y] v ∧ Verified p [x,y] v} := do
  if wf : scope p = true then
    let rc := perceusCompileModule p
    if valid : Runtime.checkSuffix Runtime.runtimeFuncs.size (linked rc) = true then
      let ⟨flow,entry⟩ ← generate fuel rc
      let ⟨_,source⟩ ← Reference.certify fuel p flow
      return ⟨flow,fun x y v run => ⟨entry x y v run,(entry x y v run).verified (scope_ok wf)
        (by rw [image,linked_wf_suffix]; exact valid) (source x y v run)⟩⟩
    else none
  else none

def verify (fuel : Nat) (p : AnfModule) :
    Option {flow : Flow // ∀ x y v, Runs flow x y v → Verified p [x,y] v} := do
  let ⟨flow,proof⟩ ← derive fuel p
  return ⟨flow,fun x y v run => (proof x y v run).2⟩

theorem verify_sound {fuel p flow x y v}
    (checked : (verify fuel p).map Subtype.val = some flow)
    (run : Runs flow x y v) : Verified p [x,y] v := by
  obtain ⟨⟨_,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp checked
  exact proof _ _ _ run

end Sinter.Assurance.Lowering.ScalarFlow.Loop
