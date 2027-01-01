-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNbe

/-!
# Checked continuations for demand-driven open evaluation

A neutral already records the delayed eliminations at a rigid or blocked
head. Split its snoc spine once and keep the next demand first. Work on
the residual carries the source conversion, even when staging has removed
a long constructor prefix. Reopening a task does not extend its environment.

Conditional offers are local, sufficient conversion problems. They introduce
no assumptions into the conversion relation. In particular an open variable
keeps its kernel identity, and a blocked term can mean fuel exhaustion.
-/

set_option autoImplicit false
namespace Sinter.Jit
open Frontend Term

variable {env : KEnv} {x y : KExpr}

/-- Every delayed elimination preserves conversion of its hole. -/
theorem Frame.congr (f : Frame) (h : CicDefEq env x y) :
    CicDefEq env (f.plug x) (f.plug y) := by
  cases f with
  | app => exact .app h .refl
  | proj => exact .proj h
  | cases k =>
    cases k
    · exact .app .refl h
    · exact .app (.app (.app .refl h) .refl) .refl
  | recursor | right => exact .app .refl h
  | andThen | left | append | all => exact .binary h .refl

namespace OpenNbe

abbrev Frames := List Frame

def plug (fs : Frames) (x : KExpr) : KExpr := fs.foldl (fun e f => f.plug e) x

theorem plug_append (inside outside : Frames) (x : KExpr) :
    plug (inside ++ outside) x = plug outside (plug inside x) :=
  List.foldl_append

theorem plug_congr (fs : Frames) (h : CicDefEq env x y) :
    CicDefEq env (plug fs x) (plug fs y) := by
  induction fs generalizing x y with
  | nil => exact h
  | cons f fs ih => exact ih (f.congr h)

/-- A solved conversion can be replayed under the same environment after
checking both complete operands. Shared by the frontier and the pair worker. -/
structure Solved (env : KEnv) where
  lhs : KExpr
  rhs : KExpr
  sound : CicDefEq env lhs rhs

@[inline] def Solved.replay? (p : Solved env) (x y : KExpr) :
    Option (PLift (CicDefEq env x y)) := do
  if hx : p.lhs = x then
    if hy : p.rhs = y then
      return ⟨by rw [←hx, ←hy]; exact p.sound⟩
  none

def subject (head : Head) := (Neutral.head head).read

structure Task (env : KEnv) (source : KExpr) where
  head : Head
  frames : Frames
  sound : CicDefEq env source (plug frames (subject head))

variable {source : KExpr}

private def split : (n : Neutral) → (rest : Frames) →
    CicDefEq env source (plug rest n.read) → Task env source
  | .head h, rest, eq => ⟨h,rest,eq⟩
  | .push n f, rest, eq => split n (f :: rest) eq

/-- No source expression is stored in the task's runtime fields.
    A completed concrete result needs no continuation. -/
def Result.task? (r : Result env source) : Option (Task env source) :=
  match r with
  | ⟨.inl _,_⟩ => none
  | ⟨.inr n,h⟩ => some (split n [] h)

def inspect (env : KEnv) (fuel : Nat) (source : KExpr) : Option (Task env source) :=
  (eval env fuel source).task?

def Task.residual (t : Task env source) := plug t.frames (subject t.head)

/-- Reuse a suspended computation at a new observation. Both the term
    and the context are indexed by the original environment. -/
def Task.extend (t : Task env source) (context : Frames) : Task env (plug context source) :=
  ⟨t.head, t.frames ++ context, by
    rw [plug_append]
    exact plug_congr context t.sound⟩

theorem Task.extend_residual (t : Task env source) (context : Frames) :
    (t.extend context).residual = plug context t.residual :=
  plug_append t.frames context _

/-- Accept any certified conversion of the head, including one produced
    outside the evaluator, under the same declaration table. -/
def Task.resumeWith (t : Task env source) (fuel : Nat) (replacement : KExpr)
    (h : CicDefEq env (subject t.head) replacement) : Result env source :=
  .via (.trans t.sound (plug_congr t.frames h)) (eval env fuel (plug t.frames replacement))

/-- A new budget is for residual evaluation. No equality of execution
    traces, fuel accounting or normal forms at a fixed depth is implied. -/
def Task.resume (t : Task env source) (fuel : Nat) : Result env source :=
  t.resumeWith fuel _ .refl

/-- Direct and resumed readbacks are convertible at arbitrary budgets.
    This includes the case where either readback is still neutral. -/
theorem Task.agrees (t : Task env source) (original more : Nat) :
    CicDefEq env (reifyNbe (openNbe env original source)) (reifyNbe (t.resume more).val) :=
  .trans (.symm (openNbe_defEq_sound env original source)) (t.resume more).sound

/-- One proposed answer at the selected cut. Keep the outer frames
    suspended until the proposal is proved. -/
structure Offer (env : KEnv) (source : KExpr) where
  need : KExpr
  expected : KExpr
  answer : KExpr
  outer : Frames
  justify : CicDefEq env need expected → CicDefEq env source (plug outer answer)

def Offer.activate (o : Offer env source) (fuel : Nat) (proof : CicDefEq env o.need o.expected) :
    Result env source :=
  .via (o.justify proof) (eval env fuel (plug o.outer o.answer))

/-- A miss is inconclusive. A caller may supply a different derivation. -/
def Offer.try? (o : Offer env source) (fuel : Nat) : Option (Result env source) := do
  let h ← checkDefEq env fuel o.need o.expected
  return o.activate fuel h.down

private def offer (x : KExpr) (f : Frame) (fs : Frames)
    (cut : CicDefEq env source (plug (f::fs) x))
    (expected answer : KExpr) (reduce : CicDefEq env (f.plug expected) answer) :
    Offer env source :=
  ⟨x,expected,answer,fs,fun h =>
    .trans cut (plug_congr fs (.trans (f.congr h) reduce))⟩

private def alternatives (x : KExpr) : (fs : Frames) →
    CicDefEq env source (plug fs x) → List (Offer env source)
  | .andThen y :: fs, h =>
    [offer x (.andThen y) fs h (bool false) (bool false) .andFalse,
     offer x (.andThen y) fs h (bool true) y .andTrue]
  | .cases .recBool u m f t :: fs, h =>
    [offer x (.cases .recBool u m f t) fs h (bool false) f .recFalse,
     offer x (.cases .recBool u m f t) fs h (bool true) t .recTrue]
  | .cases .casesBool u m f t :: fs, h =>
    [offer x (.cases .casesBool u m f t) fs h (bool false) f (.trans .unfoldCases .recFalse),
     offer x (.cases .casesBool u m f t) fs h (bool true) t (.trans .unfoldCases .recTrue)]
  | .all u a p :: fs, h =>
    [offer x (.all u a p) fs h (nil u a) (bool true) .allNil]
  | .append u a ys :: fs, h =>
    [offer x (.append u a ys) fs h (nil u a) ys .appendNil]
  | .right .add a :: fs, h =>
    [offer x (.right .add a) fs h (nat 0) a .addZero]
  | _, _ => []

/-- Ask about a larger subterm by passing over inner eliminations.
    In particular, a guard can be observed without solving its operands.
    Keep the certificate outside the loop over frames. The hot cut at
    zero needs neither a split nor an application of the inner context. -/
def Task.offers (t : Task env source) (skip : Nat := 0) : List (Offer env source) :=
  if skip == 0 then alternatives (subject t.head) t.frames t.sound
  else
    let inner := t.frames.take skip
    let outer := t.frames.drop skip
    alternatives (plug inner (subject t.head)) outer (by
      rw [← plug_append, List.take_append_drop]
      exact t.sound)

end OpenNbe
end Sinter.Jit
