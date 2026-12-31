/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarVerify

/-! A loop transition ends at a return or a jump back to the header.
Symbolic parameters 0 and 1 are the loop variables. The other inputs
are unconstrained, including every live machine register at the backedge. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Sinter.Assurance.Lowering.ScalarFlow.Loop
open Ir Perceus Perceus.RcSound Generate

inductive Exit where
  | done (value : UInt64)
  | again (x y : UInt64)
  deriving Repr, DecidableEq

inductive Shape where
  | ret (t : Term)
  | back (x y : Term)
  | test (a : Term) (yes no : Shape)
  deriving Repr, DecidableEq

def Shape.eval (xs : AbiWords) : Shape → Exit
  | .ret t => .done (t.eval xs)
  | .back x y => .again (x.eval xs) (y.eval xs)
  | .test a y n => if a.eval xs = 0 then n.eval xs else y.eval xs

/-- Keep the range tests in execution order. A decrement on the loop
body need not be safe on the zero exit. -/
inductive Flow where
  | ret (t : Term)
  | back (x y : Term)
  | test (a : Term) (yes no : Flow)
  | need (t : Term) (tail : Flow)
  deriving Repr, DecidableEq

def Flow.shape : Flow → Shape
  | .ret t => .ret t
  | .back x y => .back x y
  | .test a yes no => .test a yes.shape no.shape
  | .need _ tail => tail.shape

def Flow.valid (xs : AbiWords) : Flow → Prop
  | .ret t => (t.eval xs).toNat < 2^63
  | .back x y => (x.eval xs).toNat < 2^63 ∧ (y.eval xs).toNat < 2^63
  | .test a y n => (a.eval xs).toNat < 2^63 ∧
      (if a.eval xs = 0 then n.valid xs else y.valid xs)
  | .need t b => (t.eval xs).toNat < 2^63 ∧ b.valid xs

def Flow.atStep (flow : Flow) (x y : UInt64) (result : Exit) :=
  x.toNat < 2^63 ∧ y.toNat < 2^63 ∧
  ∀ rest : AbiWords, flow.valid (x::y::rest) ∧ flow.shape.eval (x::y::rest) = result

/-- The entire residual obligation is a recurrence on word expressions.
It has no RC evaluation, SSA execution or caller-supplied machine fuel. -/
inductive Runs (flow : Flow) : UInt64 → UInt64 → UInt64 → Prop where
  | done {x y v} : flow.atStep x y (.done v) → Runs flow x y v
  | step {x y a b v} : flow.atStep x y (.again a b) → Runs flow a b v → Runs flow x y v

theorem Runs.small {flow x y v} (run : Runs flow x y v) :
    x.toNat < 2^63 ∧ y.toNat < 2^63 := by
  cases run with
  | done hit | step hit => exact ⟨hit.1,hit.2.1⟩

structure Join where
  id : Nat
  a : Nat
  b : Nat
  body : AnfExp
  first : Nat
  second : Nat
  distinct : first ≠ second
  outer : Option RcJp

def Join.formals (j : Join) := [(j.first,BorrowMode.owned),(j.second,BorrowMode.owned)]
def Join.params (j : Join) := [j.a,j.b]
def Join.rc (j : Join) : RcJp := ⟨j.id,j.params,j.body⟩
def Join.stack (j : Join) := j.rc :: j.outer.toList
def Join.enter (j : Join) := AnfExp.jp j.id j.params j.body
  (.jmp j.id [.var j.first,.var j.second])
def Join.start (j : Join) := match j.outer with
  | none => j.enter
  | some t => AnfExp.jp t.jpId t.params t.jpBody j.enter

/-- Specialization may wrap the loop in a return continuation and
freshen every binder. Read those names from the production declaration. -/
def inspect : (d : AnfFunDecl) →
    Option {j : Join // d.params = j.formals ∧ d.body = j.start}
  | ⟨_,[(x,.owned),(y,.owned)],.jp i [a,b] body (.jmp k [.var u,.var v]),_,_,_⟩ =>
    if h : x ≠ y ∧ k = i ∧ u = x ∧ v = y then
      some ⟨⟨i,a,b,body,x,y,h.1,none⟩,rfl,by simp only [h.2.1,h.2.2.1,h.2.2.2]; rfl⟩
    else none
  | ⟨_,[(x,.owned),(y,.owned)],.jp t ps out (.jp i [a,b] body (.jmp k [.var u,.var v])),_,_,_⟩ =>
    if h : x ≠ y ∧ k = i ∧ u = x ∧ v = y then
      some ⟨⟨i,a,b,body,x,y,h.1,some ⟨t,ps,out⟩⟩,rfl,by simp only [h.2.1,h.2.2.1,h.2.2.2]; rfl⟩
    else none
  | _ => none

structure Header (f : SinterFunc) where
  dest : UInt16
  block : SinterBlock
  regs : List VReg
  hit : f.blocks[dest.toNat]? = some block
  formals : f.getArgs block.paramsOff block.paramsCnt = some regs

variable {f : SinterFunc}

def Header.cursor (h : Header f) (x y : UInt64) (rs : Array UInt64) : Cursor :=
  ⟨h.dest,h.block.startOp,bindParams rs h.regs [tagScalar x,tagScalar y]⟩

def locals (j : Join) (x y : UInt64) : RcEnv :=
  ({} : RcEnv).bindOwnedMany j.params [.scalar x,.scalar y]

def AtHeader (h : Header f) (j : Join) (x y v : UInt64) :=
  ∀ rs : Array UInt64, rs.size = f.numRegs.toNat →
    Plan f v (locals j x y) j.stack j.body (h.cursor x y rs)

def Post (h : Header f) (j : Join) (v : UInt64) : Exit → Prop
  | .done n => n = v
  | .again x y => AtHeader h j x y v

/-- Entry into the loop overwrites formals. Unlike a function entry,
every other register already has the value left by the previous trip. -/
def scratch (n : Nat) : Bank := ((List.range n).map fun i => Term.arg (i+2)).toArray

theorem scratch_eval (rs : Array UInt64) (x y : UInt64) :
    bank (x::y::rs.toList) (scratch rs.size) = rs := by
  apply Array.ext
  · simp [bank,scratch]
  intro i hi hj
  simp [bank,scratch,Term.eval,hj]

def Header.start (h : Header f) : State :=
  ⟨h.dest,h.block.startOp,assign (scratch f.numRegs.toNat) h.regs
    [.tagged (.arg 0),.tagged (.arg 1)]⟩

theorem Header.start_eval (h : Header f) {rs : Array UInt64} (size : rs.size = f.numRegs.toNat)
    (x y : UInt64) : h.start.cursor (x::y::rs.toList) = h.cursor x y rs := by
  unfold Header.start State.cursor Header.cursor
  rw [assign_eval,← size,scratch_eval]
  rfl

def symbols (j : Join) : Env := bind [] j.params [.arg 0,.arg 1]

theorem symbols_eval (j : Join) (x y : UInt64) (rest : AbiWords) :
    env (x::y::rest) (symbols j) = locals j x y := by
  rw [symbols,bind_eval]; rfl

abbrev Body (h : Header f) (j : Join) (e : Env) (b : AnfExp) (s : State) :=
  {out : Flow // ∀ xs v, out.valid xs → Post h j v (out.shape.eval xs) →
    Plan f v (env xs e) j.stack b (s.cursor xs)}

theorem Body.iterate {h : Header f} {j : Join} (proof : Body h j (symbols j) j.body h.start)
    {x y v} (run : Runs proof.val x y v) : AtHeader h j x y v := by
  induction run with
  | @done x y v hit =>
    intro rs size
    obtain ⟨valid,eq⟩ := hit.2.2 rs.toList
    have tail := proof.property _ v valid (by rw [eq]; rfl)
    rw [symbols_eval,h.start_eval size] at tail
    exact tail
  | @step x y a b v hit _ ih =>
    intro rs size
    obtain ⟨valid,eq⟩ := hit.2.2 rs.toList
    have tail := proof.property _ v valid (by rw [eq]; exact ih)
    rw [symbols_eval,h.start_eval size] at tail
    exact tail

end Sinter.Assurance.Lowering.ScalarFlow.Loop
