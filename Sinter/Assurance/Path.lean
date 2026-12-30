/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast

/-! Symbolic execution with branch predictions. The prediction affects only
which successor is explored. Each predicted edge contributes the actual
register comparison to the path condition. All other work, including calls,
masked writes and traps, is performed by the ordinary SSA transition. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Path
open Ir

abbrev Path := List Bool

def holds (g : Option Prop) := g.getD True

def requireEdge (g : Option Prop) (tail : Prop) :=
  match g with
  | none => tail
  | some test => test ∧ tail

theorem splitEdge {g : Option Prop} {tail : Prop} (h : requireEdge g tail) :
    holds g ∧ tail := by
  cases g with
  | none => exact ⟨trivial,h⟩
  | some _ => exact h

def edge (st : ExecState) (p : Path) (slot : Option SinterSlot) :
    Option Prop × Path × Option SinterSlot :=
  match p,slot with
  | b :: bs, some (.brCond c t i n f j k tok) =>
    (some ((rdReg st.regs c != 0) = b), bs, some (if b then .br t i n tok else .br f j k tok))
  | _,_ => (none,p,slot)

def next (m : SinterModule) (st : ExecState) (p : Path) : Option Prop × Path × Option StepOutcome :=
  let fn := m.funcs[st.funcId.toNat]!
  let e := edge st p (fn.indexedReader st.pc.toNat)
  (e.1,e.2.1,stepWith (fun _ _ => e.2.2) m st)

theorem next_ok (m : SinterModule) (st : ExecState) (p : Path)
    (ok : holds (next m st p).1) : (next m st p).2.2 = stepState m st := by
  simp only [next, SinterFunc.indexedReader_eq,SinterFunc.slotReader_eq, stepState,stepWith] at ok ⊢
  by_cases hf : st.funcId.toNat < m.funcs.size
  · simp only [hf,getElem!_pos,↓reduceDIte] at ok ⊢
    cases p with
    | nil => rfl
    | cons b p =>
      cases h : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat with
      | none => rfl
      | some slot =>
        cases slot <;> try rfl
        case brCond =>
          rw [h] at ok
          simp only [edge,holds,Option.getD_some] at ok ⊢
          cases b <;> simp only [ok,↓reduceIte,Bool.false_eq_true]
  · simp only [hf,↓reduceDIte]

def walk : Nat → SinterModule → ExecState → Path → Prop × Option StepOutcome
  | 0,_,_,_ => (True,none)
  | n+1,m,st,p =>
    let e := next m st p
    match e.2.2 with
    | some (.next st') =>
      let rest := walk n m st' e.2.1
      (requireEdge e.1 rest.1,rest.2)
    | done => (holds e.1,done)

theorem walk_ok (n : Nat) (m : SinterModule) (st : ExecState) (p : Path)
    (ok : (walk n m st p).1) : runSteps n m st = (walk n m st p).2 := by
  induction n generalizing st p with
  | zero => rfl
  | succ n ih =>
    simp only [walk] at ok ⊢
    rw [runSteps]
    cases h : (next m st p).2.2 with
    | none =>
      rw [h] at ok
      rw [← next_ok m st p ok,h]
    | some step =>
      rw [h] at ok
      cases step with
      | next s =>
        have cond := splitEdge ok
        rw [← next_ok m st p cond.1,h]
        exact ih _ _ cond.2
      | returned | trapped => rw [← next_ok m st p ok,h]

def run (n : Nat) (m : SinterModule) (args : List UInt64) (views : Array ArenaView)
    (p : Path) : Prop × Option StepOutcome :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b := fn.blocks[0]
      match fn.getArgs b.paramsOff b.paramsCnt with
      | some params =>
        if params.length == args.length then
          walk n m {
            funcId := m.entryFunc, blkId := 0, pc := b.startOp,
            regs := bindParams (Array.replicate fn.numRegs.toNat 0) params args,
            frames := [], arenas := views, snaps := []} p
        else (True,none)
      | none => (True,none)
    else (True,none)
  else (True,none)

theorem run_ok (n : Nat) (m : SinterModule) (args : List UInt64) (views : Array ArenaView)
    (p : Path) (ok : (run n m args views p).1) :
    evalModule n m args views = (run n m args views p).2 := by
  unfold run at ok ⊢
  unfold evalModule
  split <;> simp_all only [↓reduceDIte] <;> try rfl
  split <;> simp_all only [↓reduceDIte] <;> try rfl
  split <;> simp_all only <;> try rfl
  split <;> simp_all only [↓reduceIte] <;> try rfl
  exact walk_ok _ _ _ _ ok

end Sinter.Assurance.Path
