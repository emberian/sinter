/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Lean.Elab.Deriving.ToExpr
import Sinter.Runtime.RuntimeWf
import Sinter.Frontend.Specialize

set_option Elab.async false
namespace Sinter.Perceus.TailModMonoid
open Sinter.Ir Sinter.Frontend.Specialize Sinter.Perceus.Specialize

def listFold (op : AnfPrimOp) (base : UInt64) (lhs : AnfAtom := .var 1)
    (self : Nat := 0) : AnfFunDecl :=
  { name := "fold", params := [(0,.owned)]
    body := .cases 0 [.mk 0 true [] (.ret (.scalar base)), .mk 1 false [1,2]
      (.letVal 3 (.directCall self [.var 2])
        (.letVal 4 (.prim op lhs (.var 3)) (.ret (.var 4))))] none }

def triple (x y z : UInt64) : List PureVal :=
  [.ctor 1 [.scalar x,.ctor 1 [.scalar y,.ctor 1 [.scalar z,.scalar 0]]]]

def works (op : AnfPrimOp) (base result : UInt64) (lhs : AnfAtom := .var 1) : Bool :=
  let raw := AnfModule.mk [listFold op base lhs] 0
  let m := tailModMonoid raw
  let xs := triple 7 15 20
  let expected := some (PureVal.scalar result)
  m.funcs.length == 2 && m.funcs[1]!.params.length == 2 &&
    evalPureModule 64 raw xs == expected && evalPureModule 64 m xs == expected &&
    evalPureModule 64 m [.scalar 0] == some (.scalar base)

set_option maxRecDepth 65536 in
theorem five_ops :
    (works .add 0 42 && works .add 0 3 (.scalar 1) && works .mul 1 2100 &&
      works .bitAnd 0xFFFFFFFFFFFFFFFF 4 && works .bitOr 0 31 && works .bitXor 0 28) = true :=
  by decide +kernel

/- #tooth. Both natural subtraction and modular subtraction fail
    associativity, even when all the intermediates are positive. -/
set_option maxRecDepth 65536 in
theorem tooth_sub_refused :
    let sub := AnfModule.mk [listFold .sub 1] 0
    let xs := [PureVal.ctor 1 [.scalar 10,.ctor 1 [.scalar 4,.scalar 0]]]
    (tailModMonoid sub).funcs.length = 1 ∧
    (tailModMonoid ⟨[listFold .sub64 1],0⟩).funcs.length = 1 ∧
    (evalPureModule 64 sub xs == some (.scalar 7)) = true ∧
    evalAnfPrim .sub (evalAnfPrim .sub 10 4) 1 = 5 ∧ (7 : UInt64) ≠ 5 := by decide +kernel

private def natFold (op : NumOp) (flip := false) : AnfModule :=
  let args := if flip then [AnfAtom.var 3,.var 1] else [.var 1,.var 3]
  ⟨[{ name := "sumNat", params := [(0,.owned)]
      body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [1,2]
        (.letVal 3 (.directCall 0 [.var 2])
          (.letVal 4 (.runtimeCall (.numeric op) args) (.ret (.var 4))))] none }],0⟩

set_option maxRecDepth 32768 in
/-- #tooth. Refuse saturating subtraction. Both the input and worker
    must produce the exact natural sum across the small payload limit. -/
theorem tooth_exact_worker :
    let m := tailModMonoid (natFold .add)
    let rev := tailModMonoid (natFold .add true)
    let overflow := triple 0x3fffffffffffffff 1 0
    rev.funcs.length = 2 ∧
    (evalPureModule 64 rev (triple 7 15 20) == some (.scalar 42)) = true ∧
    m.funcs.length = 2 ∧
    (evalPureModule 64 m (triple 7 15 20) == some (.scalar 42)) = true ∧
    (evalPureModule 64 m overflow == some (.nat 0x4000000000000000)) = true ∧
    (evalPureModule 64 (natFold .add) overflow == some (.nat 0x4000000000000000)) = true ∧
    (tailModMonoid (natFold .sub)).funcs.length = 1 := by decide +kernel

def countdown : AnfModule :=
  ⟨[{ name := "sumTo", params := [(0,.owned)]
      body := .ifScalar (.var 0)
        (.letVal 1 (.prim .sub (.var 0) (.scalar 1))
          (.letVal 2 (.directCall 0 [.var 1])
            (.letVal 3 (.prim .add (.var 0) (.var 2)) (.ret (.var 3)))))
        (.ret (.scalar 0)) }],0⟩

/-- The wrapper transfers to the worker. The worker has one entry
    edge and one recursive edge to its internal header. -/
def onlyTail (m : SinterModule) : Bool := Id.run do
  let [wrapper,worker] := m.funcs.toList | return false
  let some start := wrapper.decodeAllSlots | return false
  let some loop := worker.decodeAllSlots | return false
  return start.any (fun | .tailCall 1 .. => true | _ => false) &&
    !start.any (fun | .call .. => true | _ => false) &&
    !loop.any (fun | .call .. | .tailCall .. => true | _ => false) &&
    loop.countP (fun | .br 1 .. => true | _ => false) == 2 &&
    checkObserveBounded worker

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
private theorem countdownWf : checkModuleWf (compileSsa countdown) = true := by
  rw [checkModuleWf_eq_fast]
  decide +kernel

set_option maxRecDepth 65536 in
private theorem countdownTail : onlyTail (compileSsa countdown) = true := by decide +kernel

-- Split execution at a real intermediate state so that the kernel can
-- release the first iterations before checking the remainder.
deriving instance Lean.ToExpr for ObserveSnap

private def checkpoint (k : Nat) : Option ExecState := do
  let m := compileSsa countdown
  let f ← m.funcs[m.entryFunc.toNat]?
  let b ← f.blocks[0]?
  let params ← f.getArgs b.paramsOff b.paramsCnt
  let regs := bindParams (Array.replicate f.numRegs.toNat 0) params [tagScalar 6]
  let mut st : ExecState := ⟨m.entryFunc, 0, b.startOp, regs, #[], [], #[], []⟩
  for _ in List.range k do
    let .next t ← indexedStep m st | none
    st := t
  return st

open Lean in
local elab "countdown_state" k:num : term => do
  let some st := checkpoint k.getNat | throwError "no intermediate state"
  return mkAppN (mkConst ``ExecState.mk) #[toExpr st.funcId, toExpr st.blkId, toExpr st.pc,
    toExpr st.regs, toExpr st.regsHi, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``CallFrame),
    mkApp (mkConst ``Array.mk [Level.zero]) (mkConst ``ArenaView) |>.app
      (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``ArenaView)), toExpr st.snaps]

private def early : ExecState := countdown_state 52
private def late : ExecState := countdown_state 104

set_option maxRecDepth 65536 in
private theorem firstIterations (k : Nat) :
    evalIndexed (k+52) (compileSsa countdown) [tagScalar 6] #[] =
      indexedRun k (compileSsa countdown) early := by
  witness_refl

set_option maxRecDepth 65536 in
private theorem moreIterations (k : Nat) :
    indexedRun (k+52) (compileSsa countdown) early =
      indexedRun k (compileSsa countdown) late := by
  witness_refl

private def resultWord : Option StepOutcome → Option UInt64
  | some (.returned y _ _) => some y
  | _ => none

private theorem resultWord_eq (m : SinterModule) (x : UInt64) :
    Scalar.runWord m x = resultWord (evalIndexed 256 m [tagScalar x] #[]) := by
  unfold Scalar.runWord
  rw [evalModule_eq_indexed]
  cases evalIndexed 256 m [tagScalar x] #[] with
  | none => rfl
  | some s => cases s <;> rfl

set_option maxRecDepth 65536 in
private theorem countdownResult :
    Scalar.runWord (compileSsa countdown) 6 = some (tagScalar 21) := by
  refine (resultWord_eq _ _).trans ?_
  refine (congrArg resultWord ((firstIterations 204).trans (moreIterations 152))).trans ?_
  witness_refl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem pipeline :
    let p := (compileAnf countdown).1
    let ir := compileSsa countdown
    p.funcs.length = 2 ∧ (optimizeEntries countdown [("sumTo",0)]).1.funcs.length = 2 ∧
    rcMeasure p 6 = some (21,0) ∧ checkModuleWf ir = true ∧
    onlyTail ir = true ∧ Scalar.runWord ir 6 = some (tagScalar 21) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, countdownWf, countdownTail, countdownResult⟩

set_option maxRecDepth 65536 in
theorem fallback :
    let bundle := AnfModule.mk [listFold .sub 1,listFold .add 0 (.var 1) 1] 1
    let out := tailModMonoid bundle
    out.funcs.length = 3 ∧ out.entryFunc = 1 ∧
    (evalPureModule 64 out listInput == some (.scalar 42)) = true ∧
    (evalPureModule 64 { out with entryFunc := 0 }
      [.ctor 1 [.scalar 10,.ctor 1 [.scalar 4,.scalar 0]]] == some (.scalar 7)) = true :=
  by decide +kernel

/-- Re-tagging at each tail boundary commutes with every accepted
    operation. The pure evaluator uses the full word throughout. -/
theorem tagged_combine {op : AnfPrimOp} {z : UInt64} (ok : unit? op = some z)
    (x y : UInt64) :
    tagScalar (evalAnfPrim op x y) =
      tagScalar (evalAnfPrim op (untagScalar (tagScalar x)) (untagScalar (tagScalar y))) := by
  have step (alu : AluOp) (h : Scalar.rawAlu? op = some alu)
      (eq : evalAlu alu x y = some (evalAnfPrim op x y)) :
      tagScalar (evalAnfPrim op x y) =
        tagScalar (evalAnfPrim op (untagScalar (tagScalar x)) (untagScalar (tagScalar y))) := by
    have e := Scalar.raw_alu_chain op alu x y h
    rw [eq] at e
    exact Option.some.inj e
  cases op <;> simp [unit?] at ok <;> exact step _ rfl rfl

def wideAnd : AnfModule :=
  let f := listFold .bitAnd 0xFFFFFFFFFFFFFFFF
  ⟨[AnfFunDecl.closeSlots { f with signature := .words [1,3,4] true }],0⟩

set_option maxRecDepth 65536 in
theorem bit63 :
    let m := tailModMonoid wideAnd
    let w := m.funcs[1]!
    (w.layout.wideResult && w.layout.wide.contains w.params[0]!.1 &&
      w.layout.wide.contains (w.nextFreshId-1) &&
      evalPureModule 64 m (triple 0x8000000000000007 0x8000000000000003 0x8000000000000001)
        == some (.scalar 0x8000000000000001)) = true ∧
    untagScalar (tagScalar 0xFFFFFFFFFFFFFFFF) = 0x7FFFFFFFFFFFFFFF := by decide +kernel

/- A PAP supplied by the caller can name a previously missing index.
    Extending a table with unguarded dynamic application would expose
    the new worker to that input. -/
set_option maxRecDepth 65536 in
theorem tooth_dynamic_index :
    let dyn : AnfFunDecl := {
      name := "invoke", params := [(0,.owned)]
      body := .letVal 1 (.applyN (.var 0) [.scalar 7,.scalar 0]) (.ret (.var 1)) }
    let m := tailModMonoid ⟨[dyn,listFold .add 0 (.var 1) 1],0⟩
    m.funcs.length = 2 ∧ (evalPureModule 64 m [.pap 2 2 []]).isNone = true := by decide +kernel

end Sinter.Perceus.TailModMonoid
