-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.CaseFusion
import Sinter.Perceus.InvariantCase

set_option autoImplicit false
namespace Sinter.Perceus.CaseFusion

/-- The selector used by the compiler agrees with the first matching
    interpreter arm, including duplicate tags, arity and scalar arms. -/
theorem select_eq (t : UInt16) (vs : List PureVal) (arms : List AnfAlt) :
    findMatchingPureAlt (.ctor t vs) arms =
      (select t vs.length arms).map (fun (xs,b) => (xs,vs,b)) := by
  induction arms with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk tag sc xs b =>
      cases sc <;> simp [select, findMatchingPureAlt, ih] <;> split <;> rfl

/-- A known constructor immediately consumed by a case can bind its
    fields directly. No assumption on the payload types or arm body. -/
theorem known_case (ds : List AnfFunDecl) (env : PureEnv) (js : List PureJp)
    (n x : Nat) (t : UInt16) (args : List AnfAtom) (vs : List PureVal)
    (arms : List AnfAlt) (fallback : Option AnfExp) (xs : List Nat) (b : AnfExp)
    (read : evalPureAtoms env args = some vs)
    (pick : select t vs.length arms = some (xs,b)) :
    evalPureExp (n+2) ds env js (.letVal x (.ctorBox t args) (.cases x arms fallback)) =
    evalPureExp n ds ((env.bind x (.ctor t vs)).bindMany xs vs) js b := by
  simp only [evalPureExp, evalPureRhs, read, Option.map_some]
  simp [PureEnv.lookup?,PureEnv.bind,select_eq,pick]

/-- Push the consumer of a lexical join to a constructor-producing edge.
    This applies inside arbitrary cases/if arms and nested joins. In
    particular, the edge reads the local fields but the consumer resumes
    in the declaration environment, not the producer's local environment. -/
theorem case_edge (ds : List AnfFunDecl) (localEnv declEnv : PureEnv) (js : List PureJp)
    (n j x y : Nat) (t : UInt16) (args : List AnfAtom) (vs : List PureVal)
    (arms : List AnfAlt) (fallback : Option AnfExp) (xs : List Nat) (b : AnfExp)
    (read : evalPureAtoms localEnv args = some vs)
    (pick : select t vs.length arms = some (xs,b))
    (target : js.find? (·.jpId == j) = some ⟨j,[x],declEnv,.cases x arms fallback⟩) :
    evalPureExp (n+3) ds localEnv js (.letVal y (.ctorBox t args) (.jmp j [.var y])) =
    evalPureExp n ds ((declEnv.bind x (.ctor t vs)).bindMany xs vs) js b := by
  simp [evalPureExp, evalPureRhs, read, evalPureAtoms, evalPureAtom, target,
    PureEnv.bindMany, PureEnv.lookup?, PureEnv.bind, select_eq, pick]

/-- Distribute a case on a join result over both producer edges.
    Each tag may run a different arbitrary continuation on its payload.
    The right side has no box, join, header read or case. The four
    eliminated ANF nodes account for the fuel adjustment. -/
theorem case_of_case (ds : List AnfFunDecl) (env : PureEnv) (js : List PureJp)
    (n j x y p f g : Nat) (c a b : AnfAtom) (u v : PureVal) (w : UInt64)
    (cond : evalPureAtom env c = some (.scalar w))
    (left : evalPureAtom env a = some u) (right : evalPureAtom env b = some v) :
    let arms := [AnfAlt.mk 0 false [p] (.tailCall f [.var p]),
                 AnfAlt.mk 1 false [p] (.tailCall g [.var p])]
    let edge := fun t arg => AnfExp.letVal y (.ctorBox t [arg]) (.jmp j [.var y])
    evalPureExp (n+6) ds env js
      (.jp j [x] (.cases x arms none) (.ifScalar c (edge 0 a) (edge 1 b))) =
    evalPureExp (n+2) ds env js (.ifScalar c (.tailCall f [a]) (.tailCall g [b])) := by
  dsimp only
  conv => rhs; rw [evalPureExp,cond]
  rw [evalPureExp,evalPureExp,cond]
  dsimp only
  have l : evalPureAtoms env [a] = some [u] := by simp [evalPureAtoms,left]
  have r : evalPureAtoms env [b] = some [v] := by simp [evalPureAtoms,right]
  split
  · conv => rhs; rw [evalPureExp,l]
    rw [evalPureExp,evalPureRhs,l]
    simp [evalPureExp, evalPureAtoms, evalPureAtom, PureEnv.bind, PureEnv.lookup?,
      PureEnv.bindMany, findMatchingPureAlt]
  · conv => rhs; rw [evalPureExp,r]
    rw [evalPureExp,evalPureRhs,r]
    simp [evalPureExp, evalPureAtoms, evalPureAtom, PureEnv.bind, PureEnv.lookup?,
      PureEnv.bindMany, findMatchingPureAlt]

/-- Exact saturation has the direct-call semantics at the same callee fuel. -/
theorem saturated (ds : List AnfFunDecl) (env : PureEnv) (f n : Nat)
    (d : AnfFunDecl) (vs ws : List PureVal) (as : List AnfAtom)
    (target : ds[f]? = some d) (len : (vs ++ ws).length = d.params.length)
    (read : evalPureAtoms env as = some (vs ++ ws)) :
    evalPureApply (n+1) ds (.pap f d.params.length vs) ws =
    evalPureRhs (n+1) ds env (.directCall f as) := by
  simp [evalPureRhs,evalPureApply,read,target,← len]
  rw [← List.length_append, List.take_length]
  cases evalPureExp n ds (PureEnv.bindMany [] (d.params.map Prod.fst) (vs ++ ws)) [] d.body <;> rfl

private def witness : AnfModule :=
  let arm := AnfAlt.mk 2 false [7] (.ret (.var 7))
  let edge := fun a => AnfExp.letVal 4 (.ctorBox 2 [a]) (.jmp 8 [.var 4])
  let choice := AnfExp.ifScalar (.var 1) (edge (.var 11)) (edge (.var 13))
  ⟨[⟨"test",[(1,.owned),(11,.owned),(13,.owned)],.jp 8 [2] (.cases 2 [arm] none) choice,10,{}⟩],0⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem tooth_fusion :
    let out := fuse witness
    (match out.funcs[0]!.body with
    | .ifScalar _ (.ret (.var 11)) (.ret (.var 13)) => true
    | _ => false) = true ∧
    evalPureModule 20 out [.scalar 1,.scalar 11,.scalar 13] = evalPureModule 20 witness [.scalar 1,.scalar 11,.scalar 13] ∧
    evalPureModule 20 out [.scalar 0,.scalar 11,.scalar 13] = evalPureModule 20 witness [.scalar 0,.scalar 11,.scalar 13] := by
  exact ⟨rfl,rfl,rfl⟩

end Sinter.Perceus.CaseFusion

namespace Sinter.Perceus

/-- Any number of retains of tagged values leaves the RC heap untouched.
    This includes two references to the same argument. -/
theorem retain_scalars (h : RcHeap) (ws : List UInt64) :
    h.dupVals (ws.map RcVal.scalar) = .ok h := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

theorem tooth_numeric_guard :
    let k := AnfExp.ret (.var 3)
    let add := AnfExp.letVal 3 (.runtimeCall (.numeric .add) [.var 1,.var 1]) k
    let raw := AnfExp.letVal 3 (.runtimeCall (.numeric .fromWord) [.var 1]) k
    (LowerM.guardedNumeric? (.dup 1 (.dup 1 add))).map Prod.fst = some [1,1] ∧
    LowerM.guardedNumeric? (.dup 2 add) = none ∧
    LowerM.guardedNumeric? (.dup 1 raw) = none := by
  exact ⟨rfl,rfl,rfl⟩

namespace InvariantCase

private def sample (eff : Bool) : AnfModule :=
  let next := AnfExp.letVal 7 (.runtimeCall (.numeric .sub) [.var 0,.scalar 1])
    (.tailCall 0 [.var 7,.var 6])
  let step := AnfExp.letVal 3 (.runtimeCall (.literal [42]) [])
    (.letVal 4 (.directCall 1 [.var 3]) (.cases 4 [.mk 0 false [5,6] next] none))
  let loop := AnfExp.letVal 2 (.runtimeCall (.numeric .eq) [.var 0,.scalar 0])
    (.ifScalar (.var 2) (.ret (.var 1)) step)
  let pair := AnfExp.letVal 2 (.ctorBox 0 [.var 0,.scalar 42]) (.ret (.var 2))
  let prod := if eff then AnfExp.letVal 1 (.runtimeCall (.ref .ptrEq) [.var 0,.var 0]) pair else pair
  ⟨[⟨"loop",[(0,.owned),(1,.owned)],loop,10,{}⟩,⟨"prod",[(0,.owned)],prod,4,{}⟩],0⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem tooth_share :
    let m := sample false
    let out := share m
    let zero := [PureVal.scalar 0, .scalar 9]
    let two := [PureVal.scalar 2, .scalar 9]
    out.funcs.length = 3 ∧ (share (sample true)).funcs.length = 2 ∧
    (evalPureModule 4 out zero == some (.scalar 9)) = true ∧
    (evalPureModule 40 m two == some (.scalar 42)) = true ∧
    (evalPureModule 40 out two == some (.scalar 42)) = true := by
  decide +kernel

end InvariantCase
end Sinter.Perceus
