-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Optimize
import Sinter.Perceus.RcSound
set_option autoImplicit false
set_option maxRecDepth 16384
namespace ArrayObservation
open Sinter.Perceus Specialize

theorem stepPinned (j : JoinEnv) (p x v : Nat) (r : AnfRhs) (b : AnfExp) (i : LiveInfo)
    (h : projectionLoan j p x i (.letVal v r b) = true) :
    liveWithJps j i.first p = true ∧ rhsUsesWith (fun _ => none) p r = 0 := by
  simp only [projectionLoan,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.2,h.1.2⟩

private def loan (j : JoinEnv) (e : AnfExp) := projectionLoan j 0 1 (.build e) e
private def size (v : Nat) := AnfExp.letVal 2 (.arrayLen 1) (.ret (.var v))
private def pinned := JoinEnv.push {} 6 [0]
private def atSlot := AnfExp.letVal 3 (.arrayGet 1 (.scalar 0) none) (.jmp 6 [.var 3])
#guard loan {} (size 0)
#guard !loan {} (size 2)
#guard !loan {} (.letVal 0 (.atom (.scalar 1)) (size 0))
#guard !loan {} (.letVal 4 (.arraySetCow 0 (.scalar 0) (.scalar 3)) (size 0))
#guard !loan {} (.letVal 4 (.directCall 3 [.var 0]) (size 0))
#guard !loan {} (.letVal 4 (.runtimeCall (.ref .get) [.var 1]) (size 0))
#guard !loan {} (.letVal 2 (.runtimeCall (.numeric .fromWord) [.var 1]) (.ret (.var 0)))
#guard loan pinned atSlot
#guard !loan (pinned.push 7 [1]) atSlot
#guard !loan (pinned.push 6 []) atSlot
#guard !loan {} atSlot

-- The caller owns the parent across the jump. The element must still
-- survive the join releasing its last reference to that parent.
private def select : AnfModule := ⟨[{
  name := "select",params := [(0,.owned)],nextFreshId := 7
  body := .jp 6 [2] (.letVal 4 (.projField 0 1) (.ret (.var 2)))
    (.letVal 1 (.projField 0 0) atSlot)}],0⟩
#guard match (perceusCompileModule select true).funcs[0]!.body with
  | .jp _ _ _ (.letVal _ _ (.letVal _ _ (.dup 3 (.jmp ..)) _) _) => true
  | _ => false
example : RcSound.evalRcModule 64 (perceusCompileModule select true)
    [.ctor 0 [.array [.ctor 9 []],.scalar 7]] =
    .ok (.ptr 0, {cells := #[.live 1 (.ctor 9 []),.free,.free], freshAllocs := 3,freeCount := 2}) := rfl

private def step (target : Nat) : AnfFunDecl :=
  let advance := AnfExp.letVal 4 (.arraySetCow 2 (.scalar 0) (.var 0))
    (.letVal 5 (.prim .sub (.var 0) (.scalar 1))
    (.letVal 6 (.ctorBox 0 [.var 4,.var 3]) (.tailCall target [.var 5,.var 6])))
  { name := "step", params := [(0,.owned),(1,.owned)], nextFreshId := 8
    body := .ifScalar (.var 0) (.cases 1 [.mk 0 false [2,3] advance] none) (.ret (.var 1)) }

private def other : AnfFunDecl := {name := "other", params := [], body := .ret (.scalar 0)}
private def keys (ds : List AnfFunDecl) := Hybrid.discover ds {} (fun _ => true)
#guard (keys [step 0]).isEmpty
#guard (keys [other,step 1]).isEmpty
#guard (keys [step 0,step 0]).map (·.fn) == [0]
#guard (keys [step 1,step 1]).map (·.fn) == [1]
#guard (Inline.edges (simplifyDecl [other,step 1] {} (step 1)).body) == [1]
-- A key discovered by the other declaration must not steal the
-- self edge during emission. The unequal target is still specialized.
private def calls (target caller : Nat) :=
  let ds := [step target,step target]
  Inline.edges (Hybrid.original ds {} (keys ds) caller ds[caller]!).body

#guard calls 1 1 == [1] && calls 1 0 == [2]
#guard calls 0 0 == [0] && calls 0 1 == [2]
end ArrayObservation
