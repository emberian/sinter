-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ScheduleCore

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Frontend.LoanTest
open Sinter.Perceus Sinter.Perceus.RcSound

private def pick (body : AnfExp) : AnfFunDecl :=
  { name := "select", params := [(0,.owned),(1,.owned)]
    body := .cases 0 [.mk 0 false [2] (.ret (.var 0)),.mk 1 false [2,3] body] none }

private def candidate := pick (.ifScalar (.var 1) (.ret (.var 2)) (.ret (.var 3)))
private def inferred := inferBorrowsModule { funcs := [candidate] }

example : inferred.funcs[0]!.params = [(0,.borrowed),(1,.borrowed)] := rfl
example : (perceusCompileModule inferred).funcs[0]!.body =
    .cases 0 [.mk 0 false [2] (.dup 0 (.ret (.var 0))),
              .mk 1 false [2,3] (.ifScalar (.var 1)
                (.dup 2 (.ret (.var 2))) (.dup 3 (.ret (.var 3))))] none := rfl

example : accepted inferred = true := rfl

example {args : List PureVal} {fuel : Nat} {v : PureVal}
    (h : evalPureModule fuel inferred args = some v) :
    ∃ rv g bound, (∀ k ≥ bound, evalRcModule k (perceusCompileModule inferred) args = .ok (rv,g)) ∧
      ValRel g rv v ∧ Exact g rv := by
  exact sound (by rfl) h

-- Respect externally constrained arguments, even for the same body.
example : (inferBorrowsModule {funcs := [candidate]} true).funcs[0]!.params =
    [(0,.owned),(1,.owned)] := rfl

-- A consuming continuation can need the parent for a transfer.
private def call := pick (.ifScalar (.var 1)
  (.letVal 4 (.applyN (.var 2) [.var 3]) (.ret (.var 4))) (.ret (.var 3)))
example : (inferBorrowsModule {funcs := [call]}).funcs[0]!.params =
    [(0,.owned),(1,.borrowed)] := rfl

-- The caller transfers no ownership of the newly allocated parent to
-- the selector. Two edges point at the same child. Keep the parent alive
-- across the demoted tail call, then leave exactly one child reference.
private def shared (bit : UInt64) : AnfModule :=
  let caller : AnfFunDecl := {
    name := "shared", params := [], nextFreshId := 2
    body := .letVal 0 (.ctorBox 9 [])
      (.letVal 1 (.ctorBox 1 [.var 0,.var 0]) (.tailCall 0 [.var 1,.scalar bit])) }
  inferBorrowsModule {funcs := [candidate,caller],entryFunc := 1}

example : accepted (shared 0) = true ∧ accepted (shared 1) = true := ⟨rfl,rfl⟩
example : evalRcModule 32 (perceusCompileModule (shared 0)) [] =
    .ok (.ptr 0, {cells := #[.live 1 (.ctor 9 []),.free], freshAllocs := 2,freeCount := 1}) := rfl
example : evalRcModule 32 (perceusCompileModule (shared 1)) [] =
    .ok (.ptr 0, {cells := #[.live 1 (.ctor 9 []),.free], freshAllocs := 2,freeCount := 1}) := rfl

-- Even an untaken arm cannot spend a borrow without retaining it.
private def missing : AnfExp :=
  .cases 0 [.mk 0 false [2] (.dup 0 (.ret (.var 0))),
            .mk 1 false [2,3] (.ifScalar (.var 1)
              (.dup 2 (.ret (.var 2))) (.ret (.var 3)))] none
example : checkPerceusModule inferred
    {funcs := [{inferred.funcs[0]! with body := missing}]} = false := rfl

-- A plain branch preserves a loan. Dropping its owner invalidates it.
private def late (left right : AnfExp) : AnfExp :=
  .cases 0 [.mk 1 false [2,3] (.ifScalar (.var 1) left right)] none
example : checkPerceusExp [] {owned := [0],borrowed := [1]}
    (late (.ret (.var 2)) (.ret (.var 3)))
    (late (.dup 2 (.drop 0 (.ret (.var 2)))) (.drop 0 (.dup 3 (.ret (.var 3))))) = false := rfl

-- Two different constructors may each return just one field. Neither
-- branch should reset the object in order to read an immutable identifier.
private def byTag : AnfModule :=
  inferBorrowsModule {funcs := [{
    name := "identifier", params := [(0,.owned)]
    body := .cases 0 [.mk 0 false [1] (.ret (.var 1)),
                      .mk 1 false [2,3,4,5] (.ret (.var 2))] none}]}

example : byTag.funcs[0]!.params = [(0,.borrowed)] ∧ accepted byTag = true := ⟨rfl,rfl⟩

-- A sole transfer remains eligible for the usual owned path.
private def only : AnfModule :=
  inferBorrowsModule {funcs := [{
    name := "only", params := [(0,.owned)]
    body := .cases 0 [.mk 1 false [2,3,4,5] (.ret (.var 2))] none}]}
example : only.funcs[0]!.params = [(0,.owned)] := rfl

end Sinter.Frontend.LoanTest
