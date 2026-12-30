-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

/-! The effect token orders primitive calls in SSA. At the ANF boundary
    a successful action and a failed one each pass exactly one field.
    In particular this tag order is opposite to Except's. -/
set_option autoImplicit false
namespace Sinter.Frontend.World

open Sinter.Perceus

def pack (failed : Bool) (v : AnfAtom) : AnfRhs :=
  .ctorBox (if failed then 1 else 0) [v]

def arms (x y : AnfVar) (yes no : AnfExp) : List AnfAlt :=
  [.mk 0 false [x] yes, .mk 1 false [y] no]

/-- A construction followed by bind or catch dispatch, with an arbitrary
    environment, enclosing join points, and both continuation bodies. -/
theorem dispatch (fuel : Nat) (ds : List AnfFunDecl) (env : PureEnv) (jps : List PureJp)
    (dst x y : AnfVar) (yes no : AnfExp) (failed : Bool) (a : AnfAtom) (v : PureVal)
    (h : evalPureAtom env a = some v) :
    evalPureExp (fuel+2) ds env jps
      (.letVal dst (pack failed a) (.cases dst (arms x y yes no) none)) =
    evalPureExp fuel ds
      ((env.bind dst (.ctor (if failed then 1 else 0) [v])).bind (if failed then y else x) v)
      jps (if failed then no else yes) := by
  cases failed <;>
    simp [pack, arms, evalPureExp, evalPureRhs, evalPureAtoms, h, PureEnv.lookup?,
      PureEnv.bind, PureEnv.bindMany, findMatchingPureAlt]

/-- Only erase the returned state after it has been threaded through
    the next action. No equality between different world tokens is assumed. -/
def observe {ε σ α : Type} : EST.Out ε σ α → Except ε α
  | .ok x _ => .ok x
  | .error e _ => .error e

theorem bind_est {ε σ α β : Type} (a : EST ε σ α) (f : α → EST ε σ β)
    (w : ST.Internal.Void σ) :
    observe (EST.bind a f w) =
      match a w with
      | .ok x next => observe (f x next)
      | .error e _ => Except.error e := by
  unfold EST.bind
  cases a w <;> rfl

theorem catch_est {ε σ α : Type} (a : EST ε σ α) (h : ε → EST ε σ α)
    (w : ST.Internal.Void σ) :
    observe (EST.tryCatch a h w) =
      match a w with
      | .ok x _ => Except.ok x
      | .error e next => observe (h e next) := by
  unfold EST.tryCatch
  cases a w <;> rfl

theorem lift_base {ε α : Type} (a : BaseIO α) (w : ST.Internal.Void IO.RealWorld) :
    observe (BaseIO.toEIO (ε := ε) a w) = Except.ok (a w).val := by
  unfold BaseIO.toEIO
  cases a w
  rfl

def encode {σ : Type} : EStateM.Result PureVal σ PureVal → PureVal
  | .ok x _ => .ctor 0 [x]
  | .error e _ => .ctor 1 [e]

theorem result_cases {σ : Type} (r : EStateM.Result PureVal σ PureVal)
    (x y : AnfVar) (yes no : AnfExp) :
    findMatchingPureAlt (encode r) (arms x y yes no) =
      match r with
      | .ok v _ => some ([x],[v],yes)
      | .error e _ => some ([y],[e],no) := by
  cases r <;> rfl

/-- #tooth. Success enters the continuation, failure enters the handler,
    and an extra state field or an unknown tag cannot match either arm. -/
theorem tooth_dispatch :
    let alts := arms 2 3 (.ret (.var 2)) (.ret (.scalar 8))
    let run := fun v => evalPureExp 2 [] [(1,v)] [] (.cases 1 alts none)
    run (.ctor 0 [.scalar 7]) = some (.scalar 7) ∧
    run (.ctor 1 [.scalar 7]) = some (.scalar 8) ∧
    run (.ctor 0 [.scalar 7,.scalar 0]) = none ∧
    run (.ctor 2 [.scalar 7]) = none := ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. An exception skips the success continuation. A success
    skips the handler, even when both callbacks have the same type. -/
theorem tooth_sequence :
    let w := ST.Internal.Void.mk ()
    let pass : EST Nat Unit Nat := EST.pure 6
    let fail : EST Nat Unit Nat := EST.throw 4
    let next := fun n : Nat => EST.pure (σ := Unit) (ε := Nat) (n+1)
    observe (EST.bind pass next w) = .ok 7 ∧
    observe (EST.bind fail next w) = .error 4 ∧
    observe (EST.tryCatch fail next w) = .ok 5 ∧
    observe (EST.tryCatch pass next w) = .ok 6 ∧
    observe (EST.tryCatch fail next w) ≠ .ok 7 :=
  ⟨rfl,rfl,rfl,rfl,by intro h; cases h⟩

/-- #tooth. The BaseIO payload crosses the lift unchanged. An error
    tag or an extra state slot disagrees with this calling convention. -/
theorem tooth_lift :
    let x : BaseIO Nat := ST.pure 17
    let act : EIO Nat Nat := BaseIO.toEIO x
    (∀ w, observe (act w) = .ok 17 ∧ observe (act w) ≠ .error 17) ∧
    encode (.ok (.scalar 17) ()) = .ctor 0 [.scalar 17] ∧
    encode (.error (.scalar 17) ()) ≠ .ctor 0 [.scalar 17] :=
  ⟨fun _ => ⟨rfl,by intro h; cases h⟩, rfl, by intro h; cases h⟩


end Sinter.Frontend.World
