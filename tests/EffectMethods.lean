-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.TypedCore

/-! Keep a closed method family visible through an inherited record.
Only a saturated constructor can use the larger projection allowance. -/
set_option autoImplicit false
namespace EffectMethods
open Sinter.Frontend Sinter.Frontend.TypedCore

private def ref (n : KName) := KExpr.const n []
private def pi (dom cod : KExpr) := KExpr.forallE .anonymous dom cod
private def nat := ref (.mkSimple "Nat")

private def tree : Nat → KExpr
  | 0 => .lit (.natVal 1)
  | n+1 =>
    let x := tree n
    KExpr.mkApps (ref (.mkStr2 "Nat" "add")) [x,x]

private def record (n : KName) (ty : KExpr) : KDecl :=
  let ctor := n.str "make"
  .indBlock [⟨n,[],.sort (.succ .zero),[n],[ctor],0,0,false,0⟩]
    [⟨ctor,[],pi ty (ref n),n,0,0,1⟩] []

private def parent := KName.mkSimple "Parent"
private def child := KName.mkSimple "Child"
private def data := KName.mkSimple "Data"
private def box (n : KName) (v : KExpr) := KExpr.app (ref (n.str "make")) v
private def inst := KName.mkSimple "instance"
private def methods (n : Nat) :=
  box child (box parent (.lam .anonymous nat (tree n)))

private def env (owner : KName) (body : KExpr) : CompileEnv :=
  CompileEnv.indexed {decls :=
    [record parent (pi nat nat), record child (ref parent), record data nat,
     .defn inst [] (ref owner) body none]}

private def concrete (owner : KName) (body : KExpr) :=
  concreteWith? true (env owner body) owner (ref inst)

#guard projectionBudget (methods 10) 2048 == 0
#guard (concrete? (env child (methods 10)) child (ref inst)).isNone
#guard (concrete child (methods 10)).isSome
#guard (concrete parent (box parent (.lam .anonymous nat (tree 10)))).isSome
#guard (concrete child (methods 12)).isNone
#guard (concrete child (.letE .anonymous nat (tree 10) (methods 1))).isNone
#guard (concrete data (box data (tree 10))).isNone
#guard (concrete data (box data (tree 2))).isSome
#guard (concrete parent (methods 10)).isNone

-- The same inherited method can be passed on or applied immediately.
private def send (d : KExpr) := KExpr.proj parent 0 (.proj child 0 d)
private def view (ops : OpLookup := {}) (aliases : AliasIndex := .empty) :=
  (env child (methods 10)).methodView ops aliases

#guard methodClosure? (view {}) (send (ref inst)) == some (.lam .anonymous nat (tree 10))
#guard (methodClosure? (view {}) (.app (send (ref inst)) (.bvar 0))).isNone
#guard (methodClosure? (view {}) (send (box child
  (box parent (.lam .anonymous nat (.bvar 1)))))).isNone
#guard (methodClosure? (view {}) (send (box child
  (box parent (.lam .anonymous nat (.fvar inst)))))).isNone
#guard (methodClosure? (view {} (.single inst child)) (send (ref inst))).isNone
#guard (methodClosure? (view {implementedBy := fun n => if n == inst then some child else none})
  (send (ref inst))).isNone
#guard (methodClosure? (view {hasBody := (· == inst.str "_unsafe_rec")}) (send (ref inst))).isNone
#guard (methodClosure? (view {foreignSlots := [(inst,0)]}) (send (ref inst))).isNone
#guard (methodClosure? (view {} (.single data child)) (send (ref inst))).isSome

-- Closed instances must remain distinct in the worker key. The
-- dynamic instance must retain its captured value at runtime.
structure Ops (m : Type → Type) where
  send : Nat → m Nat
  read : m Nat → Nat

structure Child (m : Type → Type) extends Ops m

def run {m : Type → Type} (k : Child m) (n : Nat) :=
  k.read (k.send n)

def left : Child Id := ⟨⟨fun n => n+7, id⟩⟩
def right : Child Id := ⟨⟨fun n => n+13, id⟩⟩
def sample (n : Nat) :=
  let localOps : Child Id := ⟨⟨fun x => x+n, id⟩⟩
  run left n + 3 * run right n + 5 * run localOps 1
#guard (List.range 100).all fun n => sample n == 9*n+51

def process (args : List String) : IO Unit :=
  IO.println (sample ((args.headD "0").toNat!))

-- The exact single-slot operation in specializeValues. The check is
-- syntactic, including beneath lambdas and lets. The compiler still
-- has to prove the actual is closed before moving it into a worker.
theorem staticSlot (n : KName) (ty body actual placeholder : KExpr) :
    betaApps (.lam n (.sort .zero) (liftBVar 0 1 (substBVar0 0 actual body))) [placeholder] =
      betaApps (.lam n ty body) [actual] := by
  exact fixArgument_beta n ty body actual placeholder

end EffectMethods
