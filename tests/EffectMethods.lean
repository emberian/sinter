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

end EffectMethods

namespace EffectMethods
open Sinter.Frontend

private theorem removeDummy (e value : KExpr) (depth : Nat) :
    substBVar0 depth value (liftBVar depth 1 e) = e := by
  induction e generalizing depth <;> simp only [liftBVar, substBVar0, *]
  case bvar i =>
    by_cases le : depth ≤ i
    · have ne : i+1 ≠ depth := by omega
      have lt : i+1 > depth := by omega
      simp [le, substBVar0, ne, lt]
    · have ne : i ≠ depth := by omega
      have lt : ¬ i > depth := by omega
      simp [le, substBVar0, ne, lt]

-- The exact single-slot operation in specializeValues. The check is
-- syntactic, including beneath lambdas and lets. The compiler still
-- has to prove the actual is closed before moving it into a worker.
theorem staticSlot (n : KName) (ty body actual placeholder : KExpr) :
    betaApps (.lam n (.sort .zero) (liftBVar 0 1 (substBVar0 0 actual body))) [placeholder] =
      betaApps (.lam n ty body) [actual] := by
  exact removeDummy (substBVar0 0 actual body) placeholder 0

end EffectMethods
