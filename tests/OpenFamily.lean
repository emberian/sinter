-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation
import Sinter.Jit.OpenNetwork
import Sinter.Jit.OpenDecision

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Jit.OpenFamilyTest
open Frontend Term OpenNbe NatPrefix

-- The same preparation serves the source-level deferred contract. The
-- witness here is Lean equality over actual lists. Worker conversions
-- below carry separate proofs for arbitrary open expressions.
private def deferred :
    Sinter.Core.Observation.Deferred (fun _ : List Nat => ())
      (fun _ => Nat × List Nat)
      (fun xs q => (xs ++ q.2).all (Nat.ble q.1)) (Option Nat) where
  save xs := (prepareMany xs).bound
  read _ m q := m.all (Nat.ble q.1) && q.2.all (Nat.ble q.1)
  correct xs q := ((prepareMany xs).answers q.1 q.2).symm

#guard deferred.save [7,3,5] == some 3 && deferred.save [] == none

-- A summary works for every question, not just the thresholds that
-- happened to occur during a run.
example (lo : Nat) (tail : List Nat) :
    ([7,3,5] ++ tail).all (Nat.ble lo) = ([3] ++ tail).all (Nat.ble lo) :=
  ((prepareMany [7,3,5]).complete (prepareMany [3])).mp rfl lo tail
example (xs : List Nat) (tail : KExpr) (lo : Nat) :
    CicDefEq {} (source xs lo (.head (.blocked tail)))
      (((prepareMany xs).family {} lo).residual tail) :=
  ((prepareMany xs).family {} lo).correct tail

-- A source proof by induction cannot turn an unknown tail into a
-- definitional truth. A rejection, on the other hand, needs no slot.
example (tail : List Nat) : tail.all (Nat.ble 0) = true :=
  List.all_eq_true.mpr fun x _ => Nat.ble_eq.mpr (Nat.zero_le x)
private def x := KExpr.fvar (.mkSimple "xs")
private def y := KExpr.fvar (.mkSimple "ys")
#guard ((prepareMany []).schedule {} 0 7).keys == [7]
#guard (OpenDecision.compareValues {} 16 (all .zero ty x (predicate 0)) (bool true)).isNone
#guard ((prepareMany []).schedule {} (2^130) 7).keys == [7]
#guard ((prepareMany [2^130]).schedule {} (2^130+1) 7).keys.isEmpty

-- One preparation, 64 different demands and two incompatible completions.
private def many : Option Nat := do
  let p := prepareMany [88,90,31,45]
  let mut s ← Network.declare? {} 7
  for lo in [:64] do
    s ← s.submit? ((p.schedule {} lo 7).job (bool (lo ≤ 31)))
  let cut := s.run 128
  guard (cut.turns == 32 && (cut.watchers 7).length == 32 && cut.ready.isEmpty)
  let high := (← cut.set? 7 (quoteList [31])).run 128
  let low := (← cut.set? 7 (quoteList [0])).run 128
  for lo in [:64] do
    let a := p.schedule {} lo 7
    let expected := bool (lo ≤ 31)
    guard ((cut.supported? lo a expected).isSome == (lo > 31))
    guard ((high.supported? lo a expected).isSome)
    guard ((low.supported? lo a expected).isSome == (lo > 31 || lo == 0))
  guard ((cut.store.value? 7).isNone && (high.supported? 0 (p.schedule {} 1 7) (bool true)).isNone)
  return high.turns

#guard many == some 64

private def table := KName.mkSimple "table"
private def alt := KName.mkSimple "alt"
private def decl (n : KName) (ns : List Nat) : KDecl :=
  .defn n [] (.app (.const (.mkSimple "List") [.zero]) ty) (quoteList ns) none
private def env : KEnv := {decls := [decl table [8,3,5], decl alt [8,2,5]]}
private def ask (n : KName) (lo : Nat) (tail : KExpr) :=
  all .zero ty (append .zero ty (.const n []) tail) (predicate lo)
private def live (lo : Nat) (tail : KExpr) := all .zero ty tail (predicate lo)
private def pair (a b : KExpr) := KExpr.app (.app (.fvar (.mkSimple "f")) a) b
private def cmp (a b : KExpr) :=
  OpenDecision.compareValues env 8 (pair (ask table 4 x) a) (pair (bool false) b)

-- A rejecting question followed by a passing one, at the boundary.
-- Changing the name, threshold, suffix or predicate must not replay an
-- old answer. Missing or exhausted work is inconclusive.
#guard cmp (ask table 3 y) (live 3 y) == some true
#guard cmp (ask table 3 y) (bool false) == none
#guard cmp (all .zero ty (append .zero ty (.const table [.zero]) y) (predicate 3)) (live 3 y) == none
#guard cmp (all .zero ty (append .zero ty (.const table []) x) (.app Prim.ble.head y)) (bool false) == none
#guard (evalWithMemo env 8 false none (ask table 4 x)).2.isNone
#guard (evalWithMemo env 8 true none (ask table 4 x)).2.any fun m =>
  m.key == .const table [] && m.bound == some 3 &&
  reifyNbe (evalWithMemo env 8 false (some m) (ask table 3 y)).1.val == live 3 y &&
  reifyNbe (evalWithMemo env 8 false (some m) (ask table 3 x)).1.val == live 3 x
#guard cmp (ask table 3 y) (live 3 x) == none
#guard cmp (ask table 3 y) (live 2 y) == none
#guard cmp (ask alt 3 y) (live 3 y) == none
#guard cmp (ask alt 3 y) (bool false) == some true
#guard cmp (ask (.mkSimple "missing") 4 x) (bool false) == none
#guard cmp (all .zero ty (append .zero ty (.const table []) y) x) (bool false) == none
#guard OpenDecision.compareValues env 0 (ask table 4 x) (bool false) == none
#guard OpenDecision.compareValues env 8 (pair (live 3 y) (bool false))
  (pair (ask table 3 y) (ask table 4 x)) == some true

#print axioms Prepared.complete
#print axioms Prepared.answers
#print axioms Prepared.sound
#print axioms OpenDecision.compareValues_sound
end Sinter.Jit.OpenFamilyTest
