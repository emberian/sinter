-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenHoles

set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Holes.Test
open Frontend Term

private def a := KName.mkSimple "a"
private def b := KName.mkSimple "b"
private def c := KName.mkSimple "c"
private def ty := KExpr.const (.mkSimple "Nat") []
private def initial : Store := {}
private def base := (initial.declare 8 [a,b]).get (by decide +kernel)
private def solve (e : KExpr) := base.assign 8 e

-- The same local may be in scope for one hole and forbidden to another.
#guard (initial.declare 7 [a,a]).isNone
#guard (initial.assign 7 (nat 0)).isNone
#guard base.allowed? 8 == some [a,b] && (base.value? 8).isNone
#guard (base.declare 8 []).isNone
#guard (solve (.fvar c)).isNone
#guard (solve (.bvar 0)).isNone
#guard (solve (.app (.fvar a) (.proj b 0 (.fvar c)))).isNone
#guard (solve (.lam c ty (.fvar c))).isNone
#guard (solve (.lam c ty (.bvar 1))).isNone
#guard (solve (.forallE a (.bvar 0) (.bvar 0))).isNone
#guard (solve (.letE a ty (.bvar 0) (.bvar 0))).isNone
#guard (solve (.letE a ty (.fvar a) (.bvar 0))).isSome
#guard (solve (.forallE a ty (.bvar 0))).isSome

-- The occurrence replaces a by an outer binder, b by the free a.
-- Two further binders with the same display name cannot capture either.
private def expr : KExpr :=
  .lam a ty (.letE a ty (.fvar a) (.app (.bvar 1) (.app (.fvar a) (.fvar b))))
private def bound := (solve expr).get (by decide +kernel)
private def args : List (KName × KExpr) := [(a,.bvar 0),(b,.fvar a)]
private def result : KExpr :=
  .lam a ty (.letE a ty (.bvar 1) (.app (.bvar 1) (.app (.bvar 2) (.fvar a))))
#guard (base.instantiate? 8 [a] 1 args).isNone
#guard bound.instantiate? 8 [a] 1 args == some result
#guard scopedAt [a] 1 result && !(scopedAt [a] 0 result)
#guard (bound.instantiate? 8 [a] 0 args).isNone
#guard (bound.instantiate? 8 [b] 1 args).isNone
#guard (bound.instantiate? 8 [a] 1 args.reverse).isNone
#guard (bound.instantiate? 8 [a] 1 args.tail).isNone

-- Rollback restores availability, invalidates a declaration from the
-- abandoned path and does not pick up the sibling's solution.
private def fork := (bound.declare 9 [c]).get (by decide +kernel)
#guard (bound.assign 8 (nat 0)).isNone && fork.value? 8 == some expr
#guard (fork.assign 9 (.fvar a)).isNone && (fork.assign 9 (.fvar c)).isSome
#guard (base.assign 9 (.fvar c)).isNone && (base.value? 8).isNone
#guard (solve (nat 1)).any (fun s =>
  s.value? 8 == some (nat 1) && bound.value? 8 == some expr &&
  (s.instantiate? 8 [a] 1 args.tail).isNone)

-- Instantiate into a real open term. The solution is still a function
-- of its occurrence arguments. No equality between a rigid variable
-- and an arbitrary term has been used.
private def total : KExpr := bin .add (.fvar a) (.fvar b)
#guard (solve total).any fun s =>
  match s.instantiate? 8 [] 0 [(a,nat 19),(b,nat 23)] with
  | some t => reifyNbe (openNbe {} 8 t) == nat 42
  | none => false

#print axioms scoped_embed
#print axioms Store.value_scoped
#print axioms Store.instantiate_scoped
#print axioms Store.assigned
#print axioms Store.unchanged
end Sinter.Jit.OpenNbe.Holes.Test
