-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.TypedCore

/-! A single extra node in an unused type field exhausts the whole-record
    budget. It must not disable projection of a small, independent method. -/
set_option autoImplicit false
namespace MethodProjectionBudget
open Sinter.Frontend Sinter.Frontend.TypedCore

private def ref (n : KName) := KExpr.const n []
private def owner := KName.mkSimple "Ops"
private def ctor := owner.str "mk"
private def inst := KName.mkSimple "methods"
private def nat := ref (.mkSimple "Nat")
private def pi := KExpr.forallE .anonymous
private def signature :=
  pi (pi nat nat) (pi (.sort (.succ .zero)) (ref owner))
private def record : KDecl :=
  .indBlock [⟨owner,[],.sort (.succ (.succ .zero)),[owner],[ctor],0,0,false,0⟩]
    [⟨ctor,[],signature,owner,0,0,2⟩] []
private def env (v : KExpr) (ext : Option String := none) (tag : KName := owner) : CompileEnv :=
  CompileEnv.indexed {decls := [record,.defn inst [] (ref tag) v ext]}

private def add (a b : KExpr) := KExpr.mkApps (ref (.mkStr2 "Nat" "add")) [a,b]
private def tree : Nat → KExpr
  | 0 => .lit (.natVal 0)
  | n+1 => let x := tree n; add x x
private def fringe : Nat → KExpr
  | 0 => tree 1
  | n+1 => add (fringe n) (tree (n+2))

private def point := KExpr.lam .anonymous nat (.bvar 0)
private def pack (method tag : KExpr) :=
  KExpr.mkApps (ref ctor) [method,.app (ref (.mkSimple "Fin")) tag]
private def small := pack point (.app (ref (.mkStr2 "Nat" "succ")) (fringe 9))
private def large := pack point (.letE .anonymous nat (fringe 9) (.lit (.natVal 1)))
private def request := KExpr.proj owner 0 (ref inst)

#guard projectionBudget small 8192 == 1
#guard projectionBudget large 8193 == 1
#guard (concreteWith? true (env small) owner (ref inst)).isSome
#guard (concreteWith? true (env large) owner (ref inst)).isNone
#guard (reduceProjection? (env large) request).isNone
#guard methodClosure? (env small) request == some point
#guard methodClosure? (env large) request == some point
#guard reduceProjectionWith? true (env large) (.app request (.bvar 7)) == some (.bvar 7)
#guard (methodClosure? (env large) (.app request (.bvar 7))).isNone

-- A selected large method still cannot be exposed. A shared discarded
-- tree must be skipped even when its logical size is exponential.
private def giant := pack point (tree 30)
#guard methodClosure? (env giant) request == some point
#guard (methodClosure? (env (pack (.lam .anonymous nat (tree 12)) (tree 0))) request).isNone
#guard (methodClosure? (env (.letE .anonymous nat (tree 12) small)) request).isNone
#guard (methodClosure? (env (.app (ref ctor) point)) request).isNone
#guard (methodClosure? (env (.app large point)) request).isNone
#guard (methodClosure? (env large (some "external")) request).isNone
#guard (methodClosure? (env large none (.mkSimple "Other")) request).isNone

private def view (ops : OpLookup := {}) (aliases : AliasIndex := .empty) :=
  (env large).methodView ops aliases
#guard (methodClosure? (view {} (.single inst owner)) request).isNone
#guard (methodClosure? (view {implementedBy := fun _ => some owner}) request).isNone
#guard (methodClosure? (view {hasBody := (· == inst.str "_unsafe_rec")}) request).isNone
#guard (methodClosure? (view {foreignSlots := [(inst,3)]}) request).isNone
#guard methodClosure? (view {} (.single (.mkSimple "other") owner)) request == some point

end MethodProjectionBudget
