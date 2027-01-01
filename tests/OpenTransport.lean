-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenDecision

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.OpenTransportTest
open Frontend Term OpenNbe NatPrefix

-- Independent source-level specification with unrelated input and output
-- universes. This theorem alone would not justify kernel conversion.
example {α : Type} {β : Type 1} {γ : Type 2} (xs : List α) (ys : List β) (tail : List γ)
    (f : α → γ) (g : β → γ) (same : xs.length = ys.length) :
    (xs.map f ++ tail).length = (ys.map g ++ tail).length := by simp [same]

-- A single proof of the known segment supports every mapper, every
-- payload and every continuation on the same still-unobserved tail.
theorem shared {env : KEnv} {u v : KLevel} {xs : KExpr} {n : Nat}
    (p : Spine.Segment env u xs n none) (a b f g tail : KExpr) :
    CicDefEq env
      (listLen v b (append v b (listMap u v a b f xs) tail))
      (listLen v b (append v b (listMap u v a b g xs) tail)) := by
  have h (funct : KExpr) := ((p.map v a b funct).join (.stop tail) b).length b
  exact .trans (h f) (.symm (h g))

private def f := KExpr.fvar (.mkSimple "f")
private def g := KExpr.fvar (.mkSimple "g")
private def xs := KExpr.fvar (.mkSimple "xs")
private def ys := KExpr.fvar (.mkSimple "ys")
private def table := KName.mkSimple "table"
private def data := KExpr.const table []
private def env : KEnv := {decls := [.defn table [] (.app (.const (.mkSimple "List") [.zero]) ty)
  (quoteList (List.range 96)) none]}
private def join := append .zero ty
private def map := listMap .zero .zero ty ty
private def len := listLen .zero ty
private def wrap (x : KExpr) := KExpr.proj (.mkSimple "Box") 0 (.app (.fvar (.mkSimple "h")) x)
private def compare := OpenDecision.compareValues env 64

private def lhs := len (join (map f (join data data)) (join data xs))
private def rhs := len (join (map g data) (join (join data data) xs))

#guard !openNbeEq env 16 lhs rhs
#guard compare lhs rhs == some true
#guard compare (wrap lhs) (wrap rhs) == some true
#guard compare (.app (.app f lhs) lhs) (.app (.app f rhs) rhs) == some true
#guard compare (.app (.app f lhs) lhs) (.app (.app f rhs) (len ys)) != some true
#guard compare (len (map f data)) (nat 96) == some true
#guard compare (len (cons .zero ty f (map g data))) (nat 97) == some true
#guard compare (len (map f data)) (nat 95) != some true
#guard compare (len (join (map f data) xs)) (len (join (map g data) ys)) == none
#guard compare (len (map f (join data xs))) (len (map g (join data xs))) == none
#guard compare (len (join xs data)) (len xs) == none
#guard compare (len (join data xs)) (len xs) == none
#guard compare (len (.const table [.zero])) (nat 96) != some true
#guard (Spine.prove? env 0 lhs rhs).isNone
#guard (Spine.prove? env 16 (listLen (.succ .zero) ty (quoteList [1,2])) (nat 2)).isNone
private def listTy := KExpr.app (.const (.mkSimple "List") [.zero]) ty
private def unknownAppend := KExpr.mkApps
  (.const (.mkStr2 "HAppend" "hAppend") [.zero,.zero,.zero])
  [listTy,listTy,listTy,.fvar (.mkSimple "instance"),data,xs]
#guard (Spine.prove? env 16 (len unknownAppend) (len (join data xs))).isNone

private def counter (i : Nat) := KExpr.lam (.mkSimple "n") ty
  (.lam (.mkSimple "x") ty (succ (.bvar i)))
private def fold (i z : Nat) := listFold .zero .zero ty ty (counter i) (nat z)
#guard compare (fold 1 0 (map f data)) (len data) == some true
#guard compare (fold 1 7 (join data xs)) (fold 1 103 xs) == some true
#guard compare (fold 1 7 (join data xs)) (fold 1 103 ys) == none
#guard compare (fold 1 7 (join data xs)) (fold 1 104 xs) == none
#guard (Spine.prove? env 16 (fold 0 0 data) (len data)).isNone
#guard compare (fold 0 0 (map f data)) (len data) != some true

-- Nonempty universe substitutions and unsupported bodies stay on the
-- original delta discipline. A declaration name is not a proof.
private def alias := KName.mkSimple "Alias"
private def param := KName.mkSimple "u"
private def paramEnv : KEnv := {decls := [.defn alias [param] (.sort (.succ (.param param)))
    (.sort (.param param)) none]}
#guard (body? paramEnv alias [.zero]).any (fun d => d.value == .sort .zero)
#guard (body? paramEnv alias []).isNone
#guard (body? env alias []).isNone

#print axioms shared
#print axioms Spine.Segment.fold
#print axioms OpenDecision.compareValues_sound
end Sinter.Jit.OpenTransportTest
