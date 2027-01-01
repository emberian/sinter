-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenPattern

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Sinter.Jit.OpenPatternTest
open Frontend Term OpenNbe Holes Pattern

private def x := KName.mkSimple "x"
private def y := KName.mkSimple "y"
private def z := KName.mkSimple "z"
private def ty := NatPrefix.ty
private def initial : Store := (({} : Store).declare 0 [x,y]).getD {}
private def atTwo : Occurrence := ⟨0,[.bvar 1,.bvar 0]⟩
private def atThree : Occurrence := ⟨0,[.bvar 0,.bvar 2]⟩

-- In context a,b the equation is F a b = fun x => (a+x)-b.
-- Binder x intentionally shadows the *name* of the first formal.
private def difference (a b : KExpr) : KExpr :=
  .lam x ty (bin .sub (bin .add a (.bvar 0)) b)
private def rhs := difference (.bvar 2) (.bvar 1)
private def solved := solve? initial [] 2 atTwo rhs

#guard solved.any fun s =>
  s.body == difference (.fvar x) (.fvar y) &&
  atTwo.read? s.store [] 2 == some rhs &&
  atThree.read? s.store [] 3 == some (difference (.bvar 1) (.bvar 3)) &&
  (solve? s.store [] 2 atTwo rhs).isNone &&
  (atThree.read? s.store [] 2).isNone

private def replay (o : Occurrence) (args : List Nat) : Option KExpr := do
  let s ← solved
  let e ← o.read? s.store [] args.length
  let wrapped := args.foldr (fun _ b => KExpr.lam z ty b) e
  let call := KExpr.mkApps wrapped ((args ++ [4]).map nat)
  return reifyNbe (OpenNbe.eval {} 128 call).val

theorem weakening :
    replay atTwo [17,9] = some (nat 12) ∧
    replay atThree [9,42,17] = some (nat 12) ∧
    replay atThree [13,42,7] = some (nat 0) := by decide +kernel

-- A pure syntax control, independent of a typing environment. One
-- occurrence mixes a free parameter and an ambient bound variable.
-- The let value sees the old depth, the Pi body sees two extra binders.
private def mixed : Occurrence := ⟨0,[.fvar z,.bvar 0]⟩
private def nested (a b c : KExpr) : KExpr :=
  .letE x ty a (.forallE z ty (.proj x 1 (.app b c)))
private def nestedRhs := nested (.bvar 0) (.fvar z) (.bvar 2)
#guard (solve? initial [z] 1 mixed nestedRhs).any fun s =>
  s.body == nested (.fvar y) (.fvar x) (.fvar y) &&
  atTwo.read? s.store [] 2 == some (nested (.bvar 0) (.bvar 3) (.bvar 2))

-- Escaping the spine, out-of-scope arguments, repeated arguments,
-- non-variable arguments and stale arity all decline.
#guard (solve? initial [x,z] 1 mixed (.fvar x)).isNone
#guard (solve? initial [z] 1 mixed (.bvar 1)).isNone
#guard (solve? initial [] 1 mixed (nat 7)).isNone
#guard (solve? initial [] 1 atTwo (nat 7)).isNone
#guard (solve? initial [] 2 ⟨0,[.bvar 0,.bvar 0]⟩ rhs).isNone
#guard (solve? initial [x] 0 ⟨0,[.fvar x,.fvar x]⟩ (nat 7)).isNone
#guard (solve? initial [] 2 ⟨0,[nat 2,.bvar 0]⟩ rhs).isNone
#guard (solve? initial [] 2 ⟨0,[.bvar 0]⟩ rhs).isNone
#guard (solve? initial [] 2 ⟨8,[.bvar 1,.bvar 0]⟩ rhs).isNone

-- A direct reference under binders is refused before assigning. A rigid
-- fvar whose name looks like an index remains an ordinary rigid parameter.
#guard match probe initial [] 2 atTwo (.lam z (.term ty) (.hole atThree)) with
  | .occurs => true
  | _ => false
#guard (solve? initial [x,y] 0 ⟨0,[.fvar x,.fvar y]⟩ (.fvar x)).isSome

private def waiting : Store :=
  ((initial.declare 1 [x]).bind (·.declare 2 [])).getD {}
private def sum (a b : Rhs) : Rhs :=
  .app (.app (.term Prim.add.head) a) b

private def pending : Rhs :=
  .lam z (.term ty)
    (sum (.hole ⟨1,[.bvar 2]⟩) (sum (.hole ⟨2,[]⟩) (.hole ⟨1,[.bvar 2]⟩)))
private def blockedOn (s : Store) :=
  match probe s [] 2 atTwo pending with
  | .blocked ids => ids
  | _ => []

-- Repeated dependency, branch isolation and a delayed solve.
#guard blockedOn waiting == [1,2]
#guard (waiting.assign 1 (.fvar x)).any fun left =>
  blockedOn left == [2] &&
  (waiting.assign 2 (nat 1)).any fun right =>
    blockedOn right == [1] && blockedOn waiting == [1,2] &&
    (left.assign 2 (nat 1)).any fun both =>
      match probe both [] 2 atTwo pending with
      | .solved v _ r =>
        v == .lam z ty (bin .add (.bvar 2) (bin .add (nat 1) (.bvar 2))) &&
        atTwo.read? r.store [] 2 == some v
      | _ => false

#print axioms Pattern.reapplied
#print axioms Pattern.invert?
end Sinter.Jit.OpenPatternTest
