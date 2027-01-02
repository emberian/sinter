-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationConcat

/-! The initial state is supplied by the caller. The same table
    is read twice at different indices, including an empty row. -/
set_option autoImplicit false
set_option Elab.async false
namespace ConcatLoopTest
open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation.Concat

def fragments := #["A", "😀", "", "λ", "Ωa"]
def render (i j : Fin fragments.size) := fragments[i] ++ fragments[j]

def digest : Nat → Nat → Nat
  | 0,s => s
  | n+1,s =>
    let i : Fin fragments.size := ⟨n%5, by change n%5 < 5; omega⟩
    let j : Fin fragments.size := ⟨s%5, by change s%5 < 5; omega⟩
    let t := (render i j).foldl (fun z ch => (z*5+ch.toNat)%113) s
    digest n (t+n)

-- The syntactic presence of a loop and a fold is insufficient. A
-- nonidentity base or work after the recursion breaks the contract.
def differentBase : Nat → Nat → Nat
  | 0,s => s+1
  | n+1,s =>
    let i : Fin fragments.size := ⟨n%5, by change n%5 < 5; omega⟩
    differentBase n ((render i i).foldl (fun z ch => (z*5+ch.toNat)%113) s)

def after : Nat → Nat → Nat
  | 0,s => s
  | n+1,s =>
    let i : Fin fragments.size := ⟨n%5, by change n%5 < 5; omega⟩
    after n ((render i i).foldl (fun z ch => (z*5+ch.toNat)%113) s) + 1

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``digest | failure
  let rule := ObservationConcat.loopStrategy
  let (v,h) ← rule.plan d
  let .lam _ _ (.lam _ _ (.letE _ _ array rest _) _) _ := v
    | throwError "table missing outside both dimensions"
  unless array.isAppOf ``List.toArray && rest.isAppOf ``Nat.rec &&
      !(rest.find? (·.isAppOf ``List.toArray)).isSome &&
      (rest.find? (·.isAppOf ``packed)).isSome do
    throwError "expected one shared literal table and direct countdown"
  addAndCompile (.defnDecl {name := `ConcatLoopTest.prepared,type := d.type, levelParams := [],value := v,hints := .abbrev,safety := .safe})
  let type ← mkEq (mkConst d.name) (mkConst `ConcatLoopTest.prepared)
  addDecl (.thmDecl {name := `ConcatLoopTest.link,levelParams := [],type,value := h})
  for name in [``differentBase,``after] do
    let .defnInfo bad ← getConstInfo name | failure
    unless rule.candidate (← getEnv) bad do throwError "test failed to reach challenge"
    if (← observing? (rule.plan bad)).isSome then throwError "unexpected rewrite of {name}"

example : digest = prepared := link
#guard (List.range 64).all fun n =>
  [0,1,2,13,19,113,2^72].all fun z => digest n z == prepared n z
end ConcatLoopTest
