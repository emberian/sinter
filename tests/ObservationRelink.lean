-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationRelink

set_option autoImplicit false
namespace RelinkTest
open Lean Meta Elab Command Sinter.Elab.ObservationRelink

def initial (x : Nat) := ([x,1] : List Nat).foldl (· + ·) 0
def intermediate (x : Nat) := Nat.succ x
def finalValue (x : Nat) := x + 1
theorem fold_ok : initial = intermediate := by funext x; simp [initial,intermediate]
theorem increment_ok : intermediate = finalValue := rfl

def pair (x : Nat) := initial x + intermediate x
def loop : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => loop n ((s + pair n) % 997)
def shifted (x : Nat) := (List.range 3).map (fun i => pair (i+x))
def entry (x : Nat) := loop x (shifted x).length

-- Both cuts must apply to the original body simultaneously. The
-- generated pair is shared by the two callers, including a loop step.
run_cmd liftTermElabM do
  relink ``entry `RelinkTest.newEntry #[
    (``initial,``intermediate,``fold_ok),(``intermediate,``finalValue,``increment_ok)]
  relink ``initial `RelinkTest.direct #[(``initial,``intermediate,``fold_ok)]
example : entry = newEntry := newEntry_link
example : initial = direct := direct_link
example : direct 8 = 9 := rfl
example : newEntry 5 = 33 := by decide +kernel

private def references (name : Name) : MetaM (Array Name) := do
  let .defnInfo d ← getConstInfo name | throwError "expected definition {name}"
  return d.value.getUsedConstants

run_cmd liftTermElabM do
  let refs ← references ``newEntry.RelinkTest.pair
  unless refs.contains ``intermediate && refs.contains ``finalValue && !refs.contains ``initial do
    throwError "replacement was rewritten or missed"
  for n in [``newEntry.RelinkTest.shifted,``newEntry.RelinkTest.loop._f] do
    unless (← references n).contains ``newEntry.RelinkTest.pair do
      throwError "expected the same shared callee in {n}"
  let .defnInfo d ← getConstInfo ``direct | throwError "missing direct alias"
  unless d.value.isLambda do throwError "lost entry binder"
  for n in [``initial,``intermediate,``entry,``newEntry] do
    if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? n).isSome then
      throwError "relink must not install a replacement"

private theorem inherited : True :=
  Classical.choice (show Nonempty True from ⟨True.intro⟩)
def guarded (x : Nat) : Nat := (fun (_ : True) => x + 1) inherited
theorem guarded_ok : guarded = finalValue := rfl
def observed (x : Nat) := guarded x + 1
run_cmd liftTermElabM do
  relink ``observed `RelinkTest.plain #[(``guarded,``finalValue,``guarded_ok)]
example : observed = plain := plain_link

private theorem extra : intermediate = finalValue :=
  Classical.choice (show Nonempty (intermediate = finalValue) from ⟨rfl⟩)

private def expectFailure (cuts : Array (Name × Name × Name)) (reason : String) : MetaM Unit := do
  let dst := `RelinkTest.rejected
  let success ← try
    relink ``entry dst cuts
    pure true
  catch ex =>
    unless (← ex.toMessageData.toString).contains reason do throw ex
    pure false
  if success then throwError "unexpected success for {reason}"
  for n in [dst,dst.appendAfter "_link",dst ++ ``pair,dst ++ ``loop] do
    if (← getEnv).contains n then throwError "leaked {n}"

run_cmd liftTermElabM do
  unless (← collectAxioms ``plain_link).contains ``Classical.choice do
    throwError "lost source dependency"
  if (← collectAxioms ``plain).contains ``Classical.choice then
    throwError "leaked source dependency into rebuilt caller"
  let cut := (``initial,``intermediate,``fold_ok)
  expectFailure #[] "empty replacement set"
  expectFailure #[cut,cut] "duplicate source"
  expectFailure #[(``intermediate,``finalValue,``extra)] "forbidden axiom Classical.choice"
  -- The two types are definitionally equal, but the endpoints must be exact.
  expectFailure #[(``initial,``finalValue,``fold_ok)] "expected RelinkTest.initial"
  expectFailure #[cut,(``guarded,``finalValue,``guarded_ok)] "unreached change"
  withoutModifyingEnv do
    let ty ← mkEq (mkConst ``intermediate) (mkConst ``finalValue)
    addDecl (.axiomDecl {name := `rogue,levelParams := [],type := ty,isUnsafe := false})
    addDecl (.thmDecl {name := `badLink,levelParams := [],type := ty,value := mkConst `rogue})
    expectFailure #[(``intermediate,``finalValue,`badLink)] "forbidden axiom rogue"

end RelinkTest
