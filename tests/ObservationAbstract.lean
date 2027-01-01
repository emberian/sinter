-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAbstract

set_option autoImplicit false
namespace AbstractTest
open Lean Meta Elab Command Sinter.Elab

private theorem guardProof (x : Nat) : x = x :=
  Classical.choice (show Nonempty (x = x) from ⟨rfl⟩)

def charge (x : Nat) (_ : x = x) : Nat := if x % 2 == 0 then 18 else 7
def fee (x : Nat) := charge x (guardProof x)
def tariff (x : Nat) := if x % 3 == 0 then fee (x % 4) else 5

abstract_observation tariff as dispatch
example : tariff = dispatch := dispatch_link
#guard (List.range 50).all fun n => tariff n == dispatch n

-- The same local statement works with a different provider for the
-- source's proof. Instantiating it by reflexivity keeps choice out.
theorem alternative :
    (fun x : Nat => if x % 3 == 0 then charge (x % 4) rfl else 5) = dispatch :=
  dispatch_local (fun _ => rfl)

noncomputable def needsChoice : Nat :=
  Classical.choice (show Nonempty Nat from ⟨5⟩)

private def mustFail (src : Name) (v pf : Expr) (reason : String) : MetaM Unit := do
  let dst := `AbstractTest.rejected
  let accepted ← try
    ObservationAbstract.replay src dst v pf
    pure true
  catch ex =>
    unless (← ex.toMessageData.toString).contains reason do throw ex
    pure false
  if accepted then throwError "unexpected abstract rewrite"
  let env ← getEnv
  for n in [dst,dst.appendAfter "_local",dst.appendAfter "_link"] do
    if env.contains n then throwError "leaked rejected declaration {n}"

run_cmd liftTermElabM do
  let env ← getEnv
  let localAxs ← collectAxioms ``dispatch_local
  unless localAxs.all (fun a => a == ``propext || a == ``Quot.sound) do
    throwError "local proof unexpectedly uses {localAxs}"
  if (← collectAxioms ``alternative).contains ``Classical.choice then
    throwError "substituting a constructive witness still inherited choice"
  unless (← collectAxioms ``dispatch_link).contains ``Classical.choice do
    throwError "expected the original source dependency"
  if ((Compiler.CSimp.ext.getState env).map.find? ``tariff).isSome then
    throwError "abstract observation installed a rule"
  let .defnInfo src ← getConstInfo ``tariff | throwError "missing source"
  let (v,pf) ← ObservationSelector.plan src
  let ty ← inferType pf
  -- A genuinely new choice in a proof of the very same equality
  -- must fail even though the source already depends on choice.
  let hidden ← mkAppM ``Classical.choice #[← mkAppM ``Nonempty.intro #[pf]]
  mustFail ``tariff v hidden "forbidden axiom Classical.choice"
  mustFail ``tariff v (← mkSorry ty true) "forbidden axiom sorryAx"
  let x := mkConst ``needsChoice
  mustFail ``needsChoice x (← mkEqRefl x) "cannot abstract choice-bearing declaration Classical.choice"
  -- The source may not use custom axioms, even for discarded proofs.
  withoutModifyingEnv do
    addDecl (.axiomDecl {name := `customFact, levelParams := [], type := mkConst ``True, isUnsafe := false})
    let body := mkApp (mkLambda `h .default (mkConst ``True) (mkNatLit 0)) (mkConst `customFact)
    addDecl (.defnDecl {name := `customSource, levelParams := [], type := mkConst ``Nat,
                        value := body, hints := .abbrev, safety := .safe})
    mustFail `customSource (mkNatLit 0) (← mkEqRefl (mkNatLit 0)) "forbidden axiom customFact"

end AbstractTest
