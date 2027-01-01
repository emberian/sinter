-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationLibrary

set_option autoImplicit false
namespace LibraryTest
open Lean Sinter.Elab.ObservationLibrary

def fetch (i n : Nat) := if i < n then i else 0
def valid (i n : Nat) : Prop := i < n

@[sinter_offer] theorem readValid (i n : Nat) (h : valid i n) : fetch i n = i :=
  ite_eq_left h

@[sinter_offer] theorem readEmpty (i : Nat) : fetch i 0 = 0 := by simp [fetch]

attribute [sinter_offer] readEmpty

@[sinter_supply] theorem validSelf (i : Nat) : valid i (i+1) := Nat.lt_succ_self i

@[sinter_supply] theorem validMore (i n : Nat) (h : valid i n) : valid i (n+1) :=
  Nat.lt_succ_of_lt h

run_cmd do
  let env ← getEnv
  unless offers env ``fetch == #[``readEmpty,``readValid] do throwError "offer order or duplication"
  unless supplies env ``valid == #[``validMore,``validSelf] do throwError "supplier order"
  unless (supplies env ``fetch).isEmpty && (offers env ``valid).isEmpty do
    throwError "confused offer and supplier"
  unless metadata? env ``readValid == some ⟨.offer,``readValid,``fetch,3,1,2⟩ do
    throwError "offer metadata"
  unless metadata? env ``validMore .supply == some ⟨.supply,``validMore,``valid,3,1,2⟩ do
    throwError "supply metadata"
  unless head? (mkMData {} (mkConst ``fetch)) == some ``fetch do
    throwError "metadata should not change the key"
  unless (head? (mkBVar 0)).isNone do throwError "unexpected wildcard head"

theorem localOnly (n : Nat) : fetch 0 n = 0 := by unfold fetch; split <;> rfl
section
attribute [local sinter_offer] localOnly
run_cmd do
  unless (offers (← getEnv) ``fetch).size == 3 do throwError "missing local"
end

run_cmd do
  unless (offers (← getEnv) ``fetch).size == 2 do throwError "local escaped"

theorem notAnEquation (i : Nat) : valid i (i+1) := validSelf i
theorem wildcard (x : Nat) : x = x := rfl
theorem ambiguous (x y : Nat) (h : fetch x x = y) : fetch x x = y := h
theorem missingSupply (i k : Nat) (h : valid k i) : valid 0 (i+1) :=
  Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) h)

/-- error: Sinter offer LibraryTest.notAnEquation must conclude with an equality -/
#guard_msgs in
attribute [sinter_offer] notAnEquation
/-- error: Sinter rule LibraryTest.wildcard needs a constant at the head of its pattern -/
#guard_msgs in
attribute [sinter_offer] wildcard
/-- error: Sinter rule LibraryTest.ambiguous cannot infer parameter y from its pattern -/
#guard_msgs in
attribute [sinter_offer] ambiguous
/-- error: Sinter rule LibraryTest.missingSupply cannot infer parameter k from its pattern -/
#guard_msgs in
attribute [sinter_supply] missingSupply
/-- error: Sinter requires a theorem for LibraryTest.fetch -/
#guard_msgs in
attribute [sinter_supply] fetch

-- Manufacture invalid evidence only in a disposable environment. Neither
-- the fabricated theorem nor the underlying axiom goes into the test olean.
set_option warningAsError false in
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let type := (← getConstInfo ``readEmpty).type
  let witness := `LibraryTest.invalid
  let assumptionName := `LibraryTest.assumeRule
  for direct in [true,false] do
    withoutModifyingEnv do
      let value ← if direct then Meta.mkSorry type true else do
        addDecl (.axiomDecl {name := assumptionName, type, levelParams := [], isUnsafe := false})
        pure (mkConst assumptionName)
      addDecl (.thmDecl {name := witness, type, value, levelParams := []})
      let bad ← try
        registerOffer witness
        pure false
      catch ex =>
        let message ← ex.toMessageData.toString
        pure (message.contains "forbidden axiom" &&
          message.contains (if direct then "sorryAx" else assumptionName.toString))
      unless bad && (metadata? (← getEnv) witness).isNone do
        throwError "invalid proof reached the library or failed unexpectedly"
  unless !(← getEnv).contains witness && !(← getEnv).contains assumptionName do
    throwError "negative tests leaked fabricated declarations"

namespace Trial
attribute [scoped sinter_offer] localOnly
end Trial

section
open scoped Trial
run_cmd do
  unless (offers (← getEnv) ``fetch).size == 3 do throwError "scoped entry not live"
end

run_cmd do
  let env ← getEnv
  unless count env .offer == 2 && count env .supply == 2 do throwError "unexpected live entries"

end LibraryTest
