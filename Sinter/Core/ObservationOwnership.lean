-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Read-only decisions before consuming an owner

A partial transition first checks a guard and then inspects an optional
value. Only a successful read can demand the update. Moving the observer
inside both choices lets each path use the incoming state differently.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Ownership

/-- Both failures are retained. The success observer can be a recursive
    continuation with a completely different use of the state. -/
theorem transport {α β σ : Type} (consume : Option β → σ)
    (stop : Prop) (dec : Decidable stop) (read : Option α) (update : α → β) :
    consume (@ite _ stop dec none
      (@Option.casesOn α (fun _ => Option β) read none (fun x => some (update x)))) =
    @ite _ stop dec (consume none)
      (@Option.casesOn α (fun _ => σ) read (consume none) (fun x => consume (some (update x)))) := by
  by_cases h : stop <;> cases read <;> simp [h]

end Sinter.Core.Observation.Ownership
