-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Demand-driven recursion on a natural measure

The kernel definition of `WellFounded.Nat.fix` builds an iterator with
`h x + 1` steps. Under strict evaluation this can build a long chain of
closures even if the client only asks about a handful of smaller inputs.
Accessibility supplies the very same recursive answers on demand. The
proof below is polymorphic in the entire client, including its motive.

These are source laws. The native representation of the recursive
callback, including the erased decrease proof, is a further obligation.
-/
set_option autoImplicit false

namespace Sinter.Core.NatFix
universe u v w

/-- Preserve the two input positions of the recursion callback. In
    particular `hy` still has a proposition as its type. -/
noncomputable def worker {α : Sort u} {motive : α → Sort v}
    (h : α → Nat) (F : (x : α) → ((y : α) → h y < h x → motive y) → motive x)
    (x : α) : motive x :=
  Acc.rec (motive := fun x _ => motive x)
    (fun x _ ih => F x (fun y hy => ih y hy)) ((measure h).wf.apply x)

/-- Equality at the polymorphic function type also covers partial use.
    No equations about the particular measure or client are assumed. -/
theorem correct : @WellFounded.Nat.fix.{u,v} = @worker.{u,v} := by
  funext α motive h F x
  suffices aux : ∀ (a : α) (ha : Acc (fun y x => h y < h x) a),
      WellFounded.Nat.fix h F a =
        Acc.rec (motive := fun x _ => motive x) (fun x _ ih => F x (fun y hy => ih y hy)) ha from
    aux x ((measure h).wf.apply x)
  intro z hz
  induction hz with
  | intro x _ ih =>
    rw [WellFounded.Nat.fix_eq]
    exact congrArg (F x) (funext (fun y => funext (fun a => ih y a)))

/-- Transport an observation across the recursive calls themselves.
    A step only has to work on inputs where earlier answers are related.
    The new step can discard, duplicate, or reorder recursive requests.
    This law concerns pure results and does not give a cost bound. -/
theorem observe {α : Sort u} {A : α → Sort v} {B : α → Sort w}
    (h : α → Nat)
    (F : (x : α) → ((y : α) → h y < h x → A y) → A x)
    (G : (x : α) → ((y : α) → h y < h x → B y) → B x)
    (read : (x : α) → A x → B x)
    (step : ∀ (x : α) (f : (y : α) → h y < h x → A y) (g : (y : α) → h y < h x → B y),
      (∀ y hy, read y (f y hy) = g y hy) → read x (F x f) = G x g)
    (x : α) : read x (WellFounded.Nat.fix h F x) = worker h G x := by
  rw [← correct]
  induction (measure h).wf.apply x with
  | intro x _ ih =>
    rw [WellFounded.Nat.fix_eq, WellFounded.Nat.fix_eq h G]
    exact step x _ _ ih

end Sinter.Core.NatFix
