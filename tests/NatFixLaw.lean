-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.NatFix
import Lean

set_option autoImplicit false
namespace NatFixLaw
open Sinter.Core.NatFix

-- Pass the induction hypothesis directly, with no eta wrapper to
-- manufacture its second closure position. Tested through Sinter.
universe u v
noncomputable def natWorker {α : Sort u} {motive : α → Sort v}
    (h : α → Nat) (F : (x : α) → ((y : α) → h y < h x → motive y) → motive x)
    (x : α) : motive x :=
  Acc.rec (motive := fun x _ => motive x) (fun x _ ih => F x ih) ((measure h).wf.apply x)

example : @WellFounded.Nat.fix.{u,v} = @natWorker.{u,v} := correct

noncomputable def direct (n : Nat) : Nat :=
  natWorker (motive := fun _ => Nat) (fun x => x)
    (fun x f => if h : x < 10 then 1 else 1 + f (x/10) (by omega)) n

-- Unlike the time to compute the whole output, the length query can
-- keep only a count. The evidence of descent is arbitrary.
variable (smaller : ∀ x : Nat, ¬ x < 10 → x / 10 < x)

def digits (x : Nat) (f : (y : Nat) → y < x → List Nat) :=
  if hx : x < 10 then [x] else (x % 10) :: f (x / 10) (smaller x hx)
def width (x : Nat) (f : (y : Nat) → y < x → Nat) :=
  if hx : x < 10 then 1 else (f (x / 10) (smaller x hx)).succ

theorem digitCount (x : Nat) :
    (WellFounded.Nat.fix (motive := fun _ => List Nat) id (digits smaller) x).length =
      worker (motive := fun _ => Nat) id (width smaller) x := by
  apply observe (A := fun _ => List Nat) (B := fun _ => Nat)
    id (digits smaller) (width smaller) (fun _ xs => xs.length) _ x
  intro k f g ih
  unfold digits width
  split
  · rfl
  · rename_i hk
    exact congrArg Nat.succ (ih _ (smaller k hk))

-- Equal measures do not authorize sharing answers at distinct inputs.
def tag (x : Nat × Bool) (_ : (y : Nat × Bool) → y.1 < x.1 → Bool) := x.2
example : worker (motive := fun _ => Bool) Prod.fst tag (0,true) ≠
          worker (motive := fun _ => Bool) Prod.fst tag (0,false) := by
  rw [← correct, WellFounded.Nat.fix_eq, WellFounded.Nat.fix_eq Prod.fst tag (0,false)]
  intro bad
  cases bad

-- A dependent result may itself be called later.
def dep (x : Nat) (_ : (y : Nat) → y < x → Bool → Fin (y+1)) :
    Bool → Fin (x+1) := fun _ => ⟨x,Nat.lt_succ_self x⟩
example : WellFounded.Nat.fix (motive := fun y => Bool → Fin (y+1)) id dep =
    worker (motive := fun y => Bool → Fin (y+1)) id dep := by rw [correct]

open Lean in
run_cmd do
  for decl in [``correct, ``observe, ``digitCount] do
    let axs ← collectAxioms decl
    unless axs.all (fun n => n == ``Quot.sound) do
      throwError "{decl} unexpectedly uses {axs}"

end NatFixLaw
