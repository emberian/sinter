-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationLibrary

/-! A dense table of computed values is an expensive way to answer one
query. In an open caller the query can miss, so computing the payload
directly needs a range proof. The payload remains an arbitrary function. -/
set_option autoImplicit false

namespace Reuse

def lookup (count : Nat) (payload : Nat → Nat) (slot : Nat) : Option Nat :=
  (((List.range count).map payload).drop slot).head?

def Valid (count slot : Nat) : Prop := slot < count

theorem readRange {α : Type} (payload : Nat → α) (base count slot : Nat) (h : slot < count) :
    (((List.range' base count).map payload).drop slot).head? = some (payload (base + slot)) := by
  induction slot generalizing base count with
  | zero =>
    cases count with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n => rw [List.range'_succ, List.map_cons, List.drop_zero, List.head?_cons, Nat.add_zero]
  | succ slot ih =>
    cases count with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ n =>
      rw [List.range'_succ, List.map_cons, List.drop_succ_cons, ih _ _ (Nat.lt_of_succ_lt_succ h),
        Nat.add_right_comm base 1 slot]
      rfl

/-- Keep the slot in a let so a payload using its argument twice
    does not duplicate the caller's index computation. -/
@[sinter_offer] theorem lookup_valid (count : Nat) (payload : Nat → Nat) (slot : Nat)
    (h : Valid count slot) : lookup count payload slot = (let i := slot; some (payload i)) := by
  unfold lookup
  rw [List.range_eq_range', readRange payload 0 count slot h, Nat.zero_add]

@[sinter_supply] theorem validWrap (n x : Nat) : Valid (n+1) (x % (n+1)) :=
  Nat.mod_lt _ (Nat.succ_pos _)

@[sinter_supply] theorem validNext (n i : Nat) (h : Valid n i) : Valid (n+1) (i+1) :=
  Nat.succ_lt_succ h

-- The precondition matters even when the payload ignores its index.
example : lookup 0 (fun _ => 7) 0 ≠ some 7 := by decide +kernel
example : lookup 3 (fun _ => 7) 3 ≠ some 7 := by decide +kernel

end Reuse
