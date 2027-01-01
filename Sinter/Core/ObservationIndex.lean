-- SPDX-License-Identifier: AGPL-3.0-only
/-! A captured list observed by repeated indexing can be represented
by one array. Keep the original list operation on a miss, including
its operational panic behavior. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Index

def read {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α :=
  if h : i < a.size then a[i] else a.toList[i]!

theorem read_eq {α : Type} [Inhabited α] :
    (fun (xs : List α) (i : Nat) => xs[i]!) = fun xs i => read xs.toArray i := by
  funext xs i
  unfold read
  split
  next h =>
    have hi : i < xs.length := h
    rw [getElem!_pos xs i hi]
    rfl
  · rfl

end Sinter.Core.Observation.Index
