-- SPDX-License-Identifier: AGPL-3.0-only
import tests.decide.Open
import tests.decide.Inputs

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace OpenKernel

private def smallTable : List Nat := nat_table% 8

-- Each declaration must reach the kernel and fail. The second append shares
-- every closed node with the first. Only the unique local names differ.
theorem differentTail (xs ys : List Nat) :
    (smallTable ++ xs).all (Nat.ble 1) = (smallTable ++ ys).all (Nat.ble 1) := by open_rhs

theorem differentLists (xs ys : List Nat) :
    List.append [4,5,6] xs = List.append [4,5,6] ys := by open_rhs

theorem offByOne (x : Nat) : x + 0 = x + 1 := by open_rhs

theorem differentLiterals (x : Nat) :
    Nat.add x (nat_lit 0) = Nat.add x (nat_lit 1) := by open_rhs

theorem wrongThreshold (xs : List Nat) :
    (smallTable ++ xs).all (Nat.ble 1) = xs.all (Nat.ble 2) := by open_rhs

theorem hiddenAxiom (x : Bool) : Bool.and true x = Bool.and x Reflection.usesAxiom := by open_rhs
theorem hiddenOpaque (x : Bool) : Bool.and x Reflection.usesOpaque = x := by open_rhs

theorem notAppend (xs : List Nat) :
    (@HAppend.hAppend (List Nat) (List Nat) (List Nat) ⟨fun _ _ => []⟩ smallTable xs).all
      (Nat.ble 1) = xs.all (Nat.ble 1) := by open_rhs

end OpenKernel
