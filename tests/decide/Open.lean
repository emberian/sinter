-- SPDX-License-Identifier: AGPL-3.0-only
import tests.decide.OpenSupport

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace OpenKernel

def table : List Nat := nat_table% 1536

theorem throughInstance (tail : List Nat) :
    (table ++ tail).all (Nat.ble 1) = tail.all (Nat.ble 1) := by open_rhs

theorem reverseOrder (tail : List Nat) :
    tail.all (Nat.ble 1) = (List.append table tail).all (Nat.ble 1) := by open_rhs

theorem shortCircuit (tail : List Nat) :
    (List.append table tail).all (Nat.ble 2) = false := by open_rhs

theorem literalNotation (tail : List Nat) :
    ([4, 5, 6] ++ tail).all (Nat.ble 1) = tail.all (Nat.ble 1) := by open_rhs

universe u
def accept {α : Type u} (_ : α) := true

theorem polymorphic (α : Type u) (x : α) (tail : List α) :
    (List.append (copies% 256 x) tail).all accept =
      tail.all accept := by open_rhs

theorem levelOnly :
    id (List.nil (α := PUnit.{u+1})) = List.nil (α := PUnit.{u+1}) := by open_rhs

theorem arithmetic (x : Nat) :
    Nat.add (Nat.add (nat_lit 4) (nat_lit 5)) x = Nat.add (nat_lit 9) x := by open_rhs

end OpenKernel
