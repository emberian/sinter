-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.Observation
namespace Batches

def build (seed : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => seed :: build seed n

def shift (byAmount : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x + byAmount) :: shift byAmount xs

def charge (bias : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => (x + bias) + charge bias xs

-- Laws are independent of the client and of how its answers are combined.
@[sinter_observation] theorem size_shift (k : Nat) (xs : List Nat) :
    (shift k xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [shift,List.length_cons,ih]

@[sinter_observation] theorem charge_shift (b k : Nat) (xs : List Nat) :
    charge b (shift k xs) = charge (k+b) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [shift,charge,ih,Nat.add_assoc]

@[sinter_observation] theorem size_build (v n : Nat) : (build v n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [build,List.length_cons,ih]

@[sinter_observation] theorem charge_build (b v n : Nat) :
    charge b (build v n) = n * (v+b) := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    rw [build, charge, ih, Nat.succ_mul, Nat.add_comm (v+b)]
end Batches
