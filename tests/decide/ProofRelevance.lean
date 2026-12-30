-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Refine.BitSet
import Sinter.Runtime.Allocator

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
namespace ProofRelevance
open Sinter.Refine

def spin (b : Bool) := (List.range 200).foldl (fun a _ => !a) b

-- #tooth. Force all three standard axioms into a genuine proof field.
theorem standard {α : Type} (x : α) : x = x :=
  Classical.choice ⟨Eq.mp (propext (Iff.rfl : x = x ↔ x = x))
    (congrFun (funext (fun _ : Unit => @Eq.refl α x)) ())⟩

#print axioms standard

def bits : BitSet 1 := ⟨#[37], standard 1⟩
example : spin (Nat.beq (bits.word 0 (by decide)).toNat 37) = true := rfl

-- #tooth. Check both Bool results through a branch containing panic.
def lookup (xs : List Bool) := spin xs[0]!
example : lookup [true] = true := rfl
example : lookup [false] = false := rfl

-- #tooth. The worker must die with no answer. The logical default is false.
example : lookup [] = false := rfl
example : spin (panicCore "reached") = false := rfl
example : lookup [true] = true := rfl

-- #tooth. The Subtype is opaque. Both allowed widths give the same bit.
example : spin (Nat.beq (Nat.mul System.Platform.numBits 0) 0) = true := rfl

-- #tooth. Exercise an actual SinterFunc and its erased specification.
example : spin (Sinter.Runtime.runtimeFuncs.size > 0) = true := rfl
end ProofRelevance
