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

-- #tooth. Decline both queries and keep the table for the next lookup.
example : lookup [] = false := rfl
example : spin (panicCore "reached") = false := rfl
example : lookup [true] = true := rfl

-- #tooth. Compare a shared UTF-8 prefix, an embedded zero and a computed string.
example : spin (decide ("λ\x00界" = "λ\x00世")) = false := rfl
example : spin (decide ("λ\x00界" = String.ofList ['λ', '\x00', '界'])) = true := rfl

-- #tooth. The shift count wraps modulo 64. Compare the resulting word
-- through a projection, including truncation in both word sizes.
example : spin (Nat.beq (((UInt64.ofNat (2^64 + 3)) <<< 127) >>> 127).toNat 1 &&
    decide (UInt16.ofNat 65539 = 3)) = true := rfl

-- #tooth. Keep the actual BEq dictionary, its argument order and the
-- short circuit at the first match. The default equality would fail.
@[instance_reducible] def directed : BEq Nat := ⟨fun x y => Nat.ble (x+1) y⟩
example : spin (@List.elem Nat directed 3 [4,5,panicCore "unreachable"]) = true := rfl
example : spin ((([3,1,2] : List UInt16).filter (· != 1)).getLast? == some 3) = false := rfl

-- #tooth. The Subtype is opaque. Both allowed widths give the same bit.
example : spin (Nat.beq (Nat.mul System.Platform.numBits 0) 0) = true := rfl

-- #tooth. Exercise an actual SinterFunc and its erased specification.
example : spin (Sinter.Runtime.runtimeFuncs.size > 0) = true := rfl
end ProofRelevance
