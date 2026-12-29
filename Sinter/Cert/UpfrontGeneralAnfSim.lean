/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.HeapAnfDenotes
import Sinter.Cert.HeapAnfRefusals
import Sinter.Cert.HeapAnfWrap

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-!
# Constructor ANF lowering and its representation boundary

* `HeapRel` is the recursive heap injection. `Image` isolates its spatial
  component for local proofs of the RC operations.
* `lowerVerifiedHeapAnf` emits SSA for the scanned constructor ABI.
  `Wrap.sound` proves a full pure-to-SSA result for a unary constructor
  with an arbitrary represented child. `compile_denotes` recovers the
  abstract denotation of every live cell for checked source executions.
* `tooth_no_unrestricted_lowering` refutes universal correctness under
  the one-word scalar ABI. `tooth_closed_carry` needs no input at all.
  The general emitter has no universal soundness or well-formedness proof.

## Executable witnesses

All observations go through the packed slabs and the reference SSA interpreter.
The checks here are proof obligations only, outside the lowering pass. -/

def arena (words : List UInt64) : ArenaView :=
  let blank := ByteArray.mk (Array.replicate 272 0)
  let base := baWriteU64LE blank 0 (128 + 8*words.length).toUInt64
  ⟨0,255,256,storeWords base 128 words⟩

def sample (m : AnfModule) (args init : List UInt64) (n : Nat) :
    Option (Bool × List UInt64) := do
  let s ← (lowerVerifiedHeapAnf m).toOption
  let some (.returned val views _) := evalModule 512 s args #[arena init]
    | none
  let some v := views[0]? | none
  let read := baReadU64LE v.bytes
  return (checkModuleWf s, val :: read 0 :: (List.range n).map fun i => read (128 + 8*i))

def countdown : AnfModule :=
  ⟨[{ name := "countdown", params := [(0,.owned)], body :=
    .jp 0 [1] (.ifScalar (.var 1)
      (.letVal 2 (.prim .sub (.var 1) (.scalar 1)) (.drop 1 (.jmp 0 [.var 2])))
      (.drop 1 (.ret (.scalar 42)))) (.jmp 0 [.var 0]) }],0⟩

def snapshotInput := [header 1 3 0,header 1 0 1,128]

def mapInput := [header 1 0 0,header 1 1 2,tagScalar 5,128]

def swapInput := [header 1 0 0,header 1 4 2,128,tagScalar 9]

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem lowering_branch :
    sample (elabPerceusSafe distinguish) [tagScalar 0] [] 0 =
      some (true,[tagScalar 0,128]) ∧
    sample (elabPerceusSafe distinguish) [tagScalar 9] [] 0 =
      some (true,[tagScalar 1,128]) := by
  constructor <;> decide +kernel

#trjitt_verify_axioms lowering_branch

theorem snapshot_shared :
    sample (elabPerceusSafe snapshots) [136] snapshotInput 8 =
      some (true,[168,192,header 2 3 0,header 1 0 1,128,header 1 1 1,128,header 1 2 2,136,152]) := by
  decide +kernel

#trjitt_verify_axioms snapshot_shared

theorem swap_unique :
    sample (elabPerceusSafe swapFields) [136] swapInput 4 =
      some (true,[136,160,header 1 0 0,header 1 5 2,tagScalar 9,128]) := by
  decide +kernel

#trjitt_verify_axioms swap_unique

theorem recursive_map :
    sample (elabPerceusSafe mapPairs) [136] mapInput 4 =
      some (true,[136,160,header 0 0 0,header 1 1 2,tagScalar 6,tagScalar 0]) := by
  decide +kernel

#trjitt_verify_axioms recursive_map

theorem join_both :
    sample (elabPerceusSafe twoEdges) [128,tagScalar 1,tagScalar 8] [header 1 9 0] 4 =
      some (true,[136,160,header 2 9 0,header 1 1 2,128,128]) ∧
    sample (elabPerceusSafe twoEdges) [128,tagScalar 0,tagScalar 8] [header 1 9 0] 4 =
      some (true,[136,160,header 1 9 0,header 1 1 2,128,tagScalar 8]) := by
  constructor <;> decide +kernel

#trjitt_verify_axioms join_both

theorem borrowed_projection :
    sample (elabPerceusSafe borrowedProject) [136] [header 1 2 0,header 1 1 1,128] 1 =
      some (true,[128,152,header 1 2 0]) := by decide +kernel

#trjitt_verify_axioms borrowed_projection

theorem loops :
    sample countdown [tagScalar 3] [] 0 = some (true,[tagScalar 42,128]) ∧
    sample (elabPerceusSafe tailLoop) [tagScalar 3] [] 0 = some (true,[tagScalar 42,128]) := by
  constructor <;> decide +kernel

#trjitt_verify_axioms loops

end Sinter.Cert.UpfrontGeneralAnfSim
