-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationPrepared
import Lean

set_option autoImplicit false
namespace PreparedTest
open Sinter.Core.Observation Sinter.Core.Observation.Prepared

-- Only the empty, singleton and general cases of this producer are
-- needed. The final substitution is valid at any requested length.
theorem compressAndRead (src : Array Nat → Array Nat)
    (empty : src #[] = #[])
    (single : ∀ x, src #[x] = #[x])
    (many : ∀ x y ys, src ⟨x::y::ys⟩ =
      ((y::ys).foldl Runs.advance (x,#[x])).2)
    (b m n w : Nat) (g : Nat → Nat) :
    (let ys := src ((Array.range n).map (fun i => g (i/w)))
     ys.foldl (fun h v => (h*b+v)%m) ys.size) =
      one b m g (bucketCount n w) := by
  rw [Runs.ofListFold src empty single many]
  exact bucket_eq b m g n w

-- The caller may even decide which prefix to ask for based on the
-- answer to an earlier query. Both come from one prepared value.
theorem useBank (b m classes cap : Nat) (family : Nat → Nat → Nat)
    (client : (Fin classes → Fin (cap+1) → Nat) → Nat) :
    client (fun r k => spec b m (family r) k) =
      (let a := bank b m family classes cap
       client fun r k => lookup a r k) := by
  apply congrArg client
  funext r k
  exact (one_eq b m (family r) k).trans
    (lookup_eq b m family classes cap r k r.isLt (Nat.le_of_lt_succ k.isLt))

-- The second equal value is in a *different* bucket. The run count
-- remains one at both stops. The third occurrence of 3 starts a new run.
def collisions (i : Nat) := if i == 2 then 2 else 3
#guard row 10 10000 collisions 5 == #[0,13,13,232,3323,3323]
#guard spec 10 10000 (fun i => collisions (i/3)) 10 == 3323
#guard bucketCount 0 4 == 0 && bucketCount 9 3 == 3 && bucketCount 10 3 == 4
#guard bucketCount 9 0 == 1 && bucketCount 0 0 == 0
#guard row 10 10000 collisions 0 == #[0]
#guard (bank 7 0 Nat.add 0 12).isEmpty

-- An extra initial pause can compose with a bucket schedule. The
-- generator need not be injective and the final bucket can be partial.
private theorem pause : UnitSteps (fun i => i-1) := by
  refine ⟨rfl, ?_⟩
  rintro (_|i)
  · exact .inl rfl
  · exact .inr rfl

theorem grouped (g : Nat → Nat) (k w : Nat) :
    spec 10 97 (fun i => g ((i-1)/w)) (k+1) = one 10 97 g ((k-1)/w+1) :=
  stutter_eq _ _ _ ((UnitSteps.div w).comp pause) k

-- An index jump misses a value that a complete traversal would emit.
example : spec 10 97 (fun i => i*2) 2 ≠ one 10 97 id 3 := by
  rw [one_eq]
  decide

-- A count of sampled positions or of buckets cannot replace the run
-- count in the seed. A candidate table also needs both index proofs.
example : one 10 10000 collisions 2 ≠ stream (roll 10 10000) collisions 2 2 := by decide
example : one 10 10000 collisions 3 ≠ lookup (bank 10 10000 (fun _ => collisions) 1 2) 0 3 :=
  by decide
example : one 10 10000 collisions 3 ≠ lookup (bank 10 10000 (fun _ => collisions) 1 3) 1 3 :=
  by decide

-- Compare across wraparound, non-injective generators and widths.
-- Check the empty row, the last column, and all earlier stops.
private def compare (b m : Nat) : Bool :=
  let family := fun r i => (i*i + i*r + 2^70) % 29
  let data := bank b m family 5 15
  data.size == 5 && (List.range 5).all fun r =>
    data[r]?.any fun xs => xs.size == 16 &&
      (List.range 16).all fun n => [0,1,2,3,20].all fun w =>
        let g := family r
        let k := bucketCount n w
        let expected := spec b m (fun i => g (i/w)) n
        lookup data r k == expected && one b m g k == expected

#guard compare 0 0 && compare 1 1 && compare 7 15 && compare (2^65+3) (2^70+39)
#guard one 11 0 (fun i => 2^70 + i) 2 == (2*11+2^70)*11 + (2^70+1)

-- Keep the reusable laws available under the constructive rewrite policy.
-- In particular, an accidental dependency through indexing or arithmetic
-- lemmas can make an otherwise valid producer unusable.
open Lean in
run_cmd do
  for name in [``Runs.ofListFold, ``action, ``one_eq, ``bucket_eq, ``grouped,
      ``bucketCount_bound, ``prefixes_eq, ``lookup_eq, ``compressAndRead, ``useBank] do
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{name} has unexpected dependency {ax}"
  for name in [``one, ``bank, ``lookup] do
    unless (← collectAxioms name).isEmpty do throwError "unexpected axiom in worker {name}"

end PreparedTest
