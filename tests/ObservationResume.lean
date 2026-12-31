-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationResume
import tests.ObservationRecurrence

set_option autoImplicit false
namespace Sinter.Core.Observation.Resume.Test
open Sinter.Core.Omni LoopTest

abbrev History := Nat × Nat × List Nat
abbrev Summary := Nat × Nat × Nat

def total (s : History) := s.1
def hidden (s : History) := (s.2.1,s.2.2.length)
def save (s : History) := (total s,hidden s)
def next (t : Summary) (_ : Nat) := (t.1+t.2.1,t.2.1+t.2.2,t.2.2+1)

theorem turn (s : History) (x : Nat) : save (advance s x) = next (save s) x := rfl

-- The visible total bounds how many hypothetical updates may be queried.
abbrev Question (v : Nat) := {xs : List Nat // xs.length ≤ v}
def forecast := preview (Q := Question) advance total hidden next turn (fun _ q => q.val)

-- The implementation for an empty history is the code actually emitted
-- by synthesize_recurrence, for every seed and every admitted question.
theorem generated (k : Nat) (q : Question k) :
    forecast.read k (0,0) q = compressed k q.val := rfl

-- Request a preview, then ask how many *different* updates to perform.
-- Both commands are preserved even if the answer is independent of them.
def policy : Policy NondetE Question Nat Nat Nat where
  choose v := .vis v fun n => .ret ⟨(List.replicate n 9).take v, List.length_take_le ..⟩
  commit _ _ prediction := .vis prediction fun n => .ret (prediction, List.replicate n 4)

def service (seed : History) := compile (E := NondetE) (R := Nat) forecast advance next turn seed

theorem openClient {X : Type} (h : Handler NondetE X) (seed : History) :
    OpenRefines h (wrapMod id id (source (E := NondetE) (R := Nat) advance seed total
      (fun s (q : Question (total s)) => total (q.val.foldl advance s)))) (service seed).machine :=
  (service seed).openRefines h

-- Two hypothetical updates would yield 12. Committing only one leaves
-- the next total at 7. Predicting did not advance the actual recurrence.
theorem interrupt (s : History) :
    (service s).turn (5,2,3) policy =
      .vis 5 (fun n => .vis (((List.replicate n 9).take 5).foldl next (5,2,3)).1 fun m =>
        .ret ((((List.replicate n 9).take 5).foldl next (5,2,3)).1,
          (List.replicate m 4).foldl next (5,2,3))) := rfl

example : forecast.read 5 (2,3) ⟨[9,9], by decide⟩ = 12 ∧
    next (5,2,3) 4 = (7,5,4) := ⟨rfl,rfl⟩

def pulse (s : History) (i : Nat) := (total s, advance s i)

-- A summary of the total and its next increment passes the first two
-- public probes yet is wrong on the third.
example :
    Feedback.replies pulse id (5,2,[]) [0,0,0] = [5,7,9] ∧
    Feedback.replies pulse id (5,2,[42]) [0,0,0] = [5,7,10] := ⟨rfl,rfl⟩

/-- Three probes suffice to force every retained coordinate. The result
covers all histories, including unreachable seeds. -/
theorem exactSummary (s t : History) :
    Feedback.replies pulse id s = Feedback.replies pulse id t ↔ save s = save t := by
  refine complete pulse save ?_ [0,0,0] ?_ s t
  · intro a b ab i
    change (total a,save (advance a i)) = (total b,save (advance b i))
    rw [turn, turn, ab]
    exact Prod.ext (congrArg (@Prod.fst Nat (Nat × Nat)) ab) rfl
  · intro s t probes
    obtain ⟨a,b,xs⟩ := s
    obtain ⟨c,d,ys⟩ := t
    change [a,a+b,a+b+(b+xs.length)] = [c,c+d,c+d+(d+ys.length)] at probes
    obtain ⟨rfl,tail⟩ := List.cons.inj probes
    obtain ⟨h1,h2⟩ := List.cons.inj tail
    cases Nat.add_left_cancel h1
    have h3 := Nat.add_left_cancel (Nat.add_left_cancel (List.cons.inj h2).1)
    exact Prod.ext rfl (Prod.ext rfl h3)
theorem minimal {X : Type} (f : History → X) (stable : Feedback.Stable pulse id f)
    (s t : History) (eq : f s = f t) : save s = save t :=
  (exactSummary s t).mp (funext (Feedback.replies_eq pulse id f stable eq))


-- A smaller checkpoint suffices on the reachable subset. At every cut
-- from (k,0,[]) the second coordinate is determined by the third.
def pairs (n : Nat) := n * (n-1) / 2

theorem pairs_succ (n : Nat) : pairs (n+1) = pairs n + n := by
  unfold pairs
  have split : (n+1)*((n+1)-1) = n*(n-1) + n*2 := by
    cases n with
    | zero => rfl
    | succ n =>
      change (n.succ.succ * n.succ) = n.succ * n + n.succ * 2
      rw [Nat.succ_mul n.succ, Nat.mul_succ n.succ, Nat.mul_two, Nat.add_assoc]
  rw [split, Nat.add_mul_div_right _ _ (by decide)]

def freeze (t : Summary) := (t.1,t.2.2)
def thaw (c : Nat × Nat) : Summary := (c.1,pairs c.2,c.2)
def inv (t : Summary) := t.2.1 = pairs t.2.2

theorem compacted (k : Nat) (xs ys : List Nat) :
    compressed k (xs ++ ys) =
      (ys.foldl next (thaw (freeze (xs.foldl next (k,0,0))))).1 := by
  rw [← compressed_correct]
  have step (t : Summary) (i : Nat) (h : inv t) : inv (next t i) := by
    change t.2.1 + t.2.2 = pairs (t.2.2+1)
    rw [pairs_succ,h]
  have restore (t : Summary) (h : inv t) : thaw (freeze t) = t :=
    Prod.ext rfl (Prod.ext h.symm rfl)
  exact congrArg (@Prod.fst Nat (Nat × Nat)) (checkpoint advance save next turn
    inv step freeze thaw restore (k,0,[]) (by change 0 = pairs 0; decide +kernel) xs ys)

-- Reconstructing a checkpoint from an arbitrary seed would be unsound.
example : thaw (freeze (5,2,3)) ≠ (5,2,3) := by decide +kernel

end Sinter.Core.Observation.Resume.Test
