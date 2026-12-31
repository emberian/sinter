/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ObservationFold

/-! Recursive producers, escaping results and effect order. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.FoldTest
open Sinter.Core.Omni

def nodes : Fold Nat Nat := ⟨fun _ => 1, fun l r => 1 + l + r⟩
def sum : Fold Nat Nat := ⟨id, Nat.add⟩

/-- Every leaf and branch may depend on a reply. Zero stops the
current branch, while a nonzero answer produces two more requests. -/
def sample : Nat → Producer NondetE Nat
  | 0 => .after (trigger (E := NondetE) 8) fun x => .leaf x
  | n+1 => .after (trigger (E := NondetE) 2) fun x =>
      if x = 0 then .leaf 0 else .fork (sample n) (sample n)

/-- Transform the payloads, sum them and count nodes. The caller
receives both results from the very same sequence of replies. -/
theorem two_observers (n : Nat) (f : Nat → Nat) :
    Answers ((sample n).map f).materialize (fun tree => (tree.fold nodes, tree.fold sum))
      ((sample n).run ((nodes.both sum).premap f)) :=
  ((sample n).map f).both nodes sum

/-- The original value can escape alongside both answers. -/
theorem keep_tree (n : Nat) :
    Answers (sample n).materialize (fun tree => (tree, tree.fold nodes, tree.fold sum))
      ((sample n).run ((Tree.materialize Nat).both (nodes.both sum))) :=
  (sample n).fusion ((Fold.Hom.refl _).pair ((Tree.fold_hom nodes).pair (Tree.fold_hom sum)))

/-- A retained answer can service the sum without rerunning the
effectful producer or re-reading the leaves. -/
theorem later_sum (n : Nat) :
    Answers (sample n).materialize (Tree.fold sum)
      (materialize ((sample n).run ((Tree.materialize Nat).both sum)) Prod.snd) :=
  ((sample n).retain sum).decode Prod.snd (fun _ => rfl)

/-- One concrete adaptive branch and its early exit, checked through
the actual demonic handler. -/
theorem replies :
    Exec demonic ((sample 1).run (nodes.both sum)) () (1,0) () .idle ∧
    Exec demonic ((sample 1).run (nodes.both sum)) () (3,9) () .idle := by
  constructor
  · exact .vis (h := demonic (S := Unit)) (e := 2) (a := 0) (g := .idle) (b := .idle)
      ⟨by decide,rfl,rfl⟩ (.ret ..)
  · refine .vis (h := demonic (S := Unit)) (e := 2) (a := 1) (g := .idle) (b := .idle) ⟨by decide,rfl,rfl⟩ ?_
    refine .vis (h := demonic (S := Unit)) (e := 8) (a := 3) (g := .idle) (b := .idle) ⟨by decide,rfl,rfl⟩ ?_
    exact .vis (h := demonic (S := Unit)) (e := 8) (a := 6) (g := .idle) (b := .idle) ⟨by decide,rfl,rfl⟩ (.ret ..)

/-- The two summaries lose the order of the leaves. An escaping
result needs more information to reconstruct the original tree. -/
theorem cannot_reconstruct :
    ¬ ∃ read : Nat × Nat → Tree Nat, ∀ t, read (t.fold nodes, t.fold sum) = t :=
  cannot_decode (f := fun t : Tree Nat => (t.fold nodes,t.fold sum)) (want := id)
    (x := .fork (.leaf 1) (.leaf 2)) (y := .fork (.leaf 2) (.leaf 1))
    rfl (by decide)

/-- The count is insensitive to the seed even though the leaf values
change. The count recurrence evaluates one child per level. -/
def balanced : Nat → Nat → Producer ObservePtE Nat
  | 0, x => .leaf x
  | n+1, x => .fork (balanced n (2*x)) (balanced n (2*x+1))

def direct : Nat → Nat
  | 0 => 1
  | n+1 => let child := direct n; 1 + child + child

theorem scalar (n x : Nat) :
    Answers (balanced n x).materialize (Tree.fold nodes) (.ret (direct n)) := by
  have run : (balanced n x).run nodes = .ret (direct n) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      change ((balanced n (2*x)).run nodes).bind
        (fun l => ((balanced n (2*x+1)).run nodes).bind (fun r => .ret (nodes.fork l r))) = _
      rw [ih,ih]
      rfl
  rw [← run]
  exact (balanced n x).fold nodes

/-- Only the depth survives the projection. The continuation still
has the right to issue arbitrary observable commands. -/
def countPlan : Plan (fun input : Nat × Nat => (balanced input.1 input.2).materialize)
    (Tree.fold nodes) where
  Input := Nat
  project := Prod.fst
  run n := .ret (direct n)
  correct i := scalar i.1 i.2

theorem ignore_seed {R : Type} (depth x y : Nat) (k : Nat → OmniTree ObservePtE R) :
    (balanced depth x).materialize.bind (fun t => k (t.fold nodes)) =
      (balanced depth y).materialize.bind (fun t => k (t.fold nodes)) :=
  countPlan.frame (i := (depth,x)) (j := (depth,y)) rfl k

/-- A concrete use of the product plan. Both the shape and the
answer to the later question agree with the original run. -/
private def comparePlans (depth seed : Nat) : Bool :=
  let p := balanced depth seed
  match p.materialize, p.run ((Tree.materialize Nat).both (nodes.both sum)),
      countPlan.run (countPlan.project (depth,seed)) with
  | .ret t, .ret (u,n,s), .ret directCount =>
    decide (u = t ∧ n = t.fold nodes ∧ s = t.fold sum ∧ n = directCount)
  | _, _, _ => false

#guard (List.range 9).all (fun n => comparePlans n (n+7))

def mark (i : Nat) : Producer ObservePtE Nat :=
  .after (trigger (E := ObservePtE) i) fun _ => .leaf 0

def visits (i j : Nat) := ((mark i).fork (mark j)).run nodes

private theorem marked (i j : Nat) :
    OmniWP (observe (S := Unit)) (visits i j) ()
      (fun n _ b => n = 3 ∧ b.trace = [.observe i,.observe j]) := by
  change OmniWP (observe (S := Unit)) (.vis i (fun _ => .vis j (fun _ => .ret 3))) _ _
  refine .vis ⟨(),(),_,rfl,rfl⟩ ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  refine .vis ⟨(),(),_,rfl,rfl⟩ ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  exact .ret ⟨rfl,rfl⟩

/-- A commutative count does not justify swapping the two producers. -/
theorem no_swap {i j : Nat} (ne : i ≠ j) :
    ¬ Supplies (observe (S := Unit)) (visits i j) id (visits j i) := by
  intro ref
  have bad : OmniWP (observe (S := Unit)) (visits j i) ()
      (fun _ _ b => b.trace = [.observe i,.observe j]) :=
    ref () _ _ (fun _ _ _ _ _ _ cost post => cost.1.symm.trans post.2) (marked i j)
  obtain ⟨_,_,_,run,ans⟩ := bad.inhabited
  have both := ans.symm.trans ((marked j i).sound run).2
  exact ne (Event.observe.inj (List.cons.inj both).1)

/-- Sharing two equal subproducers would lose a visible event. -/
theorem no_share (i : Nat) :
    ¬ Supplies (observe (S := Unit)) (visits i i) id (.vis i (fun _ => .ret 3)) := by
  intro ref
  have bad : OmniWP (observe (S := Unit)) (.vis i (fun _ => .ret 3)) ()
      (fun _ _ b => b.trace = [.observe i,.observe i]) :=
    ref () _ _ (fun _ _ _ _ _ _ cost post => cost.1.symm.trans post.2) (marked i i)
  cases bad with
  | vis _ all =>
    have one := all () () ⟨[.observe i],0⟩ ⟨rfl,rfl⟩
    cases one with
    | ret h =>
      change [Event.observe i] = [Event.observe i, Event.observe i] at h
      cases h


private def append : Tree Nat → Tree Nat → Tree Nat
  | .leaf x, t => .fork (.leaf x) t
  | .fork l r, t => .fork l (append r t)

private def reassociate : Fold Nat (Tree Nat) := ⟨.leaf,append⟩
private def evaluate : Fold Nat Nat := ⟨id,Nat.sub⟩

private theorem assoc (x y z : Tree Nat) :
    reassociate.fork (reassociate.fork x y) z =
      reassociate.fork x (reassociate.fork y z) := by
  change append (append x y) z = append x (append y z)
  induction x with
  | leaf => rfl
  | fork l r _ ih => simp [append,ih]

-- The original evaluates to 4, but the reassociated tree evaluates to 6.
-- Evaluating the transformed result would silently change the first client.
theorem bracketing :
    let t := Tree.fork (.fork (.leaf 9) (.leaf 4)) (.leaf 1)
    let out := reassociate.withSuffix evaluate t none
    out.1 = t.fold reassociate ∧ out.2 = 4 ∧ out.1.fold evaluate = 6 := by decide +kernel

example (n : Nat) :
    Answers (sample n).materialize
      (fun t => (reassociate.extend (t.fold reassociate),t.fold evaluate))
      ((sample n).run (reassociate.suffix.both evaluate)) :=
  (sample n).suffix reassociate evaluate assoc

end Sinter.Core.Observation.FoldTest
