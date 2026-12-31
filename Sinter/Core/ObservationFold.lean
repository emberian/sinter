/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.Observation

/-! # Recursive observations

A producer accepts a fold that selects its result representation.
Leaf and fork operations are pure. Commands in the producer may
have dependent replies, and a reply can determine the remaining
traversal. Combining two folds runs those commands once, in order.

The producer is a function with a proof. Running it needs no syntax
tree describing the traversal. The materializing fold builds the
explicit binary tree for a client that needs it.
-/
set_option autoImplicit false

namespace Sinter.Core.Observation
open Sinter.Core.Omni

variable {A B X Y Z : Type} {E : EffectSig}

/-- Interpret the leaves and forks of a binary producer. The tree
shape is significant. No associativity or identity is required. -/
structure Fold (A X : Type) where
  leaf : A → X
  fork : X → X → X

namespace Fold

/-- Horizontal fusion. Each child supplies the two answers needed by
its parent. -/
def both (a : Fold A X) (b : Fold A Y) : Fold A (X × Y) where
  leaf x := (a.leaf x, b.leaf x)
  fork l r := (a.fork l.1 r.1, b.fork l.2 r.2)

/-- Precompose at the leaves, before any intermediate tree is built. -/
def premap (a : Fold B X) (f : A → B) : Fold A X := ⟨a.leaf ∘ f, a.fork⟩

/-- The two local equations for pulling a question through a fold. -/
structure Hom (a : Fold A X) (b : Fold A Y) (ask : X → Y) : Prop where
  leaf : ∀ x, ask (a.leaf x) = b.leaf x
  fork : ∀ l r, ask (a.fork l r) = b.fork (ask l) (ask r)

variable {a : Fold A X} {b : Fold A Y} {c : Fold A Z} {q : X → Y}

theorem Hom.refl (a : Fold A X) : Hom a a id :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Hom.comp {r : Y → Z} (h : Hom a b q) (g : Hom b c r) : Hom a c (r ∘ q) where
  leaf x := by simp only [Function.comp_apply, h.leaf, g.leaf]
  fork x y := by simp only [Function.comp_apply, h.fork, g.fork]

theorem Hom.pair {r : X → Z} (h : Hom a b q) (g : Hom a c r) :
    Hom a (b.both c) (fun x => (q x, r x)) where
  leaf x := Prod.ext (h.leaf x) (g.leaf x)
  fork x y := Prod.ext (h.fork x y) (g.fork x y)

theorem Hom.premap (h : Hom a b q) (f : B → A) :
    Hom (a.premap f) (b.premap f) q :=
  ⟨fun x => h.leaf (f x), h.fork⟩

end Fold

inductive Tree (A : Type) where
  | leaf (value : A)
  | fork (left right : Tree A)
  deriving DecidableEq, Repr

def Tree.fold (a : Fold A X) : Tree A → X
  | .leaf x => a.leaf x
  | .fork l r => a.fork (l.fold a) (r.fold a)

def Tree.materialize (A : Type) : Fold A (Tree A) := ⟨.leaf, .fork⟩

theorem Tree.fold_hom (a : Fold A X) : Fold.Hom (materialize A) a (Tree.fold a) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Fold.Hom.fold {a : Fold A X} {b : Fold A Y} {q : X → Y}
    (h : Fold.Hom a b q) (t : Tree A) : q (t.fold a) = t.fold b := by
  induction t with
  | leaf x => exact h.leaf x
  | fork l r il ir => simp only [Tree.fold, h.fork, il, ir]

/-- A producer may use any recursive strategy, provided each change
of carrier respecting the two constructor equations transports the
observation to every continuation. -/
structure Producer (E : EffectSig) (A : Type) where
  run : {X : Type} → Fold A X → OmniTree E X
  fusion : ∀ {X Y : Type} {a : Fold A X} {b : Fold A Y} {q : X → Y},
    Fold.Hom a b q → Answers (run a) q (run b)

namespace Producer

def leaf (x : A) : Producer E A where
  run a := .ret (a.leaf x)
  fusion h := Answers.pure (h.leaf x)

/-- Sequence the left child before the right, without duplicating either. -/
def fork (l r : Producer E A) : Producer E A where
  run a := (l.run a).bind fun x => (r.run a).bind fun y => .ret (a.fork x y)
  fusion h := (l.fusion h).bind fun x => (r.fusion h).bind fun y =>
    Answers.pure (h.fork x y)

/-- A reply may select a different producer with a different number
of leaves. The prefix can include silent steps and external calls. -/
def after (p : OmniTree E X) (next : X → Producer E A) : Producer E A where
  run a := p.bind fun x => (next x).run a
  fusion h := (Answers.id p).bind fun x => (next x).fusion h

/-- Transform the leaves without exposing the choice of result fold. -/
def map (f : A → B) (p : Producer E A) : Producer E B where
  run a := p.run (a.premap f)
  fusion h := p.fusion (h.premap f)

def materialize (p : Producer E A) : OmniTree E (Tree A) :=
  p.run (Tree.materialize A)

theorem fold (p : Producer E A) (a : Fold A X) :
    Answers p.materialize (Tree.fold a) (p.run a) :=
  p.fusion (Tree.fold_hom a)

/-- Vertical fusion through a materializing map. -/
theorem map_fold (p : Producer E A) (f : A → B) (a : Fold B X) :
    Answers (p.map f).materialize (Tree.fold a) (p.run (a.premap f)) :=
  (p.map f).fold a

theorem both (p : Producer E A) (a : Fold A X) (b : Fold A Y) :
    Answers p.materialize (fun t => (t.fold a, t.fold b)) (p.run (a.both b)) :=
  p.fusion ((Tree.fold_hom a).pair (Tree.fold_hom b))

/-- Retain the original shape for a client that can inspect it, while
also answering the summarizing client in the same traversal. -/
theorem retain (p : Producer E A) (a : Fold A X) :
    Answers p.materialize (fun t => (t, t.fold a)) (p.run ((Tree.materialize A).both a)) :=
  p.fusion ((Fold.Hom.refl _).pair (Tree.fold_hom a))

end Producer

/-! ## Passing a right context

A client may need a transformed tree alongside a summary of the original.
For the first answer each subtree acts on a suffix. Only the operation
used to concatenate subtrees needs to associate. The second answer can
depend on the precise original bracketing.
-/
namespace Fold

def extend (a : Fold A X) (x : X) : Option X → X
  | none => x
  | some suffix => a.fork x suffix

def suffix (a : Fold A X) : Fold A (Option X → X) where
  leaf v := a.extend (a.leaf v)
  fork l r s := l (some (r s))

theorem suffix_hom (a : Fold A X)
    (assoc : ∀ x y z, a.fork (a.fork x y) z = a.fork x (a.fork y z)) :
    Hom a a.suffix a.extend where
  leaf _ := rfl
  fork x y := by
    funext s
    cases s with
    | none => rfl
    | some z => exact assoc x y z

/-- A pure worker can thread the suffix directly, avoiding the function
    carrier. Its right-to-left evaluation order is specific to pure trees. -/
def withSuffix (a : Fold A X) (b : Fold A Y) : Tree A → Option X → X × Y
  | .leaf v,s => (a.extend (a.leaf v) s, b.leaf v)
  | .fork l r,s =>
    let right := withSuffix a b r s
    let left := withSuffix a b l (some right.1)
    (left.1,b.fork left.2 right.2)

theorem withSuffix_eq (a : Fold A X) (b : Fold A Y)
    (assoc : ∀ x y z, a.fork (a.fork x y) z = a.fork x (a.fork y z))
    (t : Tree A) (s : Option X) :
    a.withSuffix b t s = (a.extend (t.fold a) s, t.fold b) := by
  induction t generalizing s with
  | leaf => rfl
  | fork l r il ir =>
    simp only [withSuffix,ir,il,Tree.fold]
    cases s with
    | none => rfl
    | some z => exact Prod.ext (assoc _ _ _).symm rfl

end Fold

/-- For an effectful producer collect an action on the suffix instead.
    This preserves the original traversal and lets the client provide its
    suffix after the producer has finished. -/
theorem Producer.suffix (p : Producer E A) (a : Fold A X) (b : Fold A Y)
    (assoc : ∀ x y z, a.fork (a.fork x y) z = a.fork x (a.fork y z)) :
    Answers p.materialize (fun t => (a.extend (t.fold a), t.fold b))
      (p.run (a.suffix.both b)) :=
  p.fusion (((Tree.fold_hom a).comp (a.suffix_hom assoc)).pair (Tree.fold_hom b))

end Sinter.Core.Observation
