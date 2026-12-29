/- SPDX-License-Identifier: AGPL-3.0-only -/

/-!
# Real Lean 4 Source Program Compiled End-to-End via `.olean` → `sinterc` → Zero-C `.so`/`.dylib`

Exercises genuine Lean 4 syntax across all core computational features:
1. Algebraic datatypes (`inductive ExprTree`, `structure PairStats`),
2. Pattern matching (`match ... with`),
3. Higher-order functions (`applyTwice`, `composeNat`, `mapLeaves`),
4. Structural recursion (`buildTree`, `mapLeaves`, `swapTree`, `evalTree`, `triSum`),
5. Proof erasure (`Eq.ndrec` transport, `Prop` proof parameters, `Quot.mk`/`Quot.lift`, `theorem`).
-/

inductive ExprTree where
  | empty : ExprTree
  | leaf  : Nat → ExprTree
  | add   : ExprTree → ExprTree → ExprTree
  | mul   : ExprTree → ExprTree → ExprTree

structure PairStats where
  total : Nat
  nodes : Nat

def applyTwice (f : Nat → Nat) (x : Nat) : Nat :=
  f (f x)

def composeNat (f g : Nat → Nat) (x : Nat) : Nat :=
  f (g x)

def safeAddWithProof (x y : Nat) (_h1 : x = x) (_h2 : y = y) : Nat :=
  Nat.add x y

def transportNat {a b : Nat} (h : a = b) (x : Nat) : Nat :=
  Eq.ndrec (motive := fun _ => Nat) x h

def quotBump (n : Nat) : Nat :=
  Quot.lift
    (r := fun a b : Nat => a = b)
    (fun k => Nat.add k 1)
    (fun _ _ h => congrArg (fun k => Nat.add k 1) h)
    (Quot.mk _ n)

def buildTree : Nat → Nat → ExprTree
  | 0, seed => .leaf seed
  | d + 1, seed =>
    let l := buildTree d (Nat.add seed 1)
    let r := buildTree d (Nat.add seed 2)
    .add l r

def mapLeaves (f : Nat → Nat) : ExprTree → ExprTree
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .add l r => .add (mapLeaves f l) (mapLeaves f r)
  | .mul l r => .mul (mapLeaves f l) (mapLeaves f r)

def swapTree : ExprTree → ExprTree
  | .empty => .empty
  | .leaf v => .leaf (Nat.add v 1)
  | .add l r => .add (swapTree r) (swapTree l)
  | .mul l r => .mul (swapTree r) (swapTree l)

def evalTree : ExprTree → Nat
  | .empty => 0
  | .leaf v => v
  | .add l r => Nat.add (evalTree l) (evalTree r)
  | .mul l r => Nat.mul (evalTree l) (evalTree r)

def countLeaves : ExprTree → Nat
  | .empty => 0
  | .leaf _ => 1
  | .add l r => Nat.add (countLeaves l) (countLeaves r)
  | .mul l r => Nat.add (countLeaves l) (countLeaves r)

def summarizeTree (t : ExprTree) : PairStats :=
  { total := evalTree t, nodes := countLeaves t }

def triSum : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (Nat.add n 1) (triSum n)

theorem evalTree_leaf_sound (n : Nat) : evalTree (.leaf n) = n := rfl

/-- Arena-free scalar + HOF + recursion + proof-erasure entrypoint
    (certifiable both as a standalone runtime library and as a `--plugin` C-ABI dynlib!).
    Computes `triSum n` + `applyTwice (composeNat quotBump (fun k => safeAddWithProof k 2 rfl rfl)) (transportNat rfl n)`
    = `n*(n+1)/2 + (n + 6)`. -/
def real_scalar_bench (n : Nat) : Nat :=
  let base := transportNat (rfl : n = n) n
  let bumped := applyTwice (composeNat quotBump (fun k => safeAddWithProof k 2 rfl rfl)) base
  Nat.add (triSum n) bumped

/-- Full heap-allocating ADT + pattern-matching + HOF + Perceus `reset`/`reuse` + proof-erasure entrypoint.
    Builds a binary `ExprTree` of depth `depth` (`2^depth` leaves, `2^(depth+1) - 1` nodes),
    transforms every leaf via HOF `mapLeaves` (using `applyTwice`, `safeAddWithProof`, `quotBump`),
    swaps all internal nodes via `swapTree` (Perceus in-place reuse!), projects `PairStats`, and
    returns `total + nodes`. -/
def real_tree_bench (depth : Nat) : Nat :=
  let t0 := buildTree depth 1
  let t1 := mapLeaves (fun k => applyTwice (fun z => safeAddWithProof z 1 rfl rfl) (quotBump k)) t0
  let t2 := swapTree t1
  let st := summarizeTree t2
  Nat.add st.total st.nodes

/-- The complete binary trees above never take the empty or multiplication
    branches. Here the function passed to mapLeaves also captures the input. -/
def real_branch_bench (n : Nat) : Nat :=
  let t := ExprTree.mul (.add .empty (.leaf 2)) (.leaf 3)
  evalTree (mapLeaves (fun v => Nat.add v n) t)
