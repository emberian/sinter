-- SPDX-License-Identifier: AGPL-3.0-only
-- Standalone port of longChainOfCombinators in Lean 4's
-- compile_bench/iterators.lean (Apache-2.0). Every stage preserves
-- skip/done and the dependent evidence on a yield is erased.
inductive Step (σ α : Type) where
  | done
  | skip (next : σ)
  | emit (next : σ) (out : α)

structure Attached (p : Nat → Prop) where
  val : Nat
  property : p val

def zipRange (xs : Array Nat) (s : Nat × Nat) : Step (Nat × Nat) (Nat × Nat) :=
  let (i,j) := s
  if i < xs.size then .emit (i+1, j+1) (xs[i]!, j) else .done

def select (f : α → Bool) (step : σ → Step σ α) (s : σ) : Step σ α :=
  match step s with
  | .done => .done
  | .skip t => .skip t
  | .emit t v => if f v then .emit t v else .skip t

def transform (f : α → β) (step : σ → Step σ α) (s : σ) : Step σ β :=
  match step s with
  | .done => .done
  | .skip t => .skip t
  | .emit t v => .emit t (f v)

def dropStep (step : σ → Step σ α) (state : Nat × σ) : Step (Nat × σ) α :=
  let (n,s) := state
  match step s with
  | .done => .done
  | .skip t => .skip (n,t)
  | .emit t v => if n = 0 then .emit (0,t) v else .skip (n-1,t)

def takeStep (step : σ → Step σ α) (state : Nat × σ) : Step (Nat × σ) α :=
  let (n,s) := state
  if n = 0 then .done else
    match step s with
    | .done => .done
    | .skip t => .skip (n,t)
    | .emit t v => .emit (n-1,t) v

def whileStep (p : α → Bool) (step : σ → Step σ α) (s : σ) : Step σ α :=
  match step s with
  | .done => .done
  | .skip t => .skip t
  | .emit t v => if p v then .emit t v else .done

partial def consume (step : σ → Step σ Nat) (s : σ) (acc : Nat) : Nat :=
  match step s with
  | .done => acc
  | .skip t => consume step t acc
  | .emit t v => consume step t (acc+v)

partial def fill (n : Nat) (xs : Array Nat) : Array Nat :=
  if xs.size = n then xs else fill n (xs.push xs.size)

def attach (x : Nat × Nat) : Attached (fun _ => True) := ⟨x.2, True.intro⟩

@[export macro_entry] def bench (n : Nat) : Nat :=
  let xs := fill n (Array.mkEmpty n)
  let z := zipRange xs
  let evens := select (fun p => decide (p.2 % 2 = 0)) z
  let projected := transform (fun x => x.val) (transform attach evens)
  let pipeline := whileStep (fun x => decide (x < 5000000)) (takeStep (dropStep projected))
  consume pipeline (10000000, 1, 0, 2) 0 + consume (transform (fun p => p.1 * 2) z) (0,2) 0
