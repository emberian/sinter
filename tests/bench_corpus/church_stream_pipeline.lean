-- SPDX-License-Identifier: AGPL-3.0-only
-- Pull one element at a time. Each combinator captures its upstream step.
structure Pull (σ α : Type) where
  start : σ
  step : σ → Option (α × σ)

def unfold (s : σ) (next : σ → Option (α × σ)) : Pull σ α := ⟨s,next⟩

def Pull.map (p : Pull σ α) (f : α → β) : Pull σ β :=
  unfold p.start fun s =>
    match p.step s with
    | none => none
    | some (x,t) => some (f x,t)

partial def seek (step : σ → Option (α × σ)) (keep : α → Bool) (s : σ) :
    Option (α × σ) :=
  match step s with
  | none => none
  | some (x,t) => if keep x then some (x,t) else seek step keep t

def Pull.filter (p : Pull σ α) (keep : α → Bool) : Pull σ α :=
  unfold p.start (seek p.step keep)

def Pull.zipWith (p : Pull σ α) (q : Pull τ β) (f : α → β → γ) : Pull (σ × τ) γ :=
  unfold (p.start,q.start) fun s =>
    match p.step s.1, q.step s.2 with
    | some (x,u), some (y,v) => some (f x y, (u,v))
    | _, _ => none

partial def foldFrom (p : Pull σ Nat) (f : Nat → Nat → Nat) (s : σ) (a : Nat) : Nat :=
  match p.step s with
  | none => a
  | some (x,t) => foldFrom p f t (f a x)

def Pull.fold (p : Pull σ Nat) (f : Nat → Nat → Nat) (init : Nat) :=
  foldFrom p f p.start init

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let p := unfold 0 fun i => if i < n then some (i,i+1) else none
  let a := (p.map fun x => (17*x+3)%65521).filter fun x => x%5 == 2
  let b := (p.filter fun x => x%3 == 0).map fun x => x*x%65521
  let c := a.zipWith b fun x y => x*y+7
  UInt64.ofNat (c.fold (fun h v => (h*131+v)%1000000007) 1)
