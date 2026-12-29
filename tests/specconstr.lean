-- SPDX-License-Identifier: AGPL-3.0-only

/- Exercise the actual recursor eraser. Each counted loop has a boxed
   accumulator and reads the fields both on the back edge and on exit. -/

noncomputable def scState (n : Nat) : Nat :=
  let s := Nat.rec (motive := fun _ => Nat × Nat) (0, 1)
    (fun _ s => Prod.casesOn (motive := fun _ => Nat × Nat) s
      (fun a b => (Nat.add a b, Nat.add b 1))) n
  Prod.casesOn (motive := fun _ => Nat) s (fun a b => Nat.add a b)

noncomputable def scOption (n : Nat) : Nat :=
  let s := Nat.rec (motive := fun _ => Option Nat) (some 5)
    (fun i s => Option.rec (motive := fun _ => Option Nat) none
      (fun a => some (Nat.add a i)) s) n
  Option.rec (motive := fun _ => Nat) 0 (fun a => a) s

noncomputable def scExcept (n : Nat) : Nat :=
  let s := Nat.rec (motive := fun _ => Except Nat Nat) (.ok 7)
    (fun _ s => Except.rec (motive := fun _ => Except Nat Nat)
      (fun e => .error e) (fun a => .ok (Nat.add a 3)) s) n
  Except.rec (motive := fun _ => Nat) (fun _ => 0) (fun a => a) s
