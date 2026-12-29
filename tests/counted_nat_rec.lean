/- SPDX-License-Identifier: AGPL-3.0-only -/

/- Direct recursor terms exercise the KExpr eraser. Lean's own code
   generator does not need to generate a native implementation here. -/
noncomputable def countedSum (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc i) n

noncomputable def countedDigits (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i acc => Nat.add (Nat.mul acc 10) i) n

noncomputable def countedCapture (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ acc => Nat.add acc n) n

inductive SumSpine where
  | nil
  | cons (x : Nat) (xs : SumSpine)

noncomputable def spineSum (xs : SumSpine) : Nat :=
  SumSpine.rec (motive := fun _ => Nat) 0 (fun x _ rest => Nat.add x rest) xs
