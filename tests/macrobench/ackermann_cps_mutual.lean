-- SPDX-License-Identifier: AGPL-3.0-only
-- Alternating evaluator and continuation builder. Even the base cases
-- tail-call the supplied function, so pending calls live on the heap.
mutual
  partial def ack (m n : Nat) (k : Nat → Nat) : Nat :=
    if m = 0 then k (n+1)
    else if n = 0 then ack (m-1) 1 k
    else descend m (n-1) k

  partial def descend (m n : Nat) (k : Nat → Nat) : Nat :=
    ack m n (fun v => ack (m-1) v k)
end

partial def mc (n : Nat) (k : Nat → Nat) : Nat :=
  if n > 100 then k (n-10)
  else mc (n+11) (fun x => mc x k)

mutual
  partial def female (n : Nat) (k : Nat → Nat) : Nat :=
    if n = 0 then k 1
    else female (n-1) (fun x => male x (fun y => k (n-y)))

  partial def male (n : Nat) (k : Nat → Nat) : Nat :=
    if n = 0 then k 0
    else male (n-1) (fun x => female x (fun y => k (n-y)))
end

@[export macro_entry] def bench (n : Nat) : Nat :=
  ack 3 n fun a =>
    mc (a % 101) fun b =>
      male (n*5) fun c =>
        female (n*5) fun d => a * 1000000 + b*10000 + c*100 + d
