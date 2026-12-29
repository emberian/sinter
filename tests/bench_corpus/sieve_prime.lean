-- SPDX-License-Identifier: AGPL-3.0-only
-- Eratosthenes with a mutable flag array and local ST storage.
partial def strike (a : Array Bool) (p j : Nat) : Array Bool :=
  if j < a.size then strike (a.set! j false) p (j+p) else a

partial def sieve (a : Array Bool) (p : Nat) : Array Bool :=
  if a.size ≤ p*p then a else
    let next := if a[p]! then strike a p (p*p) else a
    sieve next (p+1)

partial def checksum (a : Array Bool) (i count sum : Nat) : UInt64 :=
  if i = a.size then UInt64.ofNat (count*1000000000000 + sum) else
    if a[i]! then checksum a (i+1) (count+1) (sum+i)
    else checksum a (i+1) count sum

@[export corpus_entry] def bench (n : Nat) : UInt64 := runST fun s => do
  let flags ← ST.mkRef (σ := s) (Array.replicate (n+1) true)
  flags.modify fun a => (a.set! 0 false).set! 1 false
  flags.modify fun a => sieve a 2
  return checksum (← flags.get) 0 0 0
