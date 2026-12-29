-- SPDX-License-Identifier: AGPL-3.0-only
-- In-place max heap. The sorted suffix stays in the same buffer.
partial def sift (a : Array Float) (root stop : Nat) : Array Float :=
  let l := 2*root+1
  if stop ≤ l then a else
    let child := if l+1 < stop then (if a[l]! < a[l+1]! then l+1 else l) else l
    if a[root]! < a[child]! then sift (a.swapIfInBounds root child) child stop
    else a

partial def heapify (a : Array Float) (i : Nat) : Array Float :=
  if i = 0 then a else heapify (sift a (i-1) a.size) (i-1)

partial def sortDown (a : Array Float) (n : Nat) : Array Float :=
  if n ≤ 1 then a else sortDown (sift (a.swapIfInBounds 0 (n-1)) 0 (n-1)) (n-1)

partial def generate (n seed : Nat) (a : Array Float) : Array Float :=
  if n = 0 then a else
    let next := (seed*48271)%2147483647
    generate (n-1) next (a.push (Float.ofNat next / 1073741824 - 1))

partial def verify (a : Array Float) (i : Nat) (h : UInt64) : UInt64 :=
  if i = a.size then h else if a[i]! < a[i-1]! then 0 else
    verify a (i+1) (h*131+a[i]!.toBits)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let a := generate n 179 (Array.mkEmpty n)
  let b := sortDown (heapify a (n/2)) n
  verify b 1 b[0]!.toBits
