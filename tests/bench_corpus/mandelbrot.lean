-- SPDX-License-Identifier: AGPL-3.0-only
-- Row-major image on [-2,1) × [-1.5,1.5). Include every escape time.
partial def escape (cx cy x y : Float) (k : Nat) : Nat :=
  let xx := x*x
  let yy := y*y
  if k = 100 then k else if 4 < xx+yy then k else
    escape cx cy (xx-yy+cx) (2*x*y+cy) (k+1)

partial def scan (n i : Nat) (pitch : Float) (h : UInt64) : UInt64 :=
  if i = n*n then h else
    let x := Float.ofNat (i%n) * pitch - 2
    let y := Float.ofNat (i/n) * pitch - 3/2
    scan n (i+1) pitch (h*257 + UInt64.ofNat (escape x y 0 0 0))

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  scan n 0 (3 / Float.ofNat n) 0
