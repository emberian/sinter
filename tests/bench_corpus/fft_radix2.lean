-- SPDX-License-Identifier: AGPL-3.0-only
-- Decimation in time. Write the signal in bit-reversed order, then
-- compute successive roots of unity by the half-angle identities.
partial def reverseBits (x k acc : Nat) : Nat :=
  if k = 0 then acc else reverseBits (x/2) (k-1) (2*acc+x%2)

partial def signal (bits n : Nat) (a : Array Float) : Array Float :=
  if a.size = n then a else
    let i := reverseBits a.size bits 0
    signal bits n (a.push (Float.ofNat ((i*i+17*i)%4093) / 4093))

partial def stage (re im : Array Float) (w i j : Nat) (c s u v : Float) :
    Array Float × Array Float :=
  if i = re.size then (re, im) else
  if j = w then stage re im w (i+2*w) 0 c s 1 0 else
    let l := i+j
    let r := l+w
    let x := u*re[r]! - v*im[r]!
    let y := u*im[r]! + v*re[r]!
    let a := re[l]!
    let b := im[l]!
    stage ((re.set! l (a+x)).set! r (a-x)) ((im.set! l (b+y)).set! r (b-y))
      w i (j+1) c s (u*c-v*s) (v*c+u*s)

partial def hashSpectrum (re im : Array Float) (i : Nat) (h : UInt64) : UInt64 :=
  if i = re.size then h else
    hashSpectrum re im (i+1) ((h*131+re[i]!.toBits)*131+im[i]!.toBits)

partial def fft (re im : Array Float) (w : Nat) (c s : Float) : UInt64 :=
  if w = re.size then hashSpectrum re im 0 0 else
    let (a,b) := stage re im w 0 0 c s 1 0
    fft a b (w*2) (Float.sqrt ((1+c)/2)) (-Float.sqrt ((1-c)/2))

partial def pow2 (k n : Nat) : Nat :=
  if k = 0 then n else pow2 (k-1) (n*2)

@[export corpus_entry] def bench (bits : Nat) : UInt64 :=
  let n := pow2 bits 1
  fft (signal bits n (Array.mkEmpty n)) (Array.replicate n 0) 1 (-1) 0
