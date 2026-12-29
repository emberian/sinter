-- SPDX-License-Identifier: AGPL-3.0-only
-- Greedy LZ77. Tokens are a literal (0,byte) or (length,distanceLo,distanceHi).
-- Each three-byte hash heads a backwards chain of one-based offsets.
-- Pack eight little-endian bytes per lane. Only the final lane can be partial.
structure Buffer where
  words : Array UInt64
  size : Nat
  deriving Inhabited

def reserve (n : Nat) : Buffer := ⟨Array.mkEmpty ((n+7)/8), 0⟩

def Buffer.get (b : Buffer) (i : Nat) : Nat :=
  let word := UInt64.shiftRight b.words[i/8]! (UInt64.ofNat (8*(i%8)))
  (UInt64.land word 255).toNat

def Buffer.push (b : Buffer) (x : Nat) : Buffer :=
  let v := UInt64.ofNat x
  let k := b.size%8
  let j := b.size/8
  if k = 0 then ⟨b.words.push v, b.size+1⟩ else
    let word := UInt64.lor b.words[j]! (UInt64.shiftLeft v (UInt64.ofNat (8*k)))
    ⟨b.words.set! j word, b.size+1⟩

partial def input (n i : Nat) (a : Array UInt64) (word : UInt64) : Buffer :=
  if i = n then ⟨if i%8 = 0 then a else a.push word,n⟩ else
    let x := if i%61 = 0 then (i/61)%256 else (i%37)*7
    let next := UInt64.lor word (UInt64.shiftLeft (UInt64.ofNat x) (UInt64.ofNat (8*(i%8))))
    if i%8 = 7 then input n (i+1) (a.push next) 0 else input n (i+1) a next

def hash3 (b : Buffer) (i : Nat) : Nat :=
  (b.get i*251 + b.get (i+1)*17 + b.get (i+2))%4096

partial def lengthAt (b : Buffer) (i j k : Nat) : Nat :=
  if i+k = b.size then k else if k = 255 then k else
    if b.get (i+k) = b.get (j+k) then lengthAt b i j (k+1) else k

partial def search (b : Buffer) (prev : Array Nat) (i link fuel best dist : Nat) :
    Nat × Nat :=
  if link = 0 || fuel = 0 || link+4096 ≤ i then (best,dist) else
    let j := link-1
    let k := lengthAt b i j 0
    if best < k then search b prev i prev[j]! (fuel-1) k (i-j)
    else search b prev i prev[j]! (fuel-1) best dist

partial def compress (b : Buffer) (head prev : Array Nat) (i : Nat)
    (out : Buffer) : Buffer :=
  if i = b.size then out else
  if b.size < i+3 then compress b head prev (i+1) ((out.push 0).push (b.get i)) else
    let k := hash3 b i
    let link := head[k]!
    let (len,dist) := search b prev i link 16 0 0
    let head := head.set! k (i+1)
    let prev := prev.set! i link
    if len < 3 then compress b head prev (i+1) ((out.push 0).push (b.get i))
    else
      let token := ((out.push len).push (dist%256)).push (dist/256)
      compress b head prev (i+len) token

partial def digest (b : Buffer) (i : Nat) (h : UInt64) : UInt64 :=
  if i = b.size then h else digest b (i+1) (h*257 + UInt64.ofNat (b.get i))

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let b := input n 0 (Array.mkEmpty ((n+7)/8)) 0
  let out := compress b (Array.replicate 4096 0) (Array.replicate n 0) 0 (reserve n)
  digest out 0 (UInt64.ofNat out.size)
