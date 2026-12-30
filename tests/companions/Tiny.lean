-- SPDX-License-Identifier: AGPL-3.0-only
def viaId (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 17
  for i in [:n] do h := h*131 + i.toUInt64
  return h
def viaWhile (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 17
  let mut i := 0
  while i < n do
    h := h*131 + i.toUInt64
    i := i + 1
  return h
def viaST (n : Nat) : UInt64 := runST fun _ => do
  let mut h : UInt64 := 17
  for i in [:n] do h := h*131 + i.toUInt64
  return h

def stepped (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 0x8000000000000000
  for i in [3:n:2] do
    if i > 13 then break
    h := h + i.toUInt64
  return h

def unicode (n : Nat) : UInt64 := Id.run do
  let s := "aΩ水🌒" ++ toString n
  let mut h := mixHash (hash s) n.toUInt64
  for c in s do
    h := h * 131 + c.toNat.toUInt64
  for a in #[h, 0x8000000000000000] do
    h := h * 131 + a
  return h

def angle (n : Nat) : Float :=
  Float.ofBits (#[0, 0x8000000000000000, 0x3ff921fb54442d18, 0x400921fb54442d18,
                 0xbfe8000000000000, 0x410fffffffffffff, 0x4110000000000000,
                 0x44b52d02c7e14af6, 0xfed0123456789abc, 0x7fefffffffffffff] : Array UInt64)[n%10]!

def sine (n : Nat) := (angle n).sin.toBits
def cosine (n : Nat) := (angle n).cos.toBits

-- Several live captures, two wide fields and an array sharing a snapshot.
def mixedLoop (n : Nat) : UInt64 := Id.run do
  let a := n + 7
  let b := n + 11
  let mut h : UInt64 := 0x8000000000000011
  let mut x : Float := 0.5
  let mut ys : Array Nat := #[n]
  let snapshot := ys
  for i in [:n] do
    if i == 37 then break
    ys := ys.push (a * i + b)
    if i % 3 == 1 then continue
    x := x + Float.ofNat ys[i]!
    h := h * 131 + i.toUInt64
  return h ^^^ x.toBits ^^^ (ys.back! + snapshot.size).toUInt64

def bigRange (n : Nat) : UInt64 := Id.run do
  let start := 2^100 + n
  let mut h : UInt64 := 17
  for i in [start:start+5] do
    h := h * 131 + i.toUInt64
  for i in [n:start+2:2^99] do
    h := h * 257 + (i / (2^97)).toUInt64
  for i in [2^60-1:2^60+n:2^60] do
    h := h * 131 + i.toUInt64
  return h

@[noinline] def opaqueStep (i : Nat) (p : Nat × UInt64) : ForInStep (Nat × UInt64) :=
  if i == 9 then .done p else .yield (p.1+i, p.2*257+i.toUInt64)

def opaqueLoop (n : Nat) : UInt64 :=
  let p := Id.run (ForIn.forIn [:n] (0, 0x8000000000000001) (fun i s => pure (opaqueStep i s)))
  p.1.toUInt64 ^^^ p.2

-- The step, nested product, and captures should need no allocation.
def flatLoop (n : Nat) : UInt64 := Id.run do
  let seed := n.toUInt64
  let a := seed + 13
  let b := seed + 29
  let mut h : UInt64 := 0x8000000000000001
  let mut x : Float := 0.5
  let mut j := 0
  for i in [:n] do
    h := h * a + i.toUInt64 + b
    j := j + 1
    x := x + 0.25
  return h ^^^ x.toBits ^^^ j.toUInt64

def folded (n : Nat) : UInt64 :=
  let words := #[n, n+1, n+2, n+3]
  let (s,h) := words.foldl (fun (s,h) i => (s+i,h*131+i.toUInt64)) (0,0x8000000000000011)
  let v := [n,s].foldl (fun a i => a*257+i.toUInt64) h
  "aλ水".foldl (fun a c => a*131+c.toNat.toUInt64) v

-- With spare capacity the loop can transfer ownership on each backedge.
def bufferLoop (n : Nat) : UInt64 := Id.run do
  let mut xs : Array Nat := Array.mkEmpty n
  let mut h : UInt64 := 17
  for i in [:n] do
    xs := xs.push (i+1)
    h := h*131 + xs.size.toUInt64
  if xs.isEmpty then return h
  return h ^^^ xs[n/2]!.toUInt64

-- Exercise the empty case and repeated pops with a surviving alias.
def popSnapshot (n : Nat) : UInt64 := Id.run do
  let mut xs : Array UInt64 := #[]
  for i in [:n%13] do
    xs := xs.push (0x8000000000000000 + i.toUInt64)
  let keep := xs
  let mut h : UInt64 := 17
  for _ in [:14] do
    xs := xs.pop
    if !xs.isEmpty then h := h*257 + xs.back!
  return keep.foldl (fun a x => a*131 + x) h
