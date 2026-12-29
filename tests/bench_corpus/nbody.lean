-- SPDX-License-Identifier: AGPL-3.0-only
-- Symplectic Euler in astronomical units with G = 1. Each kick applies
-- equal and opposite impulses before any body drifts.
structure Body where
  mass : Float
  x : Float
  y : Float
  z : Float
  vx : Float
  vy : Float
  vz : Float
  deriving Inhabited

def kick (a b : Body) (scale : Float) : Body :=
  { a with vx := a.vx + scale*(b.x-a.x), vy := a.vy + scale*(b.y-a.y),
           vz := a.vz + scale*(b.z-a.z) }

partial def pairs (bs : Array Body) (dt : Float) (i j : Nat) : Array Body :=
  if i+1 = bs.size then bs else
  if j = bs.size then pairs bs dt (i+1) (i+2) else
    let a := bs[i]!
    let b := bs[j]!
    let x := b.x-a.x
    let y := b.y-a.y
    let z := b.z-a.z
    let rr := x*x+y*y+z*z
    let s := dt / (rr * Float.sqrt rr)
    pairs ((bs.set! i (kick a b (s*b.mass))).set! j (kick b a (s*a.mass))) dt i (j+1)

partial def drift (bs : Array Body) (dt : Float) (i : Nat) : Array Body :=
  if i = bs.size then bs else
    let a := bs[i]!
    let p := { a with x := a.x + dt*a.vx, y := a.y + dt*a.vy, z := a.z + dt*a.vz }
    drift (bs.set! i p) dt (i+1)

partial def digest (bs : Array Body) (i : Nat) (h : UInt64) : UInt64 :=
  if i = bs.size then h else
    let a := bs[i]!
    let q := ((h*31+a.x.toBits)*31+a.y.toBits)*31+a.z.toBits
    digest bs (i+1) (((q*31+a.vx.toBits)*31+a.vy.toBits)*31+a.vz.toBits)

partial def advance (n : Nat) (dt : Float) (bs : Array Body) : UInt64 :=
  if n = 0 then digest bs 0 0 else
    advance (n-1) dt (drift (pairs bs dt 0 1) dt 0)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let bs : Array Body := Array.mkEmpty 5
  let bs := bs.push ⟨1,0,0,0,0,0,0⟩
  let bs := bs.push ⟨1/1000,5,0,0,0,44/100,1/100⟩
  let bs := bs.push ⟨3/10000,0,9,0,-1/3,0,0⟩
  let bs := bs.push ⟨4/100000,-19,0,1,0,-23/100,0⟩
  let bs := bs.push ⟨5/100000,0,-30,0,18/100,0,-1/100⟩
  advance n (1/100) bs
