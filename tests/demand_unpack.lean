/- SPDX-License-Identifier: AGPL-3.0-only -/

structure Vec2 where
  x : UInt64
  y : UInt64

structure Particle where
  pos : Vec2
  vel : Vec2

-- Same values behind an open field declaration, retaining both boxes.
structure PairOf (α : Type) where
  pos : α
  vel : α

def makeParticle (n : UInt64) : Particle :=
  ⟨⟨n, UInt64.add n n⟩, ⟨UInt64.mul n n, UInt64.add n (UInt64.mul n n)⟩⟩

def makeBoxed (n : UInt64) : PairOf Vec2 :=
  ⟨⟨n, UInt64.add n n⟩, ⟨UInt64.mul n n, UInt64.add n (UInt64.mul n n)⟩⟩

def stepParticle (p : Particle) (t : UInt64) : UInt64 :=
  UInt64.add (UInt64.add p.pos.x (UInt64.mul t p.vel.x))
    (UInt64.mul t (UInt64.add p.pos.y (UInt64.mul t p.vel.y)))

def stepBoxed (p : PairOf Vec2) (t : UInt64) : UInt64 :=
  UInt64.add (UInt64.add p.pos.x (UInt64.mul t p.vel.x))
    (UInt64.mul t (UInt64.add p.pos.y (UInt64.mul t p.vel.y)))

def physicsFlat (n t : UInt64) : UInt64 := stepParticle (makeParticle n) t
def physicsBoxed (n t : UInt64) : UInt64 := stepBoxed (makeBoxed n) t

def escapeParticle (n : UInt64) : Vec2 := (makeParticle n).vel

-- The list pointer must precede all three raw words after flattening.
structure Sample where
  position : Vec2
  history : List Nat
  ticks : UInt64

def makeSample (n : UInt64) : Sample :=
  ⟨⟨n, UInt64.add n n⟩, [7], UInt64.mul n n⟩

def sampleValue (n : UInt64) : UInt64 :=
  let s := makeSample n
  UInt64.add s.position.y s.ticks
