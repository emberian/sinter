-- SPDX-License-Identifier: AGPL-3.0-only
-- Native layout probes. The host keeps aliases live across updates.
structure Octet where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  deriving Inhabited

structure Particle where
  pos : Float × Float
  id : UInt64
  deriving Inhabited

def rawWords (x : UInt64) := (Array.mkEmpty 2).push x
def rawMore (a : Array UInt64) (x : UInt64) := a.push x
def rawSet (a : Array UInt64) (i : Nat) (x : UInt64) := a.setIfInBounds i x
def rawDefault (a : Array UInt64) (i : Nat) (x : UInt64) := a.getD i x
def rawPairs (n : Nat) (x y : UInt64) : Array (Float × Float) :=
  Array.replicate n (Float.ofBits x, Float.ofBits y)
def rawSwap (a : Array (Float × Float)) := a.swapIfInBounds 0 1
def rawPairSet (a : Array (Float × Float)) (i : Nat) (x y : UInt64) :=
  a.set! i (Float.ofBits x, Float.ofBits y)
def rawPairRead (a : Array (Float × Float)) (i : Nat) :=
  let xy := a[i]!
  xy.1.toBits ^^^ xy.2.toBits
private def selectBits (xy : Float × Float) :=
  if xy.1 < xy.2 then xy.1.toBits else xy.2.toBits
def rawPairSelect (a : Array (Float × Float)) (i : Nat) :=
  selectBits a[i]!
def rawOctets (x : UInt64) : Array Octet :=
  #[⟨x,2,3,4,5,6,7,8⟩]
private def swapEnds (p : Octet) : Octet := {p with a := p.h, h := p.a}
def rawOctetUpdate (a : Array Octet) := a.set! 0 (swapEnds a[0]!)
def rawGrow (a : Array Octet) (x : UInt64) :=
  a.push ⟨x,10,11,12,13,14,15,16⟩
def rawNested (x y : UInt64) : Array Particle :=
  (Array.mkEmpty 1).push ⟨(Float.ofBits x, Float.ofBits y),x⟩
private def swapPosition (p : Particle) : Particle :=
  let pos := p.pos
  {p with pos := (pos.2, pos.1)}
def rawNestedUpdate (a : Array Particle) := a.set! 0 (swapPosition a[0]!)
def rawEscape (a : Array Particle) := a[0]!
def rawNarrow (x : UInt32) := (Array.mkEmpty 1).push x
def rawByte (x : UInt8) := (ByteArray.emptyWithCapacity 1).push x
def rawByteGrow (a : ByteArray) (x : UInt8) := a.push x
def rawByteRead (a : ByteArray) : UInt8 :=
  if h : 0 < a.size then a.uget 0 (by exact h) else 0
def rawByteChange (a : ByteArray) (x : UInt8) :=
  if h : 0 < a.size then a.uset 0 x (by exact h) else a
def rawModify (a : Array UInt64) (i : Nat) := a.modify i fun v => v + 1
def rawList (a : Array UInt64) := a.toList.toArray
def rawFirst (a : Array UInt64) : UInt64 :=
  if h : 0 < a.size then a.uget 0 (by exact h) else 0
def rawFirstSet (a : Array UInt64) (x : UInt64) :=
  if h : 0 < a.size then a.uset 0 x (by exact h) else a
def raw16 (x : UInt16) := (Array.mkEmpty 1).push x
def raw8 (x : UInt8) := (Array.mkEmpty 1).push x
def rawBool (x : Bool) := (Array.mkEmpty 1).push x
def rawChar (x : Char) := (Array.mkEmpty 1).push x
