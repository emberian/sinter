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

-- Exercise a loop-carried buffer, a nested state, both step exits and
-- a callback operating directly on the two words of a row.
def rawLoop (n stop : Nat) : Array (UInt64 × UInt64) := Id.run do
  let mut a := Array.replicate 1 ((0 : UInt64), (1 : UInt64))
  let mut x : UInt64 := 1
  let mut y : UInt64 := 2
  for i in List.range n do
    if i == stop then break
    a := a.modify 0 fun row => (row.1 + x, row.2 + y)
    x := x + 1
    y := y + 2
  return a

def rawFold (n : Nat) : UInt64 :=
  let state := (List.range n).foldl (fun (s : UInt64 × UInt64 × UInt64) i =>
    (s.1 + s.2.1, s.2.1 + s.2.2, s.2.2 + i.toUInt64)) (1,2,3)
  state.1 + state.2.1 + state.2.2

structure Sample where
  sum : UInt64
  weight : UInt64
  count : UInt64

def rawRecord (n : Nat) : UInt64 := Id.run do
  let mut s : Sample := ⟨1,2,3⟩
  for i in [:n] do
    s := ⟨s.sum + s.weight, s.weight + s.count, s.count + i.toUInt64⟩
  return s.sum + s.weight + s.count

private def checkedLoop (n : Nat) : Except Nat (Nat × Nat) := do
  let mut a := 1
  let mut b := 2
  for i in [:n] do
    if i == 9 then throw (a + b)
    a := a + 1
    b := b + 2
  return (a,b)

def rawExcept (n : Nat) : Nat :=
  match checkedLoop n with
  | .ok (a,b) => a + b
  | .error e => 100 + e

private def optionalLoop (n : Nat) : Option (Nat × Nat) := do
  let mut a := 1
  let mut b := 2
  for i in [:n] do
    guard (i < 9)
    a := a + 1
    b := b + 2
  return (a,b)

def rawOption (n : Nat) : Nat :=
  match optionalLoop n with
  | some (a,b) => a + b
  | none => 0

-- Compile these roots separately. The second write must invalidate
-- the flat representation even if it is discovered after allocation.
def literalRows (n : Nat) : Nat :=
  let a := Array.replicate (n+1) 7
  (a.setIfInBounds n 11)[n]?.getD 0

def dynamicRows (n : Nat) : Nat :=
  let a := Array.replicate 1 7
  (a.setIfInBounds 0 n)[0]?.getD 0

-- Nat prevents the type-directed flat layout. In this closed loop the
-- only Nat field is an immediate, and the other column varies per row.
private partial def fillPairs (n : Nat) (a : Array (UInt32 × Nat)) : Array (UInt32 × Nat) :=
  if n = 0 then a else fillPairs (n-1) (a.push (n.toUInt32,22))

def closedPairs (n : Nat) : Nat :=
  let a := fillPairs n (Array.mkEmpty n)
  a[n/2]!.1.toNat + a.size
