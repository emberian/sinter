-- SPDX-License-Identifier: AGPL-3.0-only
-- A mixed record deliberately puts a raw word before both scanned fields.
structure Packet (α β : Type) where
  salt : UInt64
  first : α
  second : β

-- Both words and the sign bit must come from the chosen side. The
-- instances deliberately use different parts of the record.
instance : Add (Packet Float UInt64) where
  add x y := ⟨x.salt + y.salt, y.first, x.second⟩

instance : BEq (Packet Float UInt64) where
  beq x y := x.second == y.second

instance : Ord (Packet Float UInt64) where
  compare x y := if x.salt < y.salt then .gt else .lt

class MeasureBits (α : Type) where
  measure : α → UInt64

instance : MeasureBits Float where
  measure x := x.toBits + 17

def through {α : Type} [MeasureBits α] (x : α) := MeasureBits.measure x

structure Trail (α : Type) where
  value : α
  ticks : UInt64

instance : Monad Trail where
  pure a := ⟨a, 3⟩
  bind x k :=
    let y := k x.value
    ⟨y.value, x.ticks + y.ticks + 1⟩

def evaluatePacket (x : Packet Float UInt64) (f : Float → UInt64) : UInt64 :=
  f x.first + (UInt64.shiftRight x.second 63) + x.salt

def compute (x : Packet Float UInt64) (offset : UInt64) : Trail UInt64 :=
  -- Keep the second bind observable even if the continuation is pure.
  Bind.bind (pure x : Trail _) fun y =>
    Bind.bind (pure (evaluatePacket y (fun v => through v + offset)) : Trail _) fun word =>
      pure word

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let i := UInt64.ofNat n
  let a : Packet Float UInt64 := Packet.mk (i + 2) (Float.ofBits 0) (0x8000000000000000 + i)
  let b : Packet Float UInt64 := Packet.mk 3 (Float.ofBits (0xbff0000000000000 + i)) i
  let p := a + b
  if p == a then
    match compare p a with
    | .lt =>
      let result := compute p i
      result.value + result.ticks
    | _ => 0
  else 0
