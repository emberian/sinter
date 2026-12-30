/- SPDX-License-Identifier: AGPL-3.0-only -/
import Init.Data.List.ToArrayImpl

/- Differential entry. Exercise a mixed physical layout, a shared parent,
   an independently shared field, repeated projections, and a list of
   pointers that outlives the source array. -/
structure State where
  stamp : UInt64
  data : Array Nat
  spare : Array Nat

def step (s : State) (n : Nat) : State :=
  { s with data := s.data.set! 0 n, spare := s.spare.push n }

def rotate (s : State) : State :=
  { s with data := s.data.swapIfInBounds 0 1 }

def keepBoth (s : State) (n : Nat) : State :=
  ⟨s.stamp, s.data.set! 0 n, s.data⟩

def unpack (xs : List (Array Nat)) : Array (Array Nat) :=
  List.toArrayAux xs #[#[73]]

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let a := Array.mk [n, n+1, n+2]
  let b := ([n+3,n+4] : List Nat).toArray
  let s : State := ⟨0x8000000000000001, a, b⟩
  let t := step s 41
  let saved := t.data
  let u := rotate t
  let v := keepBoth u 17
  let arrays := unpack (#[s.data, saved, v.spare, v.data, v.spare].toList)
  let bytes := "λ🦊".toUTF8
  let more := (bytes ++ bytes).push (UInt8.ofNat n)
  let words : Array UInt64 := #[0x8000000000000042, UInt64.ofNat n]
  let copy := words.toList.toArray
  let empty := (Array.mk ([] : List Nat)).toList.toArray
  let h := (((((arrays[0]![0]! * 131 + arrays[1]![0]!) * 131 + arrays[2]![0]!) * 131 +
    arrays[3]![0]!) * 131 + arrays[4]![0]!) * 131 + arrays[5]![1]!) * 131 + empty.size
  let h := UInt64.ofNat (h + s.spare.size)
  let h : UInt64 := ((h * (257 : UInt64) + UInt64.ofNat bytes[0]!.toNat) * (257 : UInt64) +
    UInt64.ofNat more[11]!.toNat) * (257 : UInt64) + UInt64.ofNat more[12]!.toNat
  UInt64.shiftRight v.stamp 60 + copy[0]! + copy[1]! + h
