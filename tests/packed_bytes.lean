/- SPDX-License-Identifier: AGPL-3.0-only -/

/-- Keep aliases live on both writes. Exercise the array bridge, clipped
    copies, growth, scalar truncation and all four UTF-8 sequence lengths. -/
def packedTest (a b : ByteArray) : ByteArray :=
  let y := a.push 255
  let z := a.set! 1 254
  let w := ByteArray.mk z.data
  let t := w.copySlice 1 w 0 3
  let u := (a ++ y) ++ (z ++ t)
  let s := String.ofList ['A', Char.ofNat 955, '☃', '𐐷']
  let label := String.ofList s.toList ++ toString s.length ++ toString s.utf8ByteSize
  if s == "Aλ☃𐐷" then
    let v := ((b[0]! + 255) <<< 9) ^^^ 15
    (((u ++ label.toUTF8).push v).push (w.get! 1)) ++ b.extract 1 9
  else ByteArray.empty

def packedRoundTrip (a b : ByteArray) : ByteArray :=
  (a.push b[0]!).set! a.size 17

def packedText (a b : ByteArray) : ByteArray :=
  match String.fromUTF8? a with
  | none => b
  | some s => (String.ofList s.toList ++ toString s.length).toUTF8

def packedIndices (a b : ByteArray) : ByteArray :=
  if h : 0 < a.size then
    let i := (0 : USize)
    let x := a.uget i (by exact h)
    let y := a.get 0 h
    let changed := a.uset i 0xaa (by exact h)
    let other := a.set 0 0xbb h
    let str := String.ofList [Char.ofNat 0xd800, Char.ofNat 0x110000]
    let buf := ByteArray.emptyWithCapacity 10
    let v := (((0xffff : UInt16) + 2) <<< 17).toUInt8
    let buf := (((buf.push x).push y).push changed[0]!).push other[0]!
    (((buf.push v).push a.size.toUInt8).push a[0]!) ++ str.toUTF8
  else b

private def sameViaClass {α : Type} [BEq α] (a b : α) := a == b

def packedEquality (a b : ByteArray) : ByteArray :=
  let s := String.ofList [Char.ofNat a[0]!.toNat]
  let t := String.ofList [Char.ofNat b[0]!.toNat]
  if sameViaClass s t then a else b

/-- Explicit test of the operational tag query used by generated matching code. -/
inductive TagCase where
  | empty
  | full (n : Nat)
  | endCase

unsafe def packedTags (a b : ByteArray) : ByteArray :=
  let x := getObjTagNat TagCase.empty
  let y := getObjTagNat (TagCase.full a.size)
  let z := getObjTagNat TagCase.endCase
  ((b.push x.toUInt8).push y.toUInt8).push z.toUInt8

/-- The displacement encoders truncate signed words, while instruction
    selection also observes the sign-extended value. -/
def packedDisplacement (a b : ByteArray) : ByteArray :=
  let d := Int.sub (Int.ofNat a.size) (Int.ofNat b.size)
  let w := Int32.ofInt d
  let p := ByteArray.empty.push (Int8.ofInt d).toUInt8
  let p := p.push (w.toUInt32 >>> 24).toUInt8
  p.push (if w.toInt < 0 then 1 else 0)

private def captureCall (f : Nat → UInt8) (offset : Nat) := f (offset + 1)

/-- Capturing a full word must preserve its most significant bit even
    when the closure itself has a generic, scanned environment. -/
def packedCapture (a b : ByteArray) : ByteArray :=
  let w := 0xfedcba9876543210 + a.size.toUInt64
  b.push (captureCall (fun i => (w >>> i.toUInt64).toUInt8) 55)
