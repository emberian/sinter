-- SPDX-License-Identifier: AGPL-3.0-only
-- Scan a byte slice of a JSON array. Skip escaped quotes, numbers inside
-- strings and punctuation. Sum signed decimal amounts in hundredths.
def appendBytes (a : ByteArray) (s : String) := a ++ s.toUTF8

partial def records (n : Nat) (a : ByteArray) : ByteArray :=
  if n = 0 then appendBytes a "]" else
    let a := appendBytes a "{\"id\":"
    let a := a.push (UInt8.ofNat (48+n%10))
    let a := appendBytes a ",\"msg\":\"x\\\"123\",\"amt\":"
    let a := if n%3 = 0 then appendBytes a "-" else a
    let a := (a.push (UInt8.ofNat (49+n%9))).push (UInt8.ofNat (48+n%10))
    let a := appendBytes a ".25}"
    records (n-1) (if n = 1 then a else appendBytes a ",")

partial def skipString (b : ByteArray) (i stop : Nat) : Nat :=
  if stop ≤ i then stop else
    let c := b[i]!.toNat
    if c = 34 then i+1 else skipString b (if c = 92 then i+2 else i+1) stop

partial def number (b : ByteArray) (i stop v scale : Nat) : Nat × Nat :=
  if i = stop then (i,v*100/scale) else
    let c := b[i]!.toNat
    if c = 46 then number b (i+1) stop v 0 else
    if 48 ≤ c && c ≤ 57 then
      number b (i+1) stop (v*10+c-48) (if scale = 0 then 10 else if scale = 1 then 1 else scale*10)
    else (i,v*100/scale)

partial def scan (b : ByteArray) (i stop count : Nat) (sum : Int) : UInt64 :=
  if stop ≤ i then UInt64.ofNat (count*1000000000 + sum.natAbs) else
    let c := b[i]!.toNat
    if c = 34 then scan b (skipString b (i+1) stop) stop count sum else
    if c = 123 then scan b (i+1) stop (count+1) sum else
    if c = 45 || (48 ≤ c && c ≤ 57) then
      let (j,v) := number b (if c = 45 then i+1 else i) stop 0 1
      scan b j stop count (if c = 45 then sum-Int.ofNat v else sum+Int.ofNat v)
    else scan b (i+1) stop count sum

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let b := records n "log:[".toUTF8
  scan b 4 b.size 0 0
