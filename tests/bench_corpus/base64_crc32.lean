-- SPDX-License-Identifier: AGPL-3.0-only
def encodeDigit (v : Nat) : UInt8 :=
  UInt8.ofNat (if v < 26 then 65+v else if v < 52 then 71+v
    else if v < 62 then v-4 else if v = 62 then 43 else 47)

def decodeDigit (c : Nat) : Nat :=
  if 97 ≤ c then c-71 else if 65 ≤ c then c-65 else if c = 61 then 0
  else if 48 ≤ c then c+4 else if c = 43 then 62 else 63

partial def encode (b : ByteArray) (i : Nat) (a : ByteArray) : ByteArray :=
  if b.size ≤ i then a else
    let y := if i+1 < b.size then b[i+1]!.toNat else 0
    let z := if i+2 < b.size then b[i+2]!.toNat else 0
    let v := b[i]!.toNat*65536 + y*256 + z
    let a := (a.push (encodeDigit (v/262144))).push (encodeDigit (v/4096%64))
    let a := a.push (if i+1 < b.size then encodeDigit (v/64%64) else UInt8.ofNat 61)
    encode b (i+3) (a.push (if i+2 < b.size then encodeDigit (v%64) else UInt8.ofNat 61))

partial def decode (b : ByteArray) (i : Nat) (a : ByteArray) : ByteArray :=
  if i = b.size then a else
    let c := b[i+2]!.toNat
    let d := b[i+3]!.toNat
    let v := decodeDigit b[i]!.toNat * 262144 + decodeDigit b[i+1]!.toNat * 4096 +
      decodeDigit c * 64 + decodeDigit d
    let a := a.push (UInt8.ofNat (v/65536))
    let a := if c = 61 then a else a.push (UInt8.ofNat (v/256%256))
    decode b (i+4) (if d = 61 then a else a.push (UInt8.ofNat (v%256)))

partial def bits (c : UInt32) (n : Nat) : UInt32 :=
  if n = 0 then c else
    let x := UInt32.shiftRight c 1
    bits (if UInt32.land c 1 = 0 then x else UInt32.xor x 0xedb88320) (n-1)

partial def crc (b : ByteArray) (i : Nat) (c : UInt32) : UInt32 :=
  if i = b.size then UInt32.complement c else
    crc b (i+1) (bits (UInt32.xor c (UInt32.ofNat b[i]!.toNat)) 8)

partial def fill (n seed : Nat) (b : ByteArray) : ByteArray :=
  if b.size = n then b else
    let s := seed*48271%2147483647
    fill n s (b.push (UInt8.ofNat (s%256)))

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let b := fill n 42 (ByteArray.emptyWithCapacity n)
  let enc := encode b 0 (ByteArray.emptyWithCapacity (4*(n+2)/3))
  let dec := decode enc 0 (ByteArray.emptyWithCapacity n)
  if dec = b then
    UInt64.ofNat (crc enc 0 0xffffffff).toNat * 4294967296 + UInt64.ofNat (crc dec 0 0xffffffff).toNat
  else 0
