-- SPDX-License-Identifier: AGPL-3.0-only
import Huffman

def crc32 (bytes : ByteArray) : UInt32 := Id.run do
  let mut crc : UInt32 := 0xffffffff
  for b in bytes.data do
    crc := crc ^^^ b.toUInt32
    for _ in [:8] do
      let mask : UInt32 := if crc &&& 1 == 1 then 0xedb88320 else 0
      crc := (crc >>> 1) ^^^ mask
  return ~~~crc

structure Token where
  symbol : Nat
  distance : Nat := 0
  length : Nat := 1
  deriving Inhabited

def bucket (b : ByteArray) (i : Nat) : Nat :=
  (b[i]!.toNat*257 + b[i+1]!.toNat*17 + b[i+2]!.toNat) % 4096

-- Hash chains bounded both by the sliding window and by search effort.
def bestMatch (b : ByteArray) (i : Nat) (head prev : Array Nat) : Token := Id.run do
  let mut best : Token := { symbol := b[i]!.toNat }
  if i+3 > b.size then return best
  let mut j := head[bucket b i]!
  for _ in [:32] do
    if j >= i || i-j > 4096 then break
    let mut len := 0
    while len < 258 && i+len < b.size && b[j+len]! == b[i+len]! do
      len := len+1
    if len >= 3 && len > best.length then best := ⟨256,i-j,len⟩
    if len = 258 then break
    j := prev[j]!
  return best

def tokenize (b : ByteArray) : Array Token × Array Nat := Id.run do
  let mut head := Array.replicate 4096 b.size
  let mut prev := Array.replicate b.size b.size
  let mut freq := Array.replicate 257 0
  let mut tokens := #[]
  let mut i := 0
  while i < b.size do
    let t := bestMatch b i head prev
    tokens := tokens.push t
    freq := freq.set! t.symbol (freq[t.symbol]!+1)
    for j in [i:i+t.length] do
      if j+3 <= b.size then
        let h := bucket b j
        prev := prev.set! j head[h]!
        head := head.set! h j
    i := i+t.length
  return (tokens,freq)

def encodeBlock (b : ByteArray) : Option ByteArray := do
  let (tokens,freq) := tokenize b
  let lens := codeLengths freq
  let book ← canonical lens
  let mut w : Writer := {}
  w := (w.put b.size 16).put (crc32 b).toNat 32
  for width in lens do w := w.put width 8
  for t in tokens do
    w := w.put book.codes[t.symbol]! lens[t.symbol]!
    if t.symbol = 256 then
      w := (w.put (t.distance-1) 12).put (t.length-3) 8
  return w.finish

def decodeBlock (src : ByteArray) (offset : Nat) : Option (ByteArray × Nat) := do
  let size ← readBits src (8*offset) 16
  let crc ← readBits src (8*offset+16) 32
  guard (size > 0 && size <= 32768 && offset+263 <= src.size)
  let lens := (src.extract (offset+6) (offset+263)).data.map UInt8.toNat
  let book ← canonical lens
  let mut pos := (offset+263)*8
  let mut dst := ByteArray.empty
  while dst.size < size do
    let (sym,next) ← decodeSymbol book src pos
    pos := next
    if sym = 256 then
      let distance := (← readBits src pos 12)+1
      let len := (← readBits src (pos+12) 8)+3
      guard (distance <= dst.size && dst.size+len <= size)
      pos := pos+20
      for _ in [:len] do dst := dst.push dst[dst.size-distance]!
    else dst := dst.push sym.toUInt8
  guard ((crc32 dst).toNat == crc)
  return (dst,(pos+7)/8)

def compress (b : ByteArray) : Option ByteArray := do
  let mut out := "HLZ1".toUTF8
  for i in [0:b.size:32768] do
    out := out ++ (← encodeBlock (b.extract i (min (i+32768) b.size)))
  return out

def decompress (b : ByteArray) : Option ByteArray := do
  guard (b.extract 0 4 == "HLZ1".toUTF8)
  let mut out := ByteArray.empty
  let mut offset := 4
  while offset < b.size do
    let (block,next) ← decodeBlock b offset
    out := out ++ block
    offset := next
  return out

def transform (f : ByteArray → Option ByteArray) (src dst : String) : IO Unit := do
  let some out := f (← IO.FS.readBinFile src)
    | throw (IO.userError "invalid block or CRC32 mismatch")
  IO.FS.writeBinFile dst out

def roundTrip (src : String) : IO Unit := do
  let archive := src ++ ".hlz"
  let restored := src ++ ".restored"
  transform compress src archive
  transform decompress archive restored
  let original ← IO.FS.readBinFile src
  let copy ← IO.FS.readBinFile restored
  unless original == copy && crc32 original == crc32 copy do
    throw (IO.userError "round trip mismatch")
  let bytes := (← IO.FS.readBinFile archive).size
  IO.println s!"{original.size} {bytes} {crc32 copy}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compress",src,dst] => transform compress src dst
  | ["decompress",src,dst] => transform decompress src dst
  | "roundtrip"::files =>
    if files.isEmpty then return 2
    for file in files do roundTrip file
  | _ =>
    IO.eprintln "usage: hlz (compress|decompress) src dst | roundtrip files..."
    return 2
  return 0
