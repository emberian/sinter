-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

-- The Benchmarks Game LCG and cumulative distributions. Percentages
-- use fixed-point integer thresholds, with a shared generator state.
def nextSeed (seed : Nat) : Nat :=
  (seed*3877 + 29573) % 139968

def iub : List (Char × Nat) :=
  [('a',2700),('c',3900),('g',5100),('t',7800),
   ('B',8000),('D',8200),('H',8400),('K',8600),('M',8800),
   ('N',9000),('R',9200),('S',9400),('V',9600),('W',9800),('Y',10000)]

def human : List (Char × Nat) :=
  [('a',3029549427),('c',5009432432),('g',6984905498),('t',10000000000)]

def draw (s scale : Nat) : List (Char × Nat) → Char
  | [] => 't'
  | (c,limit)::rest =>
    if s*scale < 139968*limit then c else draw s scale rest

def writeRandom (dst : IO.FS.Handle) (dist : List (Char × Nat))
    (scale n start : Nat) : IO Nat := do
  let mut seed := start
  let mut line := ""
  for i in [:n] do
    seed := nextSeed seed
    line := line.push (draw seed scale dist)
    if i%60 = 59 then
      dst.putStrLn line
      line := ""
  if !line.isEmpty then dst.putStrLn line
  return seed

def writeRepeat (dst : IO.FS.Handle) (n : Nat) : IO Unit := do
  let motif := "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGGGAGGCCGAGG".toList.toArray
  let mut line := ""
  for i in [:n] do
    line := line.push motif[i%motif.size]!
    if i%60 = 59 then
      dst.putStrLn line
      line := ""
  if !line.isEmpty then dst.putStrLn line

def writeFasta (path : String) (n : Nat) : IO Unit := do
  let dst ← IO.FS.Handle.mk path .write
  dst.putStrLn ">ONE repeat"
  writeRepeat dst (2*n)
  dst.putStrLn ">TWO ambiguity codes"
  let seed ← writeRandom dst iub 10000 (3*n) 42
  dst.putStrLn ">THREE random"
  let _ ← writeRandom dst human 10000000000 (5*n) seed
  dst.flush

def baseValue (c : Char) : Option Nat :=
  match c.toUpper with
  | 'A' => some 0
  | 'C' => some 1
  | 'G' => some 2
  | 'T' => some 3
  | _ => none

abbrev Counts := Std.HashMap Nat Nat

-- Each additional base shifts in two bits. A power-of-four modulus
-- removes precisely the oldest base without ever re-hashing a window.
def countWindows (path : String) (k : Nat) : IO (Nat × Counts) := do
  let src ← IO.FS.Handle.mk path .read
  let modulus := 4^k
  let mut counts : Counts := {}
  let mut reading := false
  let mut length := 0
  let mut key := 0
  repeat
    let raw ← src.getLine
    if raw.isEmpty then break
    if raw.startsWith ">" then
      if reading then break
      reading := raw.startsWith ">THREE "
      continue
    if !reading then continue
    for c in raw.trimAscii.toString.toList do
      let some value := baseValue c | throw (IO.userError "invalid base")
      key := (key*4 + value) % modulus
      length := length+1
      if length >= k then
        counts := counts.insert key (counts.getD key 0 + 1)
  if length < k then throw (IO.userError "missing or short third record")
  return (length+1-k,counts)

def spell (key k : Nat) : String := Id.run do
  let alphabet := #['A','C','G','T']
  let mut result := ""
  for i in [:k] do
    result := result.push alphabet[key / (4^(k-1-i)) % 4]!
  return result

def summarize (path : String) (k : Nat) : IO Unit := do
  let (windows,counts) ← countWindows path k
  let mut total := 0
  let mut digest := 0
  let mut best := 0
  let mut peak := 0
  for (key,freq) in counts do
    total := total + freq
    digest := (digest + (key+1)*(freq*freq+freq)) % 1000000007
    if freq > peak || (freq == peak && key < best) then
      best := key
      peak := freq
  if total != windows then throw (IO.userError "window count mismatch")
  IO.println s!"{k} {total} {counts.size} {spell best k} {peak} {digest}"

def main (args : List String) : IO UInt32 := do
  let [file,size] := args
    | IO.eprintln "usage: fasta output.fa N"
      return 2
  let some n := size.toNat? | return 2
  writeFasta file n
  for k in [1,2,3,4,6,12] do
    summarize file k
  return 0
