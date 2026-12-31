import Checker

namespace Probe

@[noinline] def cold (x : UInt64) := x + 1
@[noinline] def five (a b c d e : UInt64) :=
  ((a * b - c) ^^^ (d >>> e)) + (a <<< e)
@[noinline] def atIndex (xs : Array UInt64) (i : USize) (h : i.toNat < xs.size) :=
  xs.uget i h
@[noinline] def size (xs : Array UInt64) := xs.usize
@[noinline] def choose (i : UInt8) (a b : Array UInt64) :=
  if i == 0 then a else b
@[noinline] def narrow (x k : UInt16) : UInt16 := (x + 1) <<< k
@[noinline] def mul32 (x : UInt32) := x * x
@[noinline] def first (a : @& Array Nat) (h : 0 < a.size) : Nat :=
  a.uget 0 (by simpa)
@[noinline] def pair (a b : Nat) := (b, a)
@[noinline] def larger (a b : Nat) := if a < b then a + b else a - b
@[noinline] def unsupported (s : String) := s.utf8ByteSize
@[noinline] def bump (n : IO.Ref Nat) : IO Unit := n.modify (· + 1)
@[noinline] def rotate (x : UInt64) := (x <<< 9) ||| (x >>> 55)
@[noinline] def viaClosure (f : UInt64 → UInt64) (x : UInt64) := f x

partial def swapLoop (left right k : UInt64) : UInt64 :=
  if k == 0 then left else swapLoop right left (k - 1)

-- The last stack slot is the countdown. All fifteen data words cross
-- register/stack boundaries in a cycle before the value returns to the front.
partial def wideLoop (a b c d e f g h i j k l m n o steps : UInt64) : UInt64 :=
  if steps == 0 then a else wideLoop b c d e f g h i j k l m n o a (steps - 1)

def checks : IO Unit := do
  let counter ← IO.mkRef 0
  let xs : Array UInt64 := #[0, 18446744073709551615, 1, 42, 12345678, 65536, 88, 11]
  unless cold xs[1] == 0 do throw <| IO.userError "cold"
  let mut acc := 0
  for i in [:96] do
    let j := (i % 8).toUSize
    let tmp := if i % 2 == 0 then xs else xs.push i.toUInt64
    unless size tmp == (if i%2 == 0 then 8 else 9) do throw <| IO.userError "size"
    if h : j.toNat < xs.size then
      let x := atIndex xs j h
      unless x == xs[i%8]! do throw <| IO.userError "index"
      unless narrow x.toUInt16 i.toUInt16 == ((x + 1) <<< (i%16).toUInt64).toUInt16 do
        throw <| IO.userError "narrow"
      unless mul32 x.toUInt32 == (x*x).toUInt32 do throw <| IO.userError "mul32"
      let y := five x 31 42 (~~~x) i.toUInt64
      let z := viaClosure rotate y
      let b := (2^130 : Nat) + i
      let a := if i%2 == 0 then b+2 else 7
      unless first #[b, a] (by simp) == b do throw <| IO.userError "owned"
      let as := choose (i%2).toUInt8 xs tmp
      unless as == tmp do throw <| IO.userError "choose"
      let (p, q) := pair a b
      unless p == b && q == a do throw <| IO.userError "pair"
      let n := larger q p
      unless n == (if i%2 == 0 then 2 else b+7) do throw <| IO.userError "nat"
      acc := acc + z.toNat + n + unsupported (toString b)
    bump counter
  unless (← counter.get) == 96 do throw <| IO.userError "state"
  unless swapLoop 3 7 20001 == 7 do throw <| IO.userError "parallel copy"
  for i in [:15] do
    unless wideLoop 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 (3000 + i.toUInt64) == i.toUInt64 + 1 do
      throw <| IO.userError "wide parallel copy"
  unless acc == 65334214448820184985589890849889636760366 do throw <| IO.userError "checksum"
  IO.println s!"probe {acc}"

#eval checks

@[noinline] def natOps (x y : Nat) :=
  (x + y, x - y, x * y, decide (x < y), decide (x ≤ y), decide (x = y))

-- Cross the immediate boundary in both directions and exercise promotion
-- from two small operands. The printed results are compared to stock Lean.
#eval show IO Unit from do
  let cases : List Nat := [0, 1, 2, 2^31, 2^32, 2^63-1, 2^63, 2^130]
  for x in cases do
    for y in cases do
      IO.println (natOps x y)

-- Exercise the same inline C externs used by signed tactic comparisons.
-- Reuse each input after arithmetic, including both division conventions.
@[noinline] def intOps (x y : Int) :=
  (x + y, x - y, x * y, -x, x / y, x % y, x.tdiv y, x.tmod y,
   x.natAbs, decide (x < y), decide (x ≤ y), decide (x = y))

@[noinline] def fromMagnitude (n d : Nat) :=
  (Int.ofNat n, Int.negSucc n, n / d, n % d, mixHash n.toUInt64 d.toUInt64)

#eval show IO Unit from do
  let cases : List Int := [0, 1, -1, 7, -11, 2^31-1, -(2^31), 2^31, -(2^31)-1, 2^130, -(2^130)]
  for x in cases do
    for y in cases do
      IO.println (intOps x y)
      IO.println (fromMagnitude x.natAbs y.natAbs)

-- Check equality through embedded NULs, then reuse the borrowed values.
@[noinline] def compareEntries (xs : @& Array String) (x y : @& String) :=
  (xs.size, decide (x = y))

#eval show IO Unit from do
  let xs := #["", "α\x00β", "α\x00γ", "α\x00β"]
  for x in xs do
    for y in xs do
      IO.println (compareEntries xs x y, x.utf8ByteSize, y.utf8ByteSize)

end Probe

#models emptyModels : 4 [] = 16
#models unsatModels : 5 [(1,0), (0,1)] = 0
#models smallModels : 8 [(3,0), (4,2)] = 128
