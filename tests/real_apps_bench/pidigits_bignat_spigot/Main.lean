-- SPDX-License-Identifier: AGPL-3.0-only
/- Spigot based on the interval image of a linear fractional map.
   We use the triangular case (q*x + r)/t. The residual tail is always
   in [3,4]. No floating point approximation or precomputed digit table
   is used for extraction. -/
structure Lft where
  q : Int
  r : Int
  t : Int
  deriving Inhabited

def identityLft : Lft := ⟨1,0,1⟩

-- Right composition with x ↦ 2 + k*x/(2*k+1).
def refine (z : Lft) (k : Nat) : Lft :=
  let m : Int := k
  let d := 2*m+1
  { q := z.q*m
    r := (2*z.q+z.r)*d
    t := z.t*d }

-- Left composition with x ↦ 10*(x-digit). The translation is
-- generally negative, even though the remaining digits are positive.
def extract (z : Lft) (digit : Int) : Lft :=
  { q := z.q*10
    r := (z.r - digit*z.t)*10
    t := z.t }

def atEndpoint (z : Lft) (x : Int) : Int :=
  (z.q*x + z.r) / z.t

def safeDigit (z : Lft) : Option Int :=
  if z.q > z.t then none else
    let lower := atEndpoint z 3
    let upper := atEndpoint z 4
    if lower = upper then some lower else none

structure DigitStream where
  lft : Lft := identityLft
  nextTerm : Nat := 1
  emitted : Nat := 0
  deriving Inhabited

partial def nextDigit (s : DigitStream) : Int × DigitStream :=
  match safeDigit s.lft with
  | some digit =>
    (digit, { s with
      emitted := s.emitted+1
      lft := extract s.lft digit })
  | none =>
    nextDigit {
      s with
      lft := refine s.lft s.nextTerm
      nextTerm := s.nextTerm+1 }

-- Buffer just the current line, including the final short group.
structure Row where
  text : String := ""
  count : Nat := 0
  deriving Inhabited

def Row.appendDigit (row : Row) (digit : Int) : Row :=
  { text := row.text.push (Char.ofNat (48+digit.toNat))
    count := row.count+1 }

def Row.padded (row : Row) : String := Id.run do
  let mut s := row.text
  for _ in [row.count:10] do
    s := s.push ' '
  return s

def Row.write (row : Row) (position : Nat) : IO Unit := do
  IO.println (row.padded ++ "\t:" ++ toString position)

def checkDigit (digit : Int) (position : Nat) : IO Unit := do
  if digit < 0 || digit > 9 then
    throw (IO.userError "spigot emitted a non-digit")
  if position = 1 && digit != 3 then
    throw (IO.userError "bad integer part")

def generate (n : Nat) : IO Unit := do
  let mut s : DigitStream := {}
  let mut row : Row := {}
  for _ in [:n] do
    let (digit,next) := nextDigit s
    if next.nextTerm < s.nextTerm || next.lft.t <= 0 then
      throw (IO.userError "invalid refinement state")
    s := next
    checkDigit digit s.emitted
    row := row.appendDigit digit
    if row.count = 10 then
      row.write s.emitted
      row := {}
  if row.count != 0 then
    row.write s.emitted
  if s.emitted != n then
    throw (IO.userError "unexpected end of digit stream")

def usage : IO UInt32 := do
  IO.eprintln "usage: pidigits [positive-decimal-count]"
  return 2

-- A missing argument selects the full benchmark.
def parseCount (args : List String) : Option Nat :=
  match args with
  | [] => some 3000
  | [s] => s.toNat?
  | _ => none

def main (args : List String) : IO UInt32 := do
  match parseCount args with
  | none => usage
  | some 0 => usage
  | some n =>
    try
      generate n
      return 0
    catch e =>
      IO.eprintln (toString e)
      return 1
