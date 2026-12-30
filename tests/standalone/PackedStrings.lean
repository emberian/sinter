-- SPDX-License-Identifier: AGPL-3.0-only

def showSplit (s sep : String) : IO Unit := do
  let xs := s.splitOn sep
  IO.println "split"
  for x in xs do
    IO.println ("[" ++ x ++ "]")

def search (s : String) (c : Char) := s.contains c

def countUntil (s : String) : Option Nat := do
  let mut n := 0
  for c in s do
    if c == ',' then break
    if c == 'λ' then return ← none
    n := n + 1
  return n

def main (args : List String) : IO Unit := do
  for s in args do
    IO.println s.length
    IO.println s.utf8ByteSize
    IO.println s.isEmpty
    let bytes := s.toUTF8
    let some copy := String.fromUTF8? bytes | throw (IO.userError "bad UTF-8")
    IO.println (copy == s)
    IO.println ((String.ofList copy.toList).push 'λ')
    IO.println (s.contains ',')
    IO.println (search s '🌲')
    IO.println (search s 'λ')
    IO.println ((s.drop 1).dropEnd 1).toString
    IO.println (s.drop 0).toString
    IO.println (s.dropEnd 18446744073709551617).toString
    IO.println s.trimAscii.toString
    IO.println ((s.trimAsciiStart.drop 1).trimAsciiEnd).toString
    if let some n := countUntil s then IO.println n
    showSplit s "🌲λ"
    showSplit s "aab"
    showSplit s ""
    showSplit s ","
    if let some n := s.toInt? then IO.println n
    if let some n := s.toNat? then IO.println n
