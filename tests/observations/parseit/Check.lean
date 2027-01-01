-- SPDX-License-Identifier: AGPL-3.0-only
import Init.System.IO

/-! Check native output independently of the parser modules and the optimizer.
    The driver and ASCII fixture consume indices in descending order. -/
set_option autoImplicit false

private def zooChecksum (n : Nat) : Nat := Id.run do
  let tokens : Array Nat := #[98, 1, 99, 98, 99, 1]
  let mut s := 17
  for j in [:n] do
    let i := n - 1 - j
    s := (s + tokens[(s + i) / 17 % 6]! + 13) % 1000003
  return s

private def asciiChecksum (n : Nat) : Nat := Id.run do
  let tokens : Array Nat := #[1, 1, 99, 98, 1, 1, 1, 98, 99, 1, 1, 98]
  let mut s := 17
  for j in [:n] do
    let i := n - 1 - j
    s := (31 * s + tokens[i % 12]! + 13) % 1000003
  return s

private def sequenceChecksum (n : Nat) : Nat := Id.run do
  if n % 3 == 0 then return 5
  let mut score := if n % 3 == 1 then 'ζ'.toNat else 'π'.toNat
  for i in [:n] do
    score := score + 256 + i % 100
  return score

private def check (root : System.FilePath) (entries : List String) (n expected : Nat) : IO Unit := do
  let want := s!"{expected}\n".toUTF8
  for entry in entries do
    let out ← IO.Process.binOutput {
      cmd := "timeout"
      args := #["--signal=KILL", "20s", (root / entry).toString, toString n] }
    if !out.stderr.isEmpty then (← IO.getStderr).write out.stderr
    unless out.exitCode == 0 do
      throw <| IO.userError s!"{entry} at {n} exited with status {out.exitCode}"
    unless out.stdout == want do
      throw <| IO.userError s!"{entry} at {n} emitted bytes {out.stdout.data}, expected {expected} with newline"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected the native executable directory"
  let verify := check dir
  for n in [0, 1, 2, 13, 113, 1024, 6000, 1500000] do
    verify ["zooBench", "autoBench"] n (zooChecksum n)
  for n in [0, 1, 2, 3, 4, 10, 13, 5987] do
    verify ["ParseAscii.raw", "ParseAscii.fast"] n (asciiChecksum n)
  for n in [0, 1, 2, 3, 21, 97, 254, 1027, 4097] do
    verify ["SequenceTest.score", "SequenceTest.fast"] n (sequenceChecksum n)
  let methods := ["ParseWork.raw", "ParseWork.one", "ParseWork.two", "ParseWork.three", "autoRaw"]
  for (n, expected) in [(0,17), (10,764774), (31,70393), (113,592839), (1019,664371), (150000,130138)] do
    verify methods n expected
  for (n, expected) in [(0,17), (1,563281), (2,598827), (3,74289), (100,185755)] do
    verify (methods.map (· ++ "B")) n expected
  IO.println "PASS staged ParseIt, checked dispatch, dynamic UTF-8, reused inputs, ASCII and token lists"
