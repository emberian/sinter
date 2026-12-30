-- SPDX-License-Identifier: AGPL-3.0-only
import Analysis

-- Identifiers are restricted by the reader. Findings follow source
-- order, independent of the hash table iteration order.
def jsonFinding (f : Finding) : String :=
  let fields := [
    "\"function\":\"" ++ f.fn ++ "\"",
    "\"block\":" ++ toString f.block,
    "\"loopDepth\":" ++ toString f.depth,
    "\"code\":\"" ++ f.code ++ "\"",
    "\"operand\":\"" ++ f.operand ++ "\"",
    "\"recursive\":" ++ toString f.recursive ]
  "{" ++ String.intercalate "," fields ++ "}"

def main (args : List String) : IO UInt32 := do
  let [input,output] := args
    | IO.eprintln "usage: lint program.ir diagnostics.json"
      return 2
  let some functions := parseProgram (← IO.FS.readFile input)
    | IO.eprintln "invalid IR"
      return 1
  let graph := callGraph functions
  let mut findings := #[]
  for f in functions do
    findings := findings ++ analyze f graph
  let text := String.intercalate ",\n" (findings.toList.map jsonFinding)
  IO.FS.writeFile output ("[\n" ++ text ++ "\n]\n")
  IO.println s!"{functions.size} functions, {findings.size} diagnostics"
  return 0
