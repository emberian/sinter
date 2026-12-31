-- SPDX-License-Identifier: AGPL-3.0-only
def main (keys : List String) : IO UInt32 := do
  for key in keys do
    match ← IO.getEnv key with
    | none => IO.println "none"
    | some value => IO.println ("some[" ++ value ++ "]")
  return 0
