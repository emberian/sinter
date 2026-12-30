-- SPDX-License-Identifier: AGPL-3.0-only

/-- Print native Lean's conversion as unsigned binary64 bits. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some n := line.trimAscii.toString.toNat? | throw (IO.userError "invalid Nat")
    IO.println (Float.ofNat n).toBits
