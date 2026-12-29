/- SPDX-License-Identifier: AGPL-3.0-only -/
-- Append to the upstream source. This is the IO loop expressed as a
-- pure byte producer so the executable needs only the array output ABI.
private def decimal (out : Array UInt8) (v : Nat) : Nat → Array UInt8
  | 0 => out
  | k+1 =>
    let digits := if v < 10 then out else decimal out (v / 10) k
    digits.push (UInt8.ofNat (48 + v % 10))

private def lines (out : Array UInt8) (i : Nat) (e : Expr) : Nat → Array UInt8
  | 0 => out
  | k+1 =>
    let next := d "x" e
    let digits := decimal out i 20
    -- ASCII for the upstream separator " count: ".
    let label := (digits.push (UInt8.ofNat 32)).push (UInt8.ofNat 99)
    let label := (label.push (UInt8.ofNat 111)).push (UInt8.ofNat 117)
    let label := (label.push (UInt8.ofNat 110)).push (UInt8.ofNat 116)
    let label := (label.push (UInt8.ofNat 58)).push (UInt8.ofNat 32)
    let row := decimal label (count next).toNat 10
    lines (row.push (UInt8.ofNat 10)) (i + 1) next k

def bench (n : Nat) : Array UInt8 :=
  let x := Var "x"
  lines Array.empty 1 (pow x x) n
