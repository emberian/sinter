-- SPDX-License-Identifier: AGPL-3.0-only
-- Count visible source bytes while skipping arbitrarily nested block
-- comments. Emit both valid and unclosed comments.
def bench (n : Nat) : Nat := Id.run do
  let mut text := ByteArray.empty
  let mut seed := n+89
  for _ in [:n] do
    seed := (seed*16807+23)%2147483647
    match seed%11 with
    | 0 | 1 => text := (text.push 47).push 42
    | 2 | 3 | 4 => text := (text.push 42).push 47
    | _ => text := text.push ((97+seed%26).toUInt8)
  let mut visible := 0
  let mut depth := 0
  let mut skip := false
  for i in [:text.size] do
    if skip then skip := false
    else
      let c := text[i]!
      let after := if i+1 < text.size then text[i+1]! else 0
      if c == 47 && after == 42 then
        depth := depth+1
        skip := true
      else if depth != 0 && c == 42 && after == 47 then
        depth := depth-1
        skip := true
      else if depth == 0 then visible := visible+1
  return visible*131 + depth
