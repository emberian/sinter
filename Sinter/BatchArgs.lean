/- SPDX-License-Identifier: AGPL-3.0-only -/
set_option autoImplicit false

namespace Sinter.Cli

private def hex4 (cs : Array Char) (i : Nat) : Except String Nat := do
  let mut n := 0
  for j in [i:i+4] do
    let some c := cs[j]? | throw "short Unicode escape"
    let d := c.toNat
    if 48 ≤ d && d ≤ 57 then n := n * 16 + d - 48
    else if 65 ≤ d && d ≤ 70 then n := n * 16 + d - 55
    else if 97 ≤ d && d ≤ 102 then n := n * 16 + d - 87
    else throw "invalid Unicode escape"
  return n

private def escaped (cs : Array Char) (i : Nat) : Except String (Char × Nat) := do
  let some c := cs[i]? | throw "unfinished escape"
  match c with
  | '"' | '\\' | '/' => return (c,i+1)
  | 'b' => return (Char.ofNat 8,i+1)
  | 'f' => return (Char.ofNat 12,i+1)
  | 'n' => return ('\n',i+1)
  | 'r' => return ('\r',i+1)
  | 't' => return ('\t',i+1)
  | 'u' =>
    let hi ← hex4 cs (i+1)
    if hi < 0xd800 || 0xdfff < hi then return (Char.ofNat hi,i+5)
    unless hi < 0xdc00 && cs[i+5]? == some '\\' && cs[i+6]? == some 'u' do
      throw "unpaired surrogate"
    let lo ← hex4 cs (i+7)
    unless 0xdc00 ≤ lo && lo ≤ 0xdfff do throw "unpaired surrogate"
    return (Char.ofNat (0x10000 + (hi-0xd800)*1024 + (lo-0xdc00)),i+11)
  | _ => throw "invalid escape"

private inductive State where
  | first | next | inString | comma | done

/-- Lake sends one JSON array of strings per line. An escape consumes
    its entire UTF-16 sequence before the delimiter scanner resumes. -/
def jobArgs (line : String) : Except String (List String) := do
  unless line.startsWith "[" do
    return (line.splitToList (fun c => c.isWhitespace)).filter (!·.isEmpty)
  let cs := line.toList.toArray
  let mut args := #[]
  let mut arg := ""
  let mut state := State.first
  let mut resumeAt := 1
  for i in [1:cs.size] do
    if i < resumeAt then continue
    let c := cs[i]!
    match state with
    | .inString =>
      if c == '"' then
        args := args.push arg
        arg := ""
        state := .comma
      else if c == '\\' then
        let (x,j) ← escaped cs (i+1)
        arg := arg.push x
        resumeAt := j
      else if c.toNat < 32 then throw "unescaped control character"
      else arg := arg.push c
    | _ =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then continue
      match state, c with
      | .first, ']' | .comma, ']' => state := .done
      | .first, '"' | .next, '"' => state := .inString
      | .comma, ',' => state := .next
      | _, _ => throw "expected a JSON array of strings"
  let .done := state | throw "unfinished JSON array"
  return args.toList

end Sinter.Cli
