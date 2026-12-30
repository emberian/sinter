-- SPDX-License-Identifier: AGPL-3.0-only
-- Two bounded-memory passes over the file. The first emits navigation
-- in document order. The second renders the body with matching IDs.
def escapeChar (c : Char) : String :=
  match c with
  | '&' => "&amp;"
  | '<' => "&lt;"
  | '>' => "&gt;"
  | '"' => "&quot;"
  | _ => String.singleton c

def escapeHtml (s : String) : String :=
  s.foldl (fun acc c => acc ++ escapeChar c) ""

def delimited (endChar : Char) (cs : List Char) : Option (String × List Char) :=
  loop cs ""
where
  loop : List Char → String → Option (String × List Char)
    | [], _ => none
    | c::rest, acc =>
      if c = endChar then some (acc,rest) else loop rest (acc.push c)

partial def inlineHtml (cs : List Char) (out : String := "") : String :=
  match cs with
  | [] => out
  | c::rest =>
    if c == '*' || c == '`' then
      match delimited c rest with
      | some (s,tail) =>
        let tag := if c == '*' then "em" else "code"
        inlineHtml tail (out ++ "<" ++ tag ++ ">" ++ escapeHtml s ++ "</" ++ tag ++ ">")
      | none => inlineHtml rest (out.push c)
    else if c == '[' then
      match delimited ']' rest with
      | some (name,'('::afterName) =>
        match delimited ')' afterName with
        | some (url,tail) =>
          if url.startsWith "https://" || url.startsWith "#" then
            let link := "<a href=\"" ++ escapeHtml url ++ "\">" ++ escapeHtml name ++ "</a>"
            inlineHtml tail (out ++ link)
          else inlineHtml rest (out.push c)
        | none => inlineHtml rest (out.push c)
      | _ => inlineHtml rest (out.push c)
    else inlineHtml rest (out ++ escapeChar c)

def heading (line : String) : Option (Nat × String) := do
  let n := (line.toList.takeWhile (· == '#')).length
  guard (n >= 1 && n <= 6)
  let tail := (line.drop n).toString
  guard (tail.startsWith " ")
  return (n,tail.trimAscii.toString)

def item (line : String) : Option (Nat × String) := do
  let spaces := (line.toList.takeWhile (· == ' ')).length
  let tail := (line.drop spaces).toString
  guard (spaces%2 == 0 && tail.startsWith "- ")
  return (spaces/2+1,(tail.drop 2).toString)

abbrev Handle := IO.FS.Handle

-- A list item at each open level remains open until the next sibling.
def closeTo (dst : Handle) (depth target : Nat) : IO Unit := do
  for _ in [target:depth] do
    dst.putStrLn "</li></ul>"

def renderItem (dst : Handle) (depth level : Nat) (s : String) : IO Unit := do
  if level > depth+1 then throw (IO.userError "skipped list level")
  if level > depth then dst.putStr "<ul>"
  else
    closeTo dst depth level
    dst.putStr "</li>"
  dst.putStr ("<li>" ++ inlineHtml s.toList)

def pass (src dst : Handle) (toc : Bool) : IO Nat := do
  let mut fenced := false
  let mut depth := 0
  let mut number := 0
  repeat
    let raw ← src.getLine
    if raw.isEmpty then break
    let line := raw.trimAsciiEnd.toString
    if line.startsWith "```" then
      closeTo dst depth 0
      depth := 0
      if !toc then
        dst.putStrLn (if fenced then "</code></pre>" else "<pre><code>")
      fenced := !fenced
      continue
    if fenced then
      if !toc then dst.putStr (escapeHtml raw)
      continue
    if let some (level,title) := heading line then
      closeTo dst depth 0
      depth := 0
      number := number+1
      let idStr := "section-" ++ toString number
      let text := inlineHtml title.toList
      if toc then
        dst.putStrLn s!"<a class=\"level-{level}\" href=\"#{idStr}\">{text}</a>"
      else
        dst.putStrLn s!"<h{level} id=\"{idStr}\">{text}</h{level}>"
      continue
    if toc then continue
    if let some (level,text) := item line then
      renderItem dst depth level text
      depth := level
    else
      closeTo dst depth 0
      depth := 0
      if !line.isEmpty then
        dst.putStrLn ("<p>" ++ inlineHtml line.toList ++ "</p>")
  closeTo dst depth 0
  if fenced then throw (IO.userError "unclosed fence")
  return number

def main (args : List String) : IO UInt32 := do
  let [src,dst] := args
    | IO.eprintln "usage: markdown input.md output.html"
      return 2
  let output ← IO.FS.Handle.mk dst .write
  output.putStrLn "<!doctype html><html><body><nav>"
  let headings ← pass (← IO.FS.Handle.mk src .read) output true
  output.putStrLn "</nav><main>"
  let rendered ← pass (← IO.FS.Handle.mk src .read) output false
  output.putStrLn "</main></body></html>"
  output.flush
  if rendered != headings then throw (IO.userError "input changed between passes")
  IO.println s!"{rendered} sections"
  return 0
