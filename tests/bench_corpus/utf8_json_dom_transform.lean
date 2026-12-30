-- SPDX-License-Identifier: AGPL-3.0-only
inductive JsonVal where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | arr (a : Array JsonVal)
  | obj (o : Array (String × JsonVal))
  deriving Inhabited

namespace JsonVal

-- State is a boundary in the actual source, never an unchecked byte offset.
abbrev Read (s : String) := StateT s.Pos Option

variable {s : String}

def takeChar : Read s Char := do
  let p ← get
  let some c := p.get? | failure
  set p.next!
  return c

def eat (c : Char) : Read s Bool := do
  let p ← get
  if p.get? == some c then
    set p.next!
    return true
  return false

def skipSpace : Read s Unit := do
  while (← get).get?.any Char.isWhitespace do
    modify (·.next!)

def hex4 : Read s Nat := do
  let mut n := 0
  for _ in [:4] do
    let c := (← takeChar).toLower
    if c.isDigit then n := n*16 + (c.toNat-48)
    else if 'a' ≤ c && c ≤ 'f' then n := n*16 + (c.toNat-87)
    else failure
  return n

def escape : Read s Char := do
  match ← takeChar with
  | 'n' => return '\n'
  | 'r' => return '\r'
  | 't' => return '\t'
  | 'b' => return '\x08'
  | 'f' => return '\x0c'
  | 'u' =>
    let x ← hex4
    if 0xd800 ≤ x && x < 0xdc00 then
      guard (← eat '\\')
      guard (← eat 'u')
      let y ← hex4
      guard (0xdc00 ≤ y && y < 0xe000)
      return Char.ofNat (0x10000 + (x-0xd800)*1024 + (y-0xdc00))
    guard (x < 0xdc00 || x ≥ 0xe000)
    return Char.ofNat x
  | c =>
    guard (c == '"' || c == '\\' || c == '/')
    return c

def quoted : Read s String := do
  guard (← eat '"')
  let mut t := ""
  repeat
    let c ← takeChar
    if c == '"' then break
    guard (c.toNat ≥ 32)
    if c == '\\' then t := t.push (← escape) else t := t.push c
  return t

def number : Read s Int := do
  let neg ← eat '-'
  let d ← takeChar
  guard d.isDigit
  let mut n := d.toNat-48
  if n != 0 then
    while (← get).get?.any Char.isDigit do
      n := n*10 + ((← takeChar).toNat-48)
  return if neg then -Int.ofNat n else Int.ofNat n

def literal (word : String) (v : JsonVal) : Read s JsonVal := do
  for c in word do guard (← eat c)
  return v

partial def value : Read s JsonVal := do
  skipSpace
  match (← get).get? with
  | some 'n' => literal "null" .null
  | some 't' => literal "true" (.bool true)
  | some 'f' => literal "false" (.bool false)
  | some '"' => return .str (← quoted)
  | some '[' =>
    modify (·.next!)
    skipSpace
    let mut a := #[]
    if !(← eat ']') then
      repeat
        a := a.push (← value)
        skipSpace
        if ← eat ']' then break
        guard (← eat ',')
    return .arr a
  | some '{' =>
    modify (·.next!)
    skipSpace
    let mut o := #[]
    if !(← eat '}') then
      repeat
        skipSpace
        let k ← quoted
        skipSpace
        guard (← eat ':')
        o := o.push (k, ← value)
        skipSpace
        if ← eat '}' then break
        guard (← eat ',')
    return .obj o
  | _ => return .int (← number)

def parse (text : String) : Option JsonVal := do
  let (v, p) ← (value (s := text) <* skipSpace).run text.startPos
  guard (p == text.endPos)
  return v

partial def transform (path : List String) : JsonVal → JsonVal
  | .obj kvs => .obj (kvs.filterMap fun (k,v) =>
      if k == "trace" then none else some (k, transform (k::path) v))
  | .arr a => .arr (a.map (transform path))
  | .int i => if path.take 2 == ["amount","invoice"] then .int (i*107/100) else .int i
  | .str t => if path.head? == some "city" then .str ("📍 " ++ t) else .str t
  | v => v

def encodeString (buf t : String) : String := Id.run do
  let mut out := buf.push '"'
  let hex := "0123456789abcdef".toList.toArray
  for c in t do
    if c == '"' || c == '\\' then out := (out.push '\\').push c
    else if c.toNat < 32 then
      out := ((out ++ "\\u00").push hex[c.toNat/16]!).push hex[c.toNat%16]!
    else out := out.push c
  return out.push '"'

partial def encode (buf : String) (v : JsonVal) : String := Id.run do
  match v with
  | .null => return buf ++ "null"
  | .bool b => return buf ++ toString b
  | .int n => return buf ++ toString n
  | .str t => return encodeString buf t
  | .arr a =>
    let mut out := buf.push '['
    for i in [:a.size] do
      if i > 0 then out := out.push ','
      out := encode out a[i]!
    return out.push ']'
  | .obj kvs =>
    let mut out := buf.push '{'
    for i in [:kvs.size] do
      if i > 0 then out := out.push ','
      let (k,x) := kvs[i]!
      out := encode ((encodeString out k).push ':') x
    return out.push '}'

end JsonVal

def document (n : Nat) : String := Id.run do
  let mut buf := "["
  for i in [:n] do
    if i > 0 then buf := buf.push ','
    buf := buf ++ "{\"city\":\"東京\\u00e9\\ud83c\\udf32\",\"trace\":null,\"invoice\":{\"amount\":" ++
      toString (Int.ofNat (i*97)-200) ++ ",\"notes\":[true,false,\"λ\\n\\\"ok\\\"\"]}}"
  return buf.push ']'

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let some dom := JsonVal.parse (document n) | return 0
  let out := JsonVal.encode "" (JsonVal.transform [] dom)
  let some again := JsonVal.parse out | return 0
  if again.encode "" != out then return 0
  let mut h : UInt64 := 14695981039346656037
  for b in out.toUTF8 do h := (h ^^^ b.toUInt64)*1099511628211
  return h
