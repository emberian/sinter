-- SPDX-License-Identifier: AGPL-3.0-only
-- AVL rope. Offsets count Unicode scalars, even inside a leaf.
inductive Rope where
  | empty
  | leaf (text : String) (breaks : Nat)
  | branch (height chars breaks : Nat) (left right : Rope)
  deriving Inhabited

namespace Rope

def height : Rope → Nat
  | .empty => 0
  | .leaf .. => 1
  | .branch h .. => h

def size : Rope → Nat
  | .empty => 0
  | .leaf s _ => s.length
  | .branch _ n .. => n

def breaks : Rope → Nat
  | .empty => 0
  | .leaf _ k | .branch _ _ k .. => k

def chunk (s : String) : Rope :=
  if s.isEmpty then .empty else .leaf s (s.foldl (fun k c => if c == '\n' then k+1 else k) 0)

def join (a b : Rope) : Rope :=
  match a, b with
  | .empty, _ => b
  | _, .empty => a
  | _, _ => .branch (max a.height b.height + 1) (a.size+b.size) (a.breaks+b.breaks) a b

def balance (a b : Rope) : Rope := Id.run do
  if a.height > b.height + 1 then
    if let .branch _ _ _ l r := a then
      if l.height < r.height then
        if let .branch _ _ _ x y := r then return join (join l x) (join y b)
      return join l (join r b)
  if b.height > a.height + 1 then
    if let .branch _ _ _ l r := b then
      if r.height < l.height then
        if let .branch _ _ _ x y := l then return join (join a x) (join y r)
      return join (join a l) r
  return join a b

partial def concat (a b : Rope) : Rope :=
  match a, b with
  | .branch _ _ _ l r, _ =>
    if a.height > b.height + 1 then balance l (concat r b)
    else if b.height > a.height + 1 then
      match b with
      | .branch _ _ _ x y => balance (concat a x) y
      | _ => join a b
    else join a b
  | _, .branch _ _ _ x y =>
    if b.height > a.height + 1 then balance (concat a x) y else join a b
  | _, _ => join a b

def splitAt (a : Rope) (i : Nat) : Rope × Rope :=
  match a with
  | .empty => (.empty, .empty)
  | .leaf s _ => (chunk (s.take i).toString, chunk (s.drop i).toString)
  | .branch _ _ _ l r =>
    if i < l.size then
      let (x,y) := l.splitAt i
      (x, concat y r)
    else
      let (x,y) := r.splitAt (i-l.size)
      (concat l x, y)

def insert (a : Rope) (i : Nat) (s : String) : Rope :=
  let (x,y) := a.splitAt i
  concat (concat x (chunk s)) y

def delete (a : Rope) (i count : Nat) : Rope :=
  let (x,y) := a.splitAt i
  concat x (y.splitAt count).2

def charAt (a : Rope) (i : Nat) : Char :=
  match a with
  | .empty => '\x00'
  | .leaf s _ => (s.startPos.nextn i).get?.getD ' '
  | .branch _ _ _ l r => if i < l.size then l.charAt i else r.charAt (i-l.size)

def lineStart (a : Rope) (line : Nat) : Nat :=
  match a with
  | .empty => 0
  | .leaf s _ => Id.run do
    let mut k := 0
    let mut i := 0
    for c in s do
      if k == line then break
      i := i + 1
      if c == '\n' then k := k + 1
    return i
  | .branch _ _ _ l r =>
    if line ≤ l.breaks then l.lineStart line else l.size + r.lineStart (line-l.breaks)

def valid : Rope → Bool
  | .branch h n k l r =>
    h == 1 + max l.height r.height && n == l.size+r.size && k == l.breaks+r.breaks &&
    l.height ≤ r.height+1 && r.height ≤ l.height+1 && l.valid && r.valid
  | _ => true

end Rope

def sampleText := #["λx. x", "東京\n", "Δ := ", "éclair", "🌲\n", "  -- edit\n"]

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut text := Rope.empty
  let mut history := Array.replicate 64 text
  let mut h : UInt64 := 17
  for i in [:n] do
    if i % 19 == 18 then
      -- Walk back two versions. Redo one, then fork the edit history.
      text := history[(i-3)%64]!
      h := h * 131 + text.size.toUInt64
      text := history[(i-2)%64]!
    let line := (i*37) % (text.breaks+1)
    let pos := min text.size (text.lineStart line + i%9)
    if i%3 == 1 then text := text.delete pos (1 + i%7)
    else text := text.insert pos sampleText[(i*31+i/3)%sampleText.size]!
    history := history.set! (i%64) text
    h := h * 65599 + (text.charAt (i*71 % (text.size+1))).toNat.toUInt64
  for old in history do
    if !old.valid then return 0
    for j in [:old.breaks+1] do
      let p := old.lineStart j
      h := h*131 + p.toUInt64 + (old.charAt p).toNat.toUInt64
  return h
