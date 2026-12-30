-- SPDX-License-Identifier: AGPL-3.0-only

structure Reading where
  value : Int
  deriving Repr

instance : ToString Reading where
  toString r := s!"reading({r.value})"

def main (args : List String) : IO Unit := do
  let x := ((args.head?.getD "").toInt?).getD (-37)
  let y := x + 1
  -- Duplicating the continuation at every sign test would emit 4096 paths.
  IO.println s!"{x},{y},{x},{y},{x},{y},{x},{y},{x},{y},{x},{y}"
  IO.println (Reading.mk x)
  IO.eprintln s!"{Reading.mk y}"
  IO.println ([x, y] : List Int)
  IO.println (repr (Reading.mk x))
  let label := "λ\n🌲"
  IO.println (Std.Format.nest 2 (.text label))
  if h : label.startPos ≠ label.endPos then
    IO.println (label.startPos.next h).offset.byteIdx
  IO.println (String.Internal.isEmpty label)
  IO.println (String.Internal.isEmpty "")
  IO.println (String.Internal.intercalate " / " [label, "β"])
  IO.println (String.Internal.foldl String.push ">" label)
  let p := String.Internal.posOf label '🌲'
  IO.println (String.Internal.atEnd label p)
  IO.println (String.Internal.atEnd label (String.Internal.next label p))
  IO.println (String.singleton (String.Internal.get label p))
  if h : ¬ p.atEnd label then IO.println (p.next' label h).byteIdx
  let needle := args.head?.getD "λ"
  IO.println (label.startsWith needle)
  IO.println (label.endsWith needle)
