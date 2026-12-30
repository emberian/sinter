-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

-- Dense block identifiers, one function at a time. Each instruction
-- names its input or result in the function's SSA namespace.
inductive Op where
  | call (callee : String)
  | alloc (name : String)
  | share (name : String)
  | append (array : String)
  | copy (array : String)
  | use (name : String)
  deriving Inhabited

structure Block where
  id : Nat
  succ : Array Nat
  ops : Array Op := #[]
  deriving Inhabited

structure Func where
  name : String
  blocks : Array Block
  deriving Inhabited

def parseOp (opcode arg : String) : Option Op :=
  match opcode with
  | "call" => some (.call arg)
  | "alloc" => some (.alloc arg)
  | "share" => some (.share arg)
  | "append" => some (.append arg)
  | "copy" => some (.copy arg)
  | "use" => some (.use arg)
  | _ => none

def validName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_')

def parseProgram (source : String) : Option (Array Func) := do
  let mut functions := #[]
  let mut blocks : Array Block := #[]
  let mut name := ""
  for line in source.splitOn "\n" do
    if line.isEmpty then continue
    match line.splitOn " " with
    | ["func",f] =>
      guard (name.isEmpty && validName f)
      name := f
    | "block"::id::targets =>
      let n ← id.toNat?
      guard (!name.isEmpty && n == blocks.size)
      let edges ← targets.mapM String.toNat?
      blocks := blocks.push ⟨n,edges.toArray,#[]⟩
    | ["end"] =>
      guard (!blocks.isEmpty && blocks.all (fun b => b.succ.all (· < blocks.size)))
      functions := functions.push (Func.mk name blocks)
      blocks := #[]
      name := ""
    | [tag,arg] =>
      guard (validName arg)
      let b ← blocks.back?
      let op ← parseOp tag arg
      blocks := blocks.set! b.id { b with ops := b.ops.push op }
    | _ => none
  guard (name.isEmpty && !functions.isEmpty)
  return functions
